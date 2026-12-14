import ast
import base64
import concurrent.futures
import copy
import html as htmllib
import json
import mimetypes
import secrets
import hashlib
import re
import os
import posixpath
import threading
import time
import uuid
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import unquote, urlparse, quote, parse_qs, urlencode
import urllib.request

PORT = 8080
ROOT = Path(__file__).resolve().parent
DATA_DIR = ROOT / "data"
UPLOADS_DIR = ROOT / "uploads"
MUSIC_CACHE_DIR = DATA_DIR / "music_cache"
STATE_FILE = DATA_DIR / "state.json"

ALLOWED_EXT = {".png", ".jpg", ".jpeg", ".webp", ".gif"}
PROTOCOL = 4
STATE_LOCK = threading.Lock()
KINDS = ("lists", "items", "tiers")
PERSONAL_KEYS = ("activeListId", "themePreference", "particlesEnabled")

TIERLISTS_FILE = DATA_DIR / "tierlists.json"
TIERLISTS_LOCK = threading.Lock()
_TIERLISTS = {}
_TIERLISTS_LOADED = False


def now_ms() -> int:
    return int(time.time() * 1000)


def as_int(value) -> int:
    try:
        return int(value)
    except (TypeError, ValueError):
        return 0


def empty_state() -> dict:
    return {"protocol": PROTOCOL, "updatedAt": 0, "mashup": None, "itogi": None}


def ensure_storage():
    DATA_DIR.mkdir(exist_ok=True)
    UPLOADS_DIR.mkdir(exist_ok=True)
    if not STATE_FILE.exists():
        _write_state(empty_state())


def _is_itogi_key(key) -> bool:
    return (
        isinstance(key, str)
        and key.startswith("itogi_")
        and not key.startswith("itogi_portable_")
    )


def _clean_itogi_storage(storage) -> dict:
    if not isinstance(storage, dict):
        return {}
    return {
        key: value
        for key, value in storage.items()
        if _is_itogi_key(key) and isinstance(value, str)
    }


def _clean_sync_meta(meta) -> dict:
    out = {"v": 1, "lists": {}, "items": {}, "tiers": {}}
    if not isinstance(meta, dict):
        return out
    for kind in KINDS:
        src = meta.get(kind)
        if not isinstance(src, dict):
            continue
        for key, value in src.items():
            if not isinstance(key, str) or not isinstance(value, dict):
                continue
            u = max(0, as_int(value.get("u")))
            d = max(0, as_int(value.get("d")))
            if u or d:
                out[kind][key] = {"u": u, "d": d}
    return out


def _init_sync_meta(data: dict, baseline: int) -> dict:
    data = data if isinstance(data, dict) else {}
    sync = _clean_sync_meta(data.get("__sync"))
    baseline = max(1, as_int(baseline))
    lists = data.get("lists")
    if isinstance(lists, list):
        for lst in lists:
            if not isinstance(lst, dict):
                continue
            lid = lst.get("id")
            if isinstance(lid, str) and lid:
                entry = sync["lists"].setdefault(lid, {"u": 0, "d": 0})
                if not entry["u"] and not entry["d"]:
                    entry["u"] = baseline
            tiers = lst.get("tiers")
            if isinstance(tiers, list):
                for tier in tiers:
                    tid = tier.get("id") if isinstance(tier, dict) else None
                    if isinstance(tid, str) and tid:
                        entry = sync["tiers"].setdefault(tid, {"u": 0, "d": 0})
                        if not entry["u"] and not entry["d"]:
                            entry["u"] = baseline
            items = lst.get("items")
            if isinstance(items, dict):
                for iid, item in items.items():
                    if isinstance(iid, str) and iid and isinstance(item, dict):
                        entry = sync["items"].setdefault(iid, {"u": 0, "d": 0})
                        if not entry["u"] and not entry["d"]:
                            entry["u"] = baseline
    data["__sync"] = sync
    return data


def _merge_meta(a, b) -> dict:
    out = _clean_sync_meta(a)
    other = _clean_sync_meta(b)
    for kind in KINDS:
        for key, value in other[kind].items():
            current = out[kind].get(key, {"u": 0, "d": 0})
            out[kind][key] = {
                "u": max(current["u"], value["u"]),
                "d": max(current["d"], value["d"]),
            }
    return out


def _deleted(ma, mb, kind, key) -> bool:
    a = ma[kind].get(key, {"u": 0, "d": 0})
    b = mb[kind].get(key, {"u": 0, "d": 0})
    return max(a["d"], b["d"]) > max(a["u"], b["u"])


def _pick(a_entity, b_entity, ma, mb, kind, key):
    if a_entity is None:
        return b_entity
    if b_entity is None:
        return a_entity
    a_u = ma[kind].get(key, {}).get("u", 0)
    b_u = mb[kind].get(key, {}).get("u", 0)
    return b_entity if b_u >= a_u else a_entity


def _merge_items(a_items, b_items, ma, mb) -> dict:
    a_items = a_items if isinstance(a_items, dict) else {}
    b_items = b_items if isinstance(b_items, dict) else {}
    out = {}
    for iid in list(a_items) + [x for x in b_items if x not in a_items]:
        if not isinstance(iid, str) or _deleted(ma, mb, "items", iid):
            continue
        chosen = _pick(a_items.get(iid), b_items.get(iid), ma, mb, "items", iid)
        if isinstance(chosen, dict):
            out[iid] = copy.deepcopy(chosen)
    return out


def _merge_tiers(a_tiers, b_tiers, ma, mb, base_tiers) -> list:
    a_tiers = a_tiers if isinstance(a_tiers, list) else []
    b_tiers = b_tiers if isinstance(b_tiers, list) else []
    a_by = {t["id"]: t for t in a_tiers if isinstance(t, dict) and isinstance(t.get("id"), str)}
    b_by = {t["id"]: t for t in b_tiers if isinstance(t, dict) and isinstance(t.get("id"), str)}
    order = []
    seen = set()
    for tier in base_tiers if isinstance(base_tiers, list) else []:
        tid = tier.get("id") if isinstance(tier, dict) else None
        if isinstance(tid, str) and tid not in seen:
            order.append(tid)
            seen.add(tid)
    for tier in a_tiers + b_tiers:
        tid = tier.get("id") if isinstance(tier, dict) else None
        if isinstance(tid, str) and tid not in seen:
            order.append(tid)
            seen.add(tid)
    out = []
    for tid in order:
        if _deleted(ma, mb, "tiers", tid):
            continue
        chosen = _pick(a_by.get(tid), b_by.get(tid), ma, mb, "tiers", tid)
        if isinstance(chosen, dict):
            out.append(copy.deepcopy(chosen))
    return out


def _merge_mashup_data(a, b) -> dict:
    a = a if isinstance(a, dict) else {}
    b = b if isinstance(b, dict) else {}
    ma = _clean_sync_meta(a.get("__sync"))
    mb = _clean_sync_meta(b.get("__sync"))
    meta = _merge_meta(ma, mb)
    a_lists = a.get("lists") if isinstance(a.get("lists"), list) else []
    b_lists = b.get("lists") if isinstance(b.get("lists"), list) else []
    a_by = {l["id"]: l for l in a_lists if isinstance(l, dict) and isinstance(l.get("id"), str)}
    b_by = {l["id"]: l for l in b_lists if isinstance(l, dict) and isinstance(l.get("id"), str)}
    lists = []
    for lid in list(a_by) + [x for x in b_by if x not in a_by]:
        if _deleted(ma, mb, "lists", lid):
            continue
        base = _pick(a_by.get(lid), b_by.get(lid), ma, mb, "lists", lid)
        if not isinstance(base, dict):
            continue
        al = a_by.get(lid)
        bl = b_by.get(lid)
        merged = copy.deepcopy(base)
        merged["items"] = _merge_items(
            al.get("items") if isinstance(al, dict) else {},
            bl.get("items") if isinstance(bl, dict) else {},
            ma, mb,
        )
        merged["tiers"] = _merge_tiers(
            al.get("tiers") if isinstance(al, dict) else [],
            bl.get("tiers") if isinstance(bl, dict) else [],
            ma, mb, base.get("tiers"),
        )
        lists.append(merged)
    result = copy.deepcopy(b)
    result["lists"] = lists
    result["__sync"] = meta
    result["updatedAt"] = max(as_int(a.get("updatedAt")), as_int(b.get("updatedAt")))
    for key in PERSONAL_KEYS:
        result.pop(key, None)
    return result




def _protect_no_silent_drop(current_data: dict, incoming_data: dict, merged: dict) -> dict:
    """Safety net: never silently drop lists/items unless incoming carries an explicit tombstone (d > u)."""
    cur = current_data if isinstance(current_data, dict) else {}
    inc = incoming_data if isinstance(incoming_data, dict) else {}
    ma = _clean_sync_meta(cur.get("__sync"))
    mb = _clean_sync_meta(inc.get("__sync"))
    cur_lists = cur.get("lists") if isinstance(cur.get("lists"), list) else []
    merged_lists = merged.get("lists") if isinstance(merged.get("lists"), list) else []
    cur_by = {l["id"]: l for l in cur_lists if isinstance(l, dict) and isinstance(l.get("id"), str)}
    merged_by = {l["id"]: l for l in merged_lists if isinstance(l, dict) and isinstance(l.get("id"), str)}
    result_lists = list(merged_lists)
    for lid, l in cur_by.items():
        if lid in merged_by:
            continue
        if _deleted(ma, mb, "lists", lid):
            continue
        restored = copy.deepcopy(l)
        restored_items = restored.get("items") if isinstance(restored.get("items"), dict) else {}
        restored["items"] = restored_items
        result_lists.append(restored)
    merged["lists"] = result_lists
    # protect items inside lists that survived
    for ml in merged["lists"]:
        if not isinstance(ml, dict) or not isinstance(ml.get("id"), str):
            continue
        lid = ml["id"]
        cl = cur_by.get(lid)
        if not isinstance(cl, dict):
            continue
        cur_items = cl.get("items") if isinstance(cl.get("items"), dict) else {}
        m_items = ml.get("items") if isinstance(ml.get("items"), dict) else {}
        for iid, item in cur_items.items():
            if iid in m_items:
                continue
            if _deleted(ma, mb, "items", iid):
                continue
            m_items[iid] = copy.deepcopy(item)
        ml["items"] = m_items
    return merged

def _section_data(section):
    if not isinstance(section, dict):
        return None
    data = section.get("data")
    if isinstance(data, dict) and isinstance(data.get("lists"), list):
        return data
    return None


def _migrate_mashup(state: dict) -> dict:
    if as_int(state.get("protocol")) < 4:
        sources = []
        for key in ("mashup", "legacyMashup"):
            section = state.get(key)
            data = _section_data(section)
            if data is not None:
                baseline = as_int(section.get("updatedAt")) or as_int(data.get("updatedAt")) or 1
                sources.append((baseline, copy.deepcopy(data)))
        sessions = state.get("mashupSessions")
        if isinstance(sessions, dict):
            for section in sessions.values():
                data = _section_data(section)
                if data is not None:
                    baseline = as_int(section.get("updatedAt")) or as_int(data.get("updatedAt")) or 1
                    sources.append((baseline, copy.deepcopy(data)))

        merged = None
        max_ts = 0
        for baseline, data in sources:
            prepared = _init_sync_meta(data, baseline)
            max_ts = max(max_ts, baseline, as_int(prepared.get("updatedAt")))
            merged = prepared if merged is None else _merge_mashup_data(merged, prepared)
        if merged is not None:
            merged["updatedAt"] = max(max_ts, as_int(merged.get("updatedAt")))
            state["mashup"] = {"updatedAt": max_ts or now_ms(), "data": merged}
        else:
            state["mashup"] = None
        state.pop("mashupSessions", None)
    else:
        section = state.get("mashup")
        data = _section_data(section)
        if data is None:
            legacy_section = state.get("legacyMashup")
            legacy_data = _section_data(legacy_section)
            if legacy_data is not None:
                baseline = (
                    as_int(legacy_section.get("updatedAt"))
                    or as_int(legacy_data.get("updatedAt"))
                    or 1
                )
                state["mashup"] = {
                    "updatedAt": baseline,
                    "data": _init_sync_meta(copy.deepcopy(legacy_data), baseline),
                }
                data = state["mashup"]["data"]
        if data is not None:
            baseline = (
                as_int(state["mashup"].get("updatedAt"))
                or as_int(data.get("updatedAt"))
                or 1
            )
            state["mashup"] = {"updatedAt": baseline, "data": _init_sync_meta(data, baseline)}
        elif not isinstance(section, dict):
            state["mashup"] = None
        state.pop("mashupSessions", None)
    state.pop("legacyMashup", None)
    return state


def _migrate_legacy(state: dict) -> dict:
    legacy_storage = state.pop("storage", None)
    if isinstance(legacy_storage, dict):
        itogi = state.get("itogi")
        if not isinstance(itogi, dict):
            itogi = {"updatedAt": as_int(state.get("updatedAt")), "storage": {}}
        existing = itogi.get("storage")
        merged = dict(existing) if isinstance(existing, dict) else {}
        for key, value in _clean_itogi_storage(legacy_storage).items():
            merged.setdefault(key, value)
        itogi["storage"] = _clean_itogi_storage(merged)
        state["itogi"] = itogi

    state.pop("page", None)
    state = _migrate_mashup(state)
    state["protocol"] = PROTOCOL
    state["updatedAt"] = as_int(state.get("updatedAt"))
    if not isinstance(state.get("itogi"), dict):
        state["itogi"] = None
    return state


def _read_state() -> dict:
    ensure_storage()
    try:
        state = json.loads(STATE_FILE.read_text(encoding="utf-8") or "{}")
    except Exception:
        state = {}
    if not isinstance(state, dict):
        state = {}
    try:
        before = json.dumps(state, ensure_ascii=False, sort_keys=True)
    except Exception:
        before = ""
    migrated = _migrate_legacy(state)
    try:
        after = json.dumps(migrated, ensure_ascii=False, sort_keys=True)
        if before != after:
            _write_state(migrated)
    except Exception:
        pass
    return migrated


def _write_state(state: dict):
    tmp = STATE_FILE.with_suffix(".json.tmp")
    tmp.write_text(
        json.dumps(state, ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
    )
    os.replace(tmp, STATE_FILE)




LIBRARY_SEARCH_LIMIT = 24

def _slugify_game(name: str) -> str:
    cleaned = "".join(ch if ch.isalnum() else "_" for ch in str(name or "").lower()).strip("_")
    return cleaned or "game"


def _library_games_list(state: dict) -> list:
    lib = state.get("library") if isinstance(state, dict) else None
    games = lib.get("games") if isinstance(lib, dict) else None
    out = []
    if isinstance(games, list):
        for g in games:
            if not isinstance(g, dict):
                continue
            if as_int(g.get("d")) > as_int(g.get("u")):
                continue
            entry = {k: v for k, v in g.items() if k not in ("u", "d", "addedAt", "deletedAt")}
            entry["addedAt"] = as_int(g.get("u")) or as_int(g.get("addedAt")) or 0
            out.append(entry)
    return out


def _library_merge(current: dict, incoming: dict) -> dict:
    stamp = now_ms()
    cur_lib = current.get("library") if isinstance(current.get("library"), dict) else {}
    cur_games = [g for g in (cur_lib.get("games") or []) if isinstance(g, dict)] if isinstance(cur_lib.get("games"), list) else []
    inc_section = incoming.get("library") if isinstance(incoming, dict) else None
    inc_games = [g for g in (inc_section.get("games") or []) if isinstance(g, dict)] if isinstance(inc_section, dict) else []
    by_key = {}
    for g in cur_games + inc_games:
        key = str(g.get("steamAppId") or g.get("id") or _slugify_game(str(g.get("name") or "")))
        if not key:
            continue
        u = max(as_int(g.get("u")), as_int(g.get("addedAt")))
        d = max(as_int(g.get("d")), as_int(g.get("deletedAt")))
        prev = by_key.get(key)
        if prev is None or u > prev[0] or (u == prev[0] and d > prev[1]):
            by_key[key] = (u, d, g)
    games = []
    for key in sorted(by_key):
        u, d, g = by_key[key]
        if d > u:
            continue
        entry = {k: v for k, v in g.items() if k not in ("u", "d", "addedAt", "deletedAt")}
        entry["addedAt"] = u
        entry["u"] = u
        entry["d"] = 0
        games.append(entry)
    current["library"] = {"updatedAt": stamp, "games": games}
    return {"library": stamp}


def _fetch_remote_json(url: str, timeout: int = 10):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0", "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        body = resp.read().decode("utf-8") or "{}"
    return json.loads(body)


def _post_remote_json(url: str, payload: dict, timeout: int = 10):
    data = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        method="POST",
        headers={"User-Agent": "Mozilla/5.0", "Accept": "application/json", "Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        body = resp.read().decode("utf-8") or "{}"
    return json.loads(body)


def _steam_search(query: str, limit: int, include_featured: bool = True):
    try:
        q = str(query or "").strip()
        url = "https://store.steampowered.com/api/storesearch/?term=" + quote(q) + "&l=english&cc=US"
        data = _fetch_remote_json(url)
        raw = data.get("items") or []
        out = []
        for g in raw[:max(1, limit)]:
            if not isinstance(g, dict):
                continue
            steam_app_id = str(g.get("id") or "")
            if g.get("type") and str(g.get("type")).lower() not in ("game", "app"):
                continue
            out.append({
                "id": "game_" + steam_app_id,
                "name": str(g.get("name") or ""),
                "steamAppId": steam_app_id,
                "cover": str(g.get("tiny_image") or g.get("medium_image") or ""),
                "releaseDate": str(g.get("released") or ""),
                "source": "steam",
                "type": "game",
            })
        if include_featured and not q:
            seen = {str(g.get("steamAppId")) for g in out}
            for g in _steam_featured():
                if g["steamAppId"] in seen:
                    continue
                seen.add(g["steamAppId"])
                out.append(g)
        return out[:max(1, limit + 60)]
    except Exception:
        return []




def _steam_featured():
    try:
        data = _fetch_remote_json("https://store.steampowered.com/api/featuredcategories")
        out = []
        seen = set()
        if isinstance(data, dict):
            for cat in data.values():
                if not isinstance(cat, dict):
                    continue
                items = cat.get("items") or []
                if not isinstance(items, list):
                    continue
                for item in items:
                    if not isinstance(item, dict):
                        continue
                    aid = str(item.get("id") or item.get("appid") or "")
                    if not aid or aid in seen:
                        continue
                    seen.add(aid)
                    if item.get("type") and str(item.get("type")).lower() not in ("game", "app"):
                        continue
                    out.append({
                        "id": "game_" + aid,
                        "name": str(item.get("name") or ""),
                        "steamAppId": aid,
                        "cover": str(item.get("large_capsule") or item.get("header_image") or item.get("small_capsule") or ""),
                        "releaseDate": "",
                        "source": "steam",
                        "type": "game",
                    })
        return out
    except Exception:
        return []

def _norm_platform_name(p) -> str:
    key = str(p or "").lower().strip()
    if not key:
        return ""
    if key in ("pc", "windows", "linux", "mac", "osx", "x", "dos", "amiga", "sms", "sgb", "nes", "gameboy", "fbneo"):
        return "PC"
    if key.startswith("playstation") or key in ("ps", "psp"):
        return "PlayStation"
    if key.startswith("xbox") or key == "xb":
        return "Xbox"
    if key.startswith("nintendo") or key in ("nes", "snes", "n64", "gba", "gbc", "nds", "gameboy", "gamecube", "wii", "switch"):
        return "Nintendo Switch"
    if key.startswith("sega") or key == "dreamcast":
        return "Sega"
    if key.startswith("atari") or key in ("2600", "5200"):
        return "Atari"
    return key


def _steam_appdetails(steam_app_ids):
    ids = [str(i) for i in (steam_app_ids or []) if str(i).isdigit()]
    out = {}
    ids = ids[:24]

    def _one(aid):
        try:
            data = _fetch_remote_json("https://store.steampowered.com/api/appdetails?appids=" + aid, timeout=5)
        except Exception:
            return None
        if not isinstance(data, dict):
            return None
        val = ((data or {}).get(aid) or {}).get("data")
        if not isinstance(val, dict) or val.get("error"):
            return None
        genres = val.get("genres") or []
        genre_names = []
        if isinstance(genres, list):
            for g in genres:
                if isinstance(g, dict):
                    nm = g.get("name") or g.get("description") or g.get("label") or g.get("id")
                    if nm:
                        genre_names.append(str(nm))
                elif g:
                    genre_names.append(str(g))
        elif isinstance(genres, dict):
            genre_names = [str(v) if isinstance(v, str) else str(k) for k, v in genres.items()]
        platforms = val.get("platforms") or []
        platform_names = []
        if isinstance(platforms, dict):
            platform_names = [_norm_platform_name(k) for k, v in platforms.items() if v]
        elif isinstance(platforms, list):
            platform_names = [_norm_platform_name(pl) for pl in platforms if pl]
        rd = val.get("release_date")
        if isinstance(rd, dict):
            release_str = str(rd.get("date") or rd.get("released") or "")
        else:
            release_str = str(rd or val.get("released") or "")
        return aid, {
            "name": str(val.get("name") or ""),
            "releaseDate": release_str,
            "genres": genre_names,
            "platforms": platform_names,
            "type": str(val.get("type") or "game"),
        }

    try:
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=8) as ex:
            for res in ex.map(_one, ids):
                if res:
                    out[res[0]] = res[1]
    except Exception:
        for aid in ids:
            r = _one(aid)
            if r:
                out[r[0]] = r[1]
    return out


def _release_year(release_date) -> str:
    s = str(release_date or "")
    m = re.search(r"(19|20)\d{2}", s)
    return m.group(0) if m else ""




# --- IGDB v4 (Twitch OAuth app) ---
IGDB_CLIENT_ID = os.environ.get("IGDB_CLIENT_ID", "")
IGDB_CLIENT_SECRET = os.environ.get("IGDB_CLIENT_SECRET", "")
IGDB_API = "https://api.igdb.com/v4"
_IGDB_TOKEN = {"token": "", "expires": 0}

def _igdb_token():
    if _IGDB_TOKEN["token"] and _IGDB_TOKEN["expires"] > now_ms() + 60000:
        return _IGDB_TOKEN["token"]
    if not IGDB_CLIENT_ID or not IGDB_CLIENT_SECRET:
        return None
    try:
        body = ("client_id=" + IGDB_CLIENT_ID + "&client_secret=" + IGDB_CLIENT_SECRET + "&grant_type=client_credentials").encode("utf-8")
        req = urllib.request.Request("https://id.twitch.tv/oauth2/token", data=body, method="POST", headers={"Content-Type": "application/x-www-form-urlencoded"})
        with urllib.request.urlopen(req, timeout=10) as resp:
            j = json.loads(resp.read().decode("utf-8") or "{}")
        tok = j.get("access_token")
        if not tok:
            return None
        _IGDB_TOKEN["token"] = tok
        _IGDB_TOKEN["expires"] = now_ms() + int(j.get("expires_in", 3600)) * 1000
        return tok
    except Exception:
        return None

def _igdb_query(endpoint: str, body: str, timeout: int = 10):
    token = _igdb_token()
    if not token:
        return None
    try:
        req = urllib.request.Request(IGDB_API + "/" + endpoint, data=body.encode("utf-8"), method="POST",
                                     headers={"Client-ID": IGDB_CLIENT_ID, "Authorization": "Bearer " + token, "Content-Type": "text/plain", "Accept": "application/json"})
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            txt = resp.read().decode("utf-8") or "[]"
        return json.loads(txt)
    except Exception:
        return None

def _igdb_norm_platform(name) -> str:
    key = str(name or "").lower().strip()
    if not key:
        return ""
    if key in ("pc", "pc (microsoft windows)", "windows", "microsoft windows", "dos", "linux", "mac", "osx", "macos", "x"):
        return "PC"
    if key.startswith("playstation"):
        return "PlayStation"
    if key.startswith("xbox"):
        return "Xbox"
    if key.startswith("nintendo"):
        return "Nintendo Switch"
    if key.startswith("sega"):
        return "Sega"
    if key.startswith("atari"):
        return "Atari"
    return key

def _igdb_search(q, year="", genre="", platform="", limit=24, offset=0):
    """Fresh IGDB search; only main games (game_type=0); combined year+genre+platform; popular sort."""
    where = ["game_type = 0", "version_parent = null", "parent_game = null"]
    if q and q.strip():
        safe = q.strip().replace('"', '').replace('\\', ' ')
        where.append('(name ~ *"' + safe + '"* | slug ~ *"' + safe.lower() + '"*)')
    if year:
        try:
            y = int(str(year))
            start = _year_to_unix(y); end = _year_to_unix(y + 1)
            where.append("first_release_date >= " + str(start) + " & first_release_date < " + str(end))
        except Exception:
            pass
    if platform:
        pl = _igdb_norm_platform(platform)
        where.append('platforms.name ~ *"' + pl + '"*')
    genre_canon = _norm_genre_igdb(genre) if genre else ""
    if genre_canon:
        where.append('genres.name ~ *"' + genre_canon + '"*')
    body = ("fields id,name,slug,first_release_date,genres.name,platforms.name,cover.image_id,external_games.category,external_games.uid,game_type,total_rating_count; "
            "where " + " & ".join(where) + "; sort total_rating_count desc; limit " + str(max(1, limit + offset + 10)) + ";")
    data = _igdb_query("games", body) or []
    out = []
    for g in data:
        if not isinstance(g, dict):
            continue
        name = str(g.get("name") or "").strip()
        gid = str(g.get("id") or "")
        if not name or not gid:
            continue
        genres = [str(x.get("name")) for x in (g.get("genres") or []) if isinstance(x, dict) and x.get("name")]
        platforms = [_igdb_norm_platform(x.get("name")) for x in (g.get("platforms") or []) if isinstance(x, dict) and x.get("name")]
        frd = g.get("first_release_date")
        release_date = _unix_year_str(frd)
        cover = ""
        c = g.get("cover")
        if isinstance(c, dict) and c.get("image_id"):
            cover = "https://images.igdb.com/igdb/image/upload/t_cover_big/" + str(c.get("image_id")) + ".jpg"
        steam_app_id = _igdb_steam_appid(g.get("external_games") or [])
        if genre_canon and not any(genre_canon in str(x).lower() for x in genres if str(x).strip()):
            continue
        if platform and _igdb_norm_platform(platform).lower() not in [x.lower() for x in platforms if x]:
            continue
        out.append({"id": "igdb_" + gid, "name": name, "steamAppId": steam_app_id, "cover": cover, "releaseDate": release_date,
                    "genres": genres, "platforms": platforms, "source": "igdb", "type": "game", "igdbId": gid,
                    "popularity": g.get("total_rating_count")  or 0})
    page = out[offset:offset + max(1, limit)]
    return page

def _norm_genre_igdb(genre) -> str:
    g = str(genre or "").strip().lower()
    mapping = {"rpg": "role-playing", "role-playing (rpg)": "role-playing", "strategy": "strategy", "action": "action", "adventure": "adventure", "shooter": "shooter", "simulation": "simulation", "sports": "sports", "racing": "racing", "fighting": "fighting", "indie": "indie", "puzzle": "puzzle", "platformer": "platform", "platform": "platform", "horror": "horror", "card game": "card & board game", "card & board game": "card & board game", "mmo": "mmo", "survival": "survival", "sandbox": "sandbox", "stealth": "stealth", "visual novel": "visual novel", "arcade": "arcade", "music": "music", "tactical": "tactical"}
    return mapping.get(g, g)

def _igdb_steam_appid(external_games) -> str:
    STEAM_CATS = {"1", "steam"}
    for e in external_games or []:
        if not isinstance(e, dict):
            continue
        cat = str(e.get("category") or e.get("external_game_source") or "").lower()
        uid = str(e.get("uid") or "").strip()
        if cat in STEAM_CATS or cat == "1":
            return uid
    return ""

def _year_to_unix(y: int) -> int:
    import datetime as _dt
    return int(_dt.datetime(y, 1, 1, tzinfo=_dt.timezone.utc).timestamp())

def _unix_year_str(ts) -> str:
    try:
        import datetime as _dt
        return _dt.datetime.fromtimestamp(int(ts), tz=_dt.timezone.utc).strftime("%Y")
    except Exception:
        return ""

def _igdb_available() -> bool:
    return bool(IGDB_CLIENT_ID and IGDB_CLIENT_SECRET)


# --- Media catalog (music / movies / series / anime) ---
WIDGET_CATEGORIES = ("games", "music", "video")
WIDGET_TYPES = {
    "games": ("game",),
    "music": ("track", "album", "artist"),
    "video": ("movie", "series", "anime"),
}
_MEDIA_CACHE = {}
_MEDIA_CACHE_LOCK = threading.Lock()


def _year_from_text(value) -> str:
    m = re.search(r"(19|20)\d{2}", str(value or ""))
    return m.group(0) if m else ""


def _safe_media_url(value) -> str:
    v = str(value or "").strip()
    if not v:
        return ""
    if v.startswith("https://") or v.startswith("http://") or v.startswith("/uploads/"):
        return v[:1200]
    return ""


def _clean_media_item(item, category: str):
    if not isinstance(item, dict):
        return None
    gid = str(item.get("id") or "").strip()
    name = str(item.get("name") or "").strip()
    if not gid and not name:
        return None
    allowed = WIDGET_TYPES.get(category, ("game",))
    media_type = str(item.get("type") or allowed[0]).strip().lower()
    if media_type not in allowed:
        media_type = allowed[0]
    release = str(item.get("releaseDate") or item.get("year") or "").strip()[:40]
    year = str(item.get("year") or "").strip()[:12] or _year_from_text(release)
    return {
        "id": gid or (category + "_" + _slugify_game(name)),
        "name": name or gid,
        "cover": _safe_media_url(item.get("cover") or item.get("image")),
        "subtitle": str(item.get("subtitle") or "").strip()[:300],
        "year": year,
        "releaseDate": release,
        "source": str(item.get("source") or "")[:40],
        "type": media_type,
        "url": _safe_media_url(item.get("url")),
    }


def _clean_media_list(items, category: str, limit: int) -> list:
    out, seen = [], set()
    if not isinstance(items, list):
        return out
    for item in items:
        cleaned = _clean_media_item(item, category)
        if not cleaned:
            continue
        key = cleaned["id"] or cleaned["name"].lower()
        if key in seen:
            continue
        seen.add(key)
        out.append(cleaned)
        if len(out) >= limit:
            break
    return out


CUSTOM_LAYERS = ("draw", "overlay", "frame")


def _clamp_float(value, low: float, high: float, default: float = 0.0) -> float:
    try:
        v = float(value)
    except (TypeError, ValueError):
        return default
    if v != v or v in (float("inf"), float("-inf")):
        return default
    return max(low, min(high, v))


def _default_customization() -> dict:
    return {"draw": [], "overlay": [], "frame": [], "stickers": []}


def _clean_strokes(raw, max_strokes: int = 260, max_points: int = 600, max_total: int = 12000) -> list:
    if not isinstance(raw, list):
        return []
    out, total = [], 0
    for stroke in raw[:max_strokes]:
        if not isinstance(stroke, dict):
            continue
        pts = []
        for point in (stroke.get("points") or [])[:max_points]:
            if not isinstance(point, (list, tuple)) or len(point) < 2:
                continue
            pts.append([
                round(_clamp_float(point[0], 0.0, 1.0), 4),
                round(_clamp_float(point[1], 0.0, 1.0), 4),
            ])
            total += 1
            if total >= max_total:
                break
        if len(pts) < 2:
            continue
        out.append({
            "color": _clean_color(stroke.get("color"), "#ffffff"),
            "width": round(_clamp_float(stroke.get("width"), 1.0, 40.0, 4.0), 2),
            "erase": bool(stroke.get("erase")),
            "points": pts,
        })
        if total >= max_total:
            break
    return out


def _clean_stickers(raw) -> list:
    if not isinstance(raw, list):
        return []
    out, seen = [], set()
    for row in raw[:5]:
        if not isinstance(row, dict):
            continue
        url = _safe_media_url(row.get("url"))
        if not url:
            continue
        sid = str(row.get("id") or "").strip()[:80] or ("sticker_" + uuid.uuid4().hex[:10])
        if sid in seen:
            continue
        seen.add(sid)
        crop_raw = row.get("crop") if isinstance(row.get("crop"), dict) else {}
        cx = _clamp_float(crop_raw.get("x"), 0.0, 1.0, 0.0)
        cy = _clamp_float(crop_raw.get("y"), 0.0, 1.0, 0.0)
        cw = _clamp_float(crop_raw.get("w"), 0.01, 1.0, 1.0)
        ch = _clamp_float(crop_raw.get("h"), 0.01, 1.0, 1.0)
        cw = min(cw, 1.0 - cx)
        ch = min(ch, 1.0 - cy)
        if cw < 0.01 or ch < 0.01:
            continue
        out.append({
            "id": sid,
            "url": url,
            "name": str(row.get("name") or "sticker")[:80],
            "x": round(_clamp_float(row.get("x"), -0.5, 1.5, 0.35), 4),
            "y": round(_clamp_float(row.get("y"), -0.5, 1.5, 0.35), 4),
            "w": round(_clamp_float(row.get("w"), 0.02, 1.5, 0.2), 4),
            "h": round(_clamp_float(row.get("h"), 0.02, 1.5, 0.2), 4),
            "rot": round(_clamp_float(row.get("rot"), -180.0, 180.0, 0.0), 2),
            "opacity": round(_clamp_float(row.get("opacity"), 0.05, 1.0, 1.0), 2),
            "ar": round(_clamp_float(row.get("ar"), 0.05, 10.0, 1.0), 4),
            "crop": {
                "x": round(cx, 4),
                "y": round(cy, 4),
                "w": round(cw, 4),
                "h": round(ch, 4),
            },
        })
    return out


def _clean_customization(raw):
    if not isinstance(raw, dict):
        return None
    out = _default_customization()
    for layer in CUSTOM_LAYERS:
        out[layer] = _clean_strokes(raw.get(layer))
    out["stickers"] = _clean_stickers(raw.get("stickers"))
    return out


def _default_widgets() -> dict:
    return {cat: {"favorite": None, "favorites": [], "wishlist": []} for cat in WIDGET_CATEGORIES}


def _clean_widgets(raw):
    if not isinstance(raw, dict):
        return None
    out = _default_widgets()
    for cat in WIDGET_CATEGORIES:
        src = raw.get(cat)
        if not isinstance(src, dict):
            continue
        out[cat]["favorite"] = _clean_media_item(src.get("favorite"), cat)
        out[cat]["favorites"] = _clean_media_list(src.get("favorites"), cat, 20)
        out[cat]["wishlist"] = _clean_media_list(src.get("wishlist"), cat, 100)
    return out


def _widgets_for_user(u: dict) -> dict:
    if not isinstance(u, dict):
        return _default_widgets()
    widgets = _clean_widgets(u.get("widgets"))
    if widgets is None:
        widgets = _default_widgets()
        widgets["games"]["favorite"] = _clean_media_item(u.get("favoriteGame"), "games")
        widgets["games"]["favorites"] = _clean_media_list(u.get("favoriteGames"), "games", 20)
        widgets["games"]["wishlist"] = _clean_media_list(u.get("wishlist"), "games", 100)
    return widgets


def _media_cached(key: str, loader, ttl: int = 300):
    stamp = time.time()
    with _MEDIA_CACHE_LOCK:
        hit = _MEDIA_CACHE.get(key)
        if hit and hit[0] > stamp:
            return copy.deepcopy(hit[1])
    value = loader()
    if not isinstance(value, list):
        value = []
    with _MEDIA_CACHE_LOCK:
        if len(_MEDIA_CACHE) > 240:
            _MEDIA_CACHE.clear()
        _MEDIA_CACHE[key] = (stamp + (ttl if value else 30), value)
    return copy.deepcopy(value)


def _music_search(q: str, media_type: str, limit: int) -> list:
    media_type = media_type if media_type in WIDGET_TYPES["music"] else "track"
    key = "music|" + media_type + "|" + q.lower() + "|" + str(limit)

    def load():
        try:
            if media_type == "track":
                endpoint = "search"
            elif media_type == "album":
                endpoint = "search/album"
            else:
                endpoint = "search/artist"
            data = _fetch_remote_json(
                "https://api.deezer.com/" + endpoint + "?q=" + quote(q, safe="") + "&limit=" + str(limit),
                timeout=8,
            )
            rows = data.get("data") if isinstance(data, dict) else []
            out = []
            for row in rows or []:
                if not isinstance(row, dict):
                    continue
                rid = str(row.get("id") or "").strip()
                if not rid:
                    continue
                artist = row.get("artist") if isinstance(row.get("artist"), dict) else {}
                album = row.get("album") if isinstance(row.get("album"), dict) else {}
                if media_type == "track":
                    name = str(row.get("title") or "").strip()
                    cover = album.get("cover_medium") or album.get("cover_big") or album.get("cover") or ""
                    subtitle = str(artist.get("name") or "").strip()
                    album_name = str(album.get("title") or "").strip()
                    if album_name:
                        subtitle = (subtitle + " · " if subtitle else "") + album_name
                    year = _year_from_text(album.get("release_date"))
                elif media_type == "album":
                    name = str(row.get("title") or "").strip()
                    cover = row.get("cover_medium") or row.get("cover_big") or row.get("cover") or ""
                    subtitle = str(artist.get("name") or "").strip()
                    nb = row.get("nb_tracks")
                    if isinstance(nb, int) and nb > 0:
                        subtitle = (subtitle + " · " if subtitle else "") + str(nb) + " треков"
                    year = _year_from_text(row.get("release_date"))
                else:
                    name = str(row.get("name") or "").strip()
                    cover = row.get("picture_medium") or row.get("picture_big") or row.get("picture") or ""
                    subtitle = "Исполнитель"
                    nb = row.get("nb_album")
                    if isinstance(nb, int) and nb > 0:
                        subtitle += " · " + str(nb) + " альбомов"
                    year = ""
                if not name:
                    continue
                out.append({
                    "id": "deezer_" + media_type + "_" + rid,
                    "name": name,
                    "cover": cover,
                    "subtitle": subtitle,
                    "year": year,
                    "releaseDate": year,
                    "source": "deezer",
                    "type": media_type,
                    "url": str(row.get("link") or ""),
                })
            return out
        except Exception:
            return []

    return _media_cached(key, load)


def _cinemeta_search(q: str, kind: str, limit: int) -> list:
    key = "cinemeta|" + kind + "|" + q.lower() + "|" + str(limit)

    def load():
        try:
            url = "https://v3-cinemeta.strem.io/catalog/" + kind + "/top/search=" + quote(q, safe="") + ".json"
            data = _fetch_remote_json(url, timeout=8)
            metas = data.get("metas") if isinstance(data, dict) else []
            out = []
            for meta in metas or []:
                if not isinstance(meta, dict):
                    continue
                imdb_id = str(meta.get("imdb_id") or meta.get("id") or "").strip()
                name = str(meta.get("name") or "").strip()
                if not name:
                    continue
                year = _year_from_text(meta.get("releaseInfo"))
                type_label = "Фильм" if kind == "movie" else "Сериал"
                media_type = "movie" if kind == "movie" else "series"
                out.append({
                    "id": "imdb_" + (imdb_id or _slugify_game(name)),
                    "name": name,
                    "cover": str(meta.get("poster") or ""),
                    "subtitle": (year + " · " if year else "") + type_label,
                    "year": year,
                    "releaseDate": year,
                    "source": "imdb",
                    "type": media_type,
                    "url": ("https://www.imdb.com/title/" + imdb_id + "/") if imdb_id.startswith("tt") else "",
                })
                if len(out) >= limit:
                    break
            return out
        except Exception:
            return []

    return _media_cached(key, load, ttl=180)


def _anilist_search(q: str, limit: int) -> list:
    key = "anilist|" + q.lower() + "|" + str(limit)

    def load():
        try:
            query = (
                "query($s:String,$n:Int){Page(perPage:$n){media(search:$s,type:ANIME,isAdult:false,sort:POPULARITY_DESC){"
                "id title{romaji english} coverImage{large} startDate{year} format siteUrl}}}"
            )
            data = _post_remote_json(
                "https://graphql.anilist.co",
                {"query": query, "variables": {"s": q, "n": max(1, limit)}},
                timeout=8,
            )
            page = ((data.get("data") or {}).get("Page") or {}) if isinstance(data, dict) else {}
            media = page.get("media") if isinstance(page, dict) else []
            format_labels = {
                "TV": "ТВ", "TV_SHORT": "ТВ-короткий", "MOVIE": "фильм",
                "SPECIAL": "спешл", "OVA": "OVA", "ONA": "ONA", "MUSIC": "клип",
            }
            out = []
            for row in media or []:
                if not isinstance(row, dict):
                    continue
                rid = str(row.get("id") or "").strip()
                titles = row.get("title") if isinstance(row.get("title"), dict) else {}
                name = str(titles.get("english") or titles.get("romaji") or "").strip()
                if not name:
                    continue
                year = str(((row.get("startDate") or {}).get("year")) or "")
                fmt = format_labels.get(str(row.get("format") or ""), str(row.get("format") or ""))
                subtitle = (year + " · " if year else "") + "Аниме"
                if fmt:
                    subtitle += " · " + fmt
                cover = ""
                images = row.get("coverImage") if isinstance(row.get("coverImage"), dict) else {}
                if images:
                    cover = str(images.get("large") or images.get("medium") or "")
                out.append({
                    "id": "anilist_" + (rid or _slugify_game(name)),
                    "name": name,
                    "cover": cover,
                    "subtitle": subtitle,
                    "year": year,
                    "releaseDate": year,
                    "source": "anilist",
                    "type": "anime",
                    "url": str(row.get("siteUrl") or ("https://anilist.co/anime/" + rid if rid else "")),
                })
                if len(out) >= limit:
                    break
            return out
        except Exception:
            return []

    return _media_cached(key, load, ttl=180)


def _video_search(q: str, limit: int) -> list:
    per_source = max(4, min(12, limit))
    key = "video|" + q.lower() + "|" + str(limit)

    def load():
        try:
            with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
                futures = [
                    pool.submit(_cinemeta_search, q, "movie", per_source),
                    pool.submit(_cinemeta_search, q, "series", per_source),
                    pool.submit(_anilist_search, q, per_source),
                ]
                buckets = []
                for future in futures:
                    try:
                        buckets.append(future.result())
                    except Exception:
                        buckets.append([])
            out = []
            index = 0
            while len(out) < limit:
                added = False
                for bucket in buckets:
                    if index < len(bucket):
                        out.append(bucket[index])
                        added = True
                        if len(out) >= limit:
                            break
                if not added:
                    break
                index += 1
            return out
        except Exception:
            return []

    return _media_cached(key, load, ttl=180)


def _media_search_payload(query: str) -> dict:
    try:
        params = parse_qs(query)
    except Exception:
        params = {}
    kind = (params.get("kind") or ["music"])[0].strip().lower()
    q = (params.get("q") or [""])[0].strip()[:200]
    try:
        limit = int((params.get("limit") or ["24"])[0])
    except (TypeError, ValueError):
        limit = 24
    limit = max(1, min(limit, 40))
    if not q:
        return {"ok": True, "items": [], "query": "", "source": kind}
    if kind == "music":
        media_type = (params.get("type") or ["track"])[0].strip().lower()
        if media_type not in WIDGET_TYPES["music"]:
            media_type = "track"
        return {
            "ok": True,
            "items": _music_search(q, media_type, limit),
            "query": q,
            "source": "deezer",
            "mediaType": media_type,
        }
    if kind == "video":
        return {
            "ok": True,
            "items": _video_search(q, limit),
            "query": q,
            "source": "imdb+anilist",
        }
    return {"ok": False, "error": "Неизвестный тип медиа"}


# --- Music API (Deezer search + related artists + cached previews) ---
_MUSIC_DL_LOCK = threading.Lock()
_MUSIC_CACHE_LOCK = threading.Lock()
_MUSIC_CACHE = {}


def _music_cached(key: str, loader, ttl: int = 300):
    stamp = time.time()
    with _MUSIC_CACHE_LOCK:
        hit = _MUSIC_CACHE.get(key)
        if hit and hit[0] > stamp:
            return copy.deepcopy(hit[1])
    value = loader()
    with _MUSIC_CACHE_LOCK:
        if len(_MUSIC_CACHE) > 400:
            _MUSIC_CACHE.clear()
        _MUSIC_CACHE[key] = (stamp + (ttl if value else 45), value)
    return copy.deepcopy(value)


def _music_norm(value) -> str:
    return re.sub(r"[^0-9a-zа-яё]+", "", str(value or "").casefold())


_LOCAL_AUDIO = None
_LOCAL_AUDIO_LOCK = threading.Lock()


def _local_audio_index() -> list:
    global _LOCAL_AUDIO
    if _LOCAL_AUDIO is not None:
        return _LOCAL_AUDIO
    with _LOCAL_AUDIO_LOCK:
        if _LOCAL_AUDIO is not None:
            return _LOCAL_AUDIO
        items = []
        base = ROOT / "media"
        if base.is_dir():
            for path in sorted(base.rglob("*.mp3")):
                rel = path.relative_to(ROOT).as_posix()
                stem = path.stem
                if " - " in stem:
                    artist, title = stem.split(" - ", 1)
                else:
                    artist, title = "", stem
                items.append({
                    "path": "/" + quote(rel),
                    "artist": artist.strip(),
                    "title": title.strip(),
                    "artist_key": _music_norm(artist),
                    "title_key": _music_norm(title),
                })
        _LOCAL_AUDIO = items
        return items


def _local_audio_for(artist: str, title: str):
    title_key = _music_norm(title)
    if not title_key:
        return None
    artist_key = _music_norm(artist)
    modifiers = ("slowed", "spedup", "remix", "instrumental", "live", "cover", "nightcore", "reverb", "8d", "extended", "edit", "acoustic")
    best = None
    for item in _local_audio_index():
        item_title = item["title_key"]
        if not item_title:
            continue
        if item_title == title_key:
            score = 3
        elif len(item_title) > 3 and item_title in title_key:
            extra = title_key.replace(item_title, "", 1)
            if any(mod in extra for mod in modifiers):
                continue
            score = 2
        elif len(title_key) > 3 and title_key in item_title:
            extra = item_title.replace(title_key, "", 1)
            if any(mod in extra for mod in modifiers):
                continue
            score = 2
        else:
            continue
        if artist_key and item["artist_key"]:
            if item["artist_key"] in artist_key or artist_key in item["artist_key"]:
                score += 3
            else:
                continue
        if best is None or score > best[0]:
            best = (score, item)
    return best[1] if best else None


def _dz_json(path: str, timeout: int = 9):
    return _fetch_remote_json("https://api.deezer.com/" + str(path).lstrip("/"), timeout=timeout)


# --- Audius: бесплатный API с полными треками (без ключа) ---
_AUDIUS_HOSTS_AT = 0.0
_AUDIUS_HOSTS = []
_AUDIUS_DOWN_UNTIL = 0.0
_AUDIUS_LOCK = threading.Lock()


def _audius_available() -> bool:
    return time.time() >= _AUDIUS_DOWN_UNTIL


def _audius_mark_down(seconds: int = 900) -> None:
    global _AUDIUS_DOWN_UNTIL
    _AUDIUS_DOWN_UNTIL = time.time() + seconds


def _audius_hosts():
    global _AUDIUS_HOSTS_AT, _AUDIUS_HOSTS
    stamp = time.time()
    with _AUDIUS_LOCK:
        if _AUDIUS_HOSTS and stamp - _AUDIUS_HOSTS_AT < 600:
            return list(_AUDIUS_HOSTS)
    hosts = []
    try:
        data = _fetch_remote_json("https://api.audius.co", timeout=4)
        for row in (data.get("data") or []):
            host = str(row or "").strip().rstrip("/")
            if host.startswith("http://") or host.startswith("https://"):
                hosts.append(host)
    except Exception:
        hosts = []
    if not hosts:
        hosts = ["https://api.audius.co"]
    with _AUDIUS_LOCK:
        _AUDIUS_HOSTS = hosts[:3]
        _AUDIUS_HOSTS_AT = stamp
    return list(_AUDIUS_HOSTS)


def _audius_json(path: str, timeout: int = 5):
    if not _audius_available():
        return {}
    last = None
    for host in _audius_hosts():
        try:
            return _fetch_remote_json(host.rstrip("/") + path, timeout=timeout)
        except Exception as exc:
            last = exc
    if last:
        _audius_mark_down()
    return {}


def _audius_find(artist: str, title: str):
    title_key = _music_norm(title)
    artist_key = _music_norm(artist)
    if not title_key:
        return None
    query = (str(artist or "").strip() + " " + str(title or "").strip()).strip()[:180]
    data = _audius_json("/v1/tracks/search?query=" + quote(query) + "&app_name=MashApp&limit=12")
    modifiers = ("slowed", "spedup", "remix", "instrumental", "live", "cover", "nightcore", "reverb", "8d", "extended", "edit", "acoustic", "reaction")
    best = None
    for row in (data.get("data") or []):
        if not isinstance(row, dict) or row.get("is_streamable") is False:
            continue
        track_id = str(row.get("id") or "").strip()
        row_title = str(row.get("title") or "").strip()
        user = row.get("user") if isinstance(row.get("user"), dict) else {}
        row_artist = str(user.get("name") or row.get("artist") or "").strip()
        if not track_id or not row_title:
            continue
        row_title_key = _music_norm(row_title)
        row_artist_key = _music_norm(row_artist)
        if row_title_key == title_key:
            score = 6
        elif len(row_title_key) > 3 and (row_title_key in title_key or title_key in row_title_key):
            extra = (row_title_key + title_key).replace(title_key, "", 1) if title_key in row_title_key else (row_title_key + title_key).replace(row_title_key, "", 1)
            if any(mod in extra for mod in modifiers):
                continue
            score = 3
        else:
            continue
        if artist_key and row_artist_key:
            if row_artist_key == artist_key:
                score += 5
            elif row_artist_key in artist_key or artist_key in row_artist_key:
                score += 3
            else:
                continue
        elif artist_key and not row_artist_key:
            continue
        duration = as_int(row.get("duration"))
        if duration and duration < 45:
            continue
        entry = {
            "id": track_id,
            "title": row_title,
            "artist": row_artist,
            "duration": duration,
            "src": "/api/music/audius?id=" + quote(track_id),
            "full": True,
            "source": "audius",
            "url": str(row.get("permalink") or row.get("link") or ""),
        }
        if best is None or score > best[0]:
            best = (score, entry)
    return best[1] if best else None


def _audius_stream_url(track_id: str):
    track_id = str(track_id or "").strip()
    if not track_id or not _audius_available():
        return ""
    for host in _audius_hosts():
        if host:
            return host.rstrip("/") + "/v1/tracks/" + quote(track_id) + "/stream?app_name=MashApp"
    return ""


_AUDIUS_CACHE = {}
_AUDIUS_CACHE_LOCK = threading.Lock()
_AUDIUS_BUSY = threading.Lock()


def _audius_full_track(artist: str, title: str):
    artist = str(artist or "").strip()
    title = str(title or "").strip()
    if not title or not _audius_available():
        return None
    key = _music_norm(artist) + "|" + _music_norm(title)
    stamp = time.time()
    with _AUDIUS_CACHE_LOCK:
        hit = _AUDIUS_CACHE.get(key)
        if hit and hit[0] > stamp:
            return hit[1]
    # Одновременно ищем только один трек: зависший DNS не плодит потоки.
    if not _AUDIUS_BUSY.acquire(blocking=False):
        return None
    try:
        found = _audius_find(artist, title) or None
    except Exception:
        found = None
    finally:
        _AUDIUS_BUSY.release()
    ttl = 1800 if found else 600
    with _AUDIUS_CACHE_LOCK:
        if len(_AUDIUS_CACHE) > 300:
            _AUDIUS_CACHE.clear()
        _AUDIUS_CACHE[key] = (stamp + ttl, found)
    return found


def _dz_artist(row) -> dict:
    if not isinstance(row, dict):
        return {}
    rid = str(row.get("id") or "").strip()
    name = str(row.get("name") or "").strip()
    if not rid or not name:
        return {}
    cover = row.get("picture_xl") or row.get("picture_big") or row.get("picture_medium") or row.get("picture") or ""
    return {
        "id": rid,
        "name": name,
        "cover": str(cover or ""),
        "coverSmall": str(row.get("picture_medium") or row.get("picture_small") or cover or ""),
        "nbAlbum": as_int(row.get("nb_album")),
        "fans": as_int(row.get("nb_fan")),
        "url": str(row.get("link") or ""),
        "source": "deezer",
    }


def _dz_track(row, reason: str = "") -> dict:
    if not isinstance(row, dict):
        return {}
    rid = str(row.get("id") or "").strip()
    title = str(row.get("title") or row.get("name") or "").strip()
    if not rid or not title:
        return {}
    artist = row.get("artist") if isinstance(row.get("artist"), dict) else {}
    album = row.get("album") if isinstance(row.get("album"), dict) else {}
    cover = (
        album.get("cover_xl") or album.get("cover_big") or album.get("cover_medium")
        or artist.get("picture_xl") or artist.get("picture_big") or artist.get("picture_medium")
        or ""
    )
    track = {
        "id": "dz_" + rid,
        "sourceId": rid,
        "source": "deezer",
        "title": title,
        "artist": str(artist.get("name") or "").strip(),
        "artistId": str(artist.get("id") or "").strip(),
        "album": str(album.get("title") or "").strip(),
        "cover": str(cover or ""),
        "src": "/api/music/stream?id=" + rid,
        "preview": str(row.get("preview") or ""),
        "duration": as_int(row.get("duration")),
        "bpm": float(row.get("bpm") or 0),
        "rank": as_int(row.get("rank")),
        "url": str(row.get("link") or ""),
        "reason": reason,
    }
    local = _local_audio_for(track["artist"], track["title"])
    if local:
        track["src"] = local["path"]
        track["full"] = True
        track["local"] = True
    return track


def _dz_album(row) -> dict:
    if not isinstance(row, dict):
        return {}
    rid = str(row.get("id") or "").strip()
    title = str(row.get("title") or "").strip()
    if not rid or not title:
        return {}
    artist = row.get("artist") if isinstance(row.get("artist"), dict) else {}
    cover = row.get("cover_xl") or row.get("cover_big") or row.get("cover_medium") or row.get("cover") or ""
    return {
        "id": rid,
        "title": title,
        "artist": str(artist.get("name") or "").strip(),
        "artistId": str(artist.get("id") or "").strip(),
        "cover": str(cover or ""),
        "nbTracks": as_int(row.get("nb_tracks")),
        "year": _year_from_text(row.get("release_date")),
        "url": str(row.get("link") or ""),
        "source": "deezer",
    }


def _music_artist_match(query: str, artists: list):
    qn = _music_norm(query)
    if not qn:
        return None
    for artist in artists or []:
        an = _music_norm(artist.get("name"))
        if not an:
            continue
        if an == qn:
            return artist
        if len(qn) >= 5 and (an.startswith(qn) or (qn.startswith(an) and len(an) >= 4)):
            return artist
    return None


def _music_search_payload_v2(query_string: str) -> dict:
    try:
        params = parse_qs(query_string)
    except Exception:
        params = {}
    q = (params.get("q") or [""])[0].strip()[:160]
    try:
        limit = int((params.get("limit") or ["24"])[0])
    except (TypeError, ValueError):
        limit = 24
    limit = max(4, min(limit, 40))
    if not q:
        return {"ok": True, "query": "", "mode": "empty", "tracks": [], "artists": [], "albums": [], "artist": None}

    key = "music2|" + q.casefold() + "|" + str(limit)

    def load():
        raw_tracks, raw_artists, raw_albums = [], [], []
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            futures = {
                "tracks": pool.submit(_dz_json, "search?q=" + quote(q, safe="") + "&limit=" + str(limit)),
                "artists": pool.submit(_dz_json, "search/artist?q=" + quote(q, safe="") + "&limit=6"),
                "albums": pool.submit(_dz_json, "search/album?q=" + quote(q, safe="") + "&limit=6"),
            }
            try:
                raw_tracks = (futures["tracks"].result() or {}).get("data") or []
            except Exception:
                raw_tracks = []
            try:
                raw_artists = (futures["artists"].result() or {}).get("data") or []
            except Exception:
                raw_artists = []
            try:
                raw_albums = (futures["albums"].result() or {}).get("data") or []
            except Exception:
                raw_albums = []

        tracks = [t for t in (_dz_track(r) for r in raw_tracks) if t]
        artists = [a for a in (_dz_artist(r) for r in raw_artists) if a]
        albums = [a for a in (_dz_album(r) for r in raw_albums) if a]

        match = _music_artist_match(q, artists)
        if match and tracks:
            exact = _music_norm(match.get("name")) == _music_norm(q)
            weak = (match.get("fans") or 0) < 9000 and (match.get("nbAlbum") or 0) < 2
            if weak:
                first_title = _music_norm(tracks[0].get("title"))
                if not exact or first_title == _music_norm(q):
                    match = None
        mode = "empty"
        artist_spotlight = None
        if match:
            mode = "artist"
            artist_spotlight = dict(match)
            try:
                info = _dz_json("artist/" + match["id"])
                merged = _dz_artist(info)
                if merged:
                    merged["nbAlbum"] = merged.get("nbAlbum") or artist_spotlight.get("nbAlbum") or 0
                    artist_spotlight = merged
                top = _dz_json("artist/" + match["id"] + "/top?limit=" + str(limit))
                top_tracks = [_dz_track(r) for r in ((top or {}).get("data") or [])]
                top_tracks = [t for t in top_tracks if t]
                if top_tracks:
                    tracks = top_tracks
            except Exception:
                pass
        elif tracks:
            mode = "track"
            anchor = tracks[0]
            akey = _music_norm(anchor.get("artist"))
            same = [t for t in tracks[1:] if akey and _music_norm(t.get("artist")) == akey]
            other = [t for t in tracks[1:] if not akey or _music_norm(t.get("artist")) != akey]
            more_by_artist = []
            if anchor.get("artistId"):
                artist_spotlight = {"id": anchor.get("artistId"), "name": anchor.get("artist"), "cover": "", "coverSmall": "", "nbAlbum": 0, "fans": 0, "url": "", "source": "deezer"}
                try:
                    info = _dz_json("artist/" + anchor["artistId"])
                    merged = _dz_artist(info)
                    if merged:
                        artist_spotlight = merged
                except Exception:
                    pass
                try:
                    top = _dz_json("artist/" + anchor["artistId"] + "/top?limit=10")
                    more_by_artist = [t for t in (_dz_track(r) for r in ((top or {}).get("data") or [])) if t]
                except Exception:
                    more_by_artist = []
            anchor_seen = {anchor.get("id"), anchor.get("sourceId")}
            extra = []
            for t in more_by_artist + same + other:
                if not t or t.get("id") in anchor_seen:
                    continue
                if t.get("sourceId") in anchor_seen:
                    continue
                anchor_seen.add(t.get("id"))
                anchor_seen.add(t.get("sourceId"))
                extra.append(t)
            tracks = [anchor] + extra
        elif artists:
            mode = "artist"
            artist_spotlight = dict(artists[0])
            try:
                top = _dz_json("artist/" + artist_spotlight["id"] + "/top?limit=" + str(limit))
                tracks = [t for t in (_dz_track(r) for r in ((top or {}).get("data") or [])) if t]
            except Exception:
                pass
        return {
            "ok": True,
            "query": q,
            "mode": mode,
            "artist": artist_spotlight,
            "anchorId": tracks[0]["id"] if mode == "track" and tracks else "",
            "tracks": tracks[:limit],
            "artists": artists,
            "albums": albums,
            "source": "deezer",
        }

    return _music_cached(key, load, ttl=600)


def _music_artist_payload(query_string: str) -> dict:
    try:
        params = parse_qs(query_string)
    except Exception:
        params = {}
    artist_id = (params.get("id") or [""])[0].strip()
    name = (params.get("name") or [""])[0].strip()[:160]
    try:
        limit = int((params.get("limit") or ["24"])[0])
    except (TypeError, ValueError):
        limit = 24
    limit = max(4, min(limit, 40))
    if not artist_id and not name:
        return {"ok": False, "error": "Нужен id или name"}

    key = "musicartist|" + artist_id + "|" + name.casefold() + "|" + str(limit)

    def load():
        if not artist_id:
            try:
                found = _dz_json("search/artist?q=" + quote(name, safe="") + "&limit=1")
                rows = (found or {}).get("data") or []
                aid = str((rows[0] or {}).get("id") or "") if rows else ""
            except Exception:
                aid = ""
        else:
            aid = artist_id
        if not aid:
            return {"ok": False, "error": "Исполнитель не найден"}
        info, top, albums, related = {}, {}, {}, {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            fs = {
                "info": pool.submit(_dz_json, "artist/" + aid),
                "top": pool.submit(_dz_json, "artist/" + aid + "/top?limit=" + str(limit)),
                "albums": pool.submit(_dz_json, "artist/" + aid + "/albums?limit=12"),
                "related": pool.submit(_dz_json, "artist/" + aid + "/related?limit=8"),
            }
            for k, fut in fs.items():
                try:
                    val = fut.result()
                except Exception:
                    val = {}
                if k == "info":
                    info = val
                elif k == "top":
                    top = val
                elif k == "albums":
                    albums = val
                else:
                    related = val
        artist = _dz_artist(info)
        tracks = [t for t in (_dz_track(r) for r in ((top or {}).get("data") or [])) if t]
        album_rows = [a for a in (_dz_album(r) for r in ((albums or {}).get("data") or [])) if a]
        rel = [a for a in (_dz_artist(r) for r in ((related or {}).get("data") or [])) if a]
        return {
            "ok": bool(artist),
            "artist": artist,
            "tracks": tracks,
            "albums": album_rows,
            "relatedArtists": rel,
            "source": "deezer",
        }

    return _music_cached(key, load, ttl=600)


def _music_recommendations_payload(query_string: str) -> dict:
    try:
        params = parse_qs(query_string)
    except Exception:
        params = {}
    artist_id = (params.get("artistId") or [""])[0].strip()
    artist_name = (params.get("artist") or [""])[0].strip()[:160]
    track_id = (params.get("trackId") or [""])[0].strip()
    track_name = (params.get("track") or [""])[0].strip()[:160]
    try:
        limit = int((params.get("limit") or ["12"])[0])
    except (TypeError, ValueError):
        limit = 12
    limit = max(4, min(limit, 20))

    key = "musicrec|" + artist_id + "|" + artist_name.casefold() + "|" + track_id + "|" + track_name.casefold() + "|" + str(limit)

    def load():
        seed_track = {}
        seed_artist = {}
        if track_id:
            try:
                row = _dz_json("track/" + re.sub(r"\D", "", track_id)[:20])
                seed_track = _dz_track(row)
                if isinstance(row, dict):
                    seed_artist = _dz_artist(row.get("artist") or {})
            except Exception:
                seed_track = {}
        if not seed_artist and artist_id:
            try:
                seed_artist = _dz_artist(_dz_json("artist/" + artist_id))
            except Exception:
                seed_artist = {}
        if not seed_artist and artist_name:
            try:
                rows = (_dz_json("search/artist?q=" + quote(artist_name, safe="") + "&limit=1") or {}).get("data") or []
                if rows:
                    seed_artist = _dz_artist(rows[0])
            except Exception:
                seed_artist = {}
        if not seed_track and track_name:
            try:
                rows = (_dz_json("search?q=" + quote(track_name, safe="") + "&limit=1") or {}).get("data") or []
                if rows:
                    seed_track = _dz_track(rows[0])
                    if not seed_artist:
                        seed_artist = _dz_artist((rows[0] or {}).get("artist") or {})
            except Exception:
                seed_track = {}

        related, top = [], []
        if seed_artist.get("id"):
            try:
                related = [a for a in (_dz_artist(r) for r in ((_dz_json("artist/" + seed_artist["id"] + "/related?limit=8") or {}).get("data") or [])) if a]
            except Exception:
                related = []
            try:
                top = [t for t in (_dz_track(r) for r in ((_dz_json("artist/" + seed_artist["id"] + "/top?limit=14") or {}).get("data") or [])) if t]
            except Exception:
                top = []

        similar = []
        seen = set()

        def push(track, reason=""):
            if not track or not track.get("id") or track["id"] in seen:
                return
            if track_id and track.get("sourceId") == re.sub(r"\D", "", track_id):
                return
            seen.add(track["id"])
            if reason:
                track["reason"] = reason
            similar.append(track)

        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
            futures = {}
            for rel in related[:6]:
                futures[rel["id"]] = (rel.get("name") or "", pool.submit(_dz_json, "artist/" + rel["id"] + "/top?limit=2"))
            for rel_id, (rel_name, fut) in futures.items():
                try:
                    rows = (fut.result() or {}).get("data") or []
                except Exception:
                    rows = []
                for row in rows:
                    push(_dz_track(row), rel_name)
                    if len(similar) >= limit:
                        break
                if len(similar) >= limit:
                    break
        for track in top:
            push(track, seed_artist.get("name") or "")
            if len(similar) >= limit:
                break
        if not similar and seed_artist.get("name"):
            try:
                rows = (_dz_json("search?q=" + quote(seed_artist["name"], safe="") + "&limit=" + str(limit + 4)) or {}).get("data") or []
                for row in rows:
                    push(_dz_track(row), seed_artist.get("name") or "")
            except Exception:
                pass

        popular = []
        if not seed_artist:
            try:
                rows = (_dz_json("chart/0/tracks?limit=" + str(limit)) or {}).get("data") or []
                popular = [t for t in (_dz_track(r, "Популярно сейчас") for r in rows) if t]
            except Exception:
                popular = []

        return {
            "ok": True,
            "seed": {"artist": seed_artist, "track": seed_track},
            "relatedArtists": related[:8],
            "similar": similar[:limit],
            "popular": popular[:limit],
            "source": "deezer",
        }

    return _music_cached(key, load, ttl=420)


def _music_stream_file(track_id) -> Path:
    safe = re.sub(r"\D", "", str(track_id or ""))[:20]
    if not safe:
        return None
    MUSIC_CACHE_DIR.mkdir(parents=True, exist_ok=True)
    target = MUSIC_CACHE_DIR / (safe + ".mp3")
    try:
        if target.exists() and target.stat().st_size > 1024:
            return target
    except OSError:
        return None
    with _MUSIC_DL_LOCK:
        try:
            if target.exists() and target.stat().st_size > 1024:
                return target
        except OSError:
            pass
        try:
            data = _dz_json("track/" + safe, timeout=10)
            preview = str((data or {}).get("preview") or "").strip()
            if not preview.startswith("http"):
                return None
            req = urllib.request.Request(preview, headers={
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Safari/537.36",
                "Accept": "audio/mpeg,audio/*;q=0.9,*/*;q=0.8",
            })
            tmp = target.with_suffix(".part")
            with urllib.request.urlopen(req, timeout=25) as resp, open(tmp, "wb") as fh:
                total = 0
                while True:
                    chunk = resp.read(65536)
                    if not chunk:
                        break
                    total += len(chunk)
                    if total > 16 * 1024 * 1024:
                        raise ValueError("preview too large")
                    fh.write(chunk)
            if total < 1024:
                try:
                    tmp.unlink()
                except OSError:
                    pass
                return None
            tmp.replace(target)
            return target
        except Exception:
            close = target.with_suffix(".part")
            try:
                if close.exists():
                    close.unlink()
            except OSError:
                pass
            return None


# --- Authorization / profiles (separate from mashup/itogi protocol-4 sync) ---
USERS_LOCK = threading.Lock()

_ALLOWED_NAME_STYLES = ("default", "bold", "italic", "serif", "mono", "cursive", "neon", "gradient")


def _users_path():
    return DATA_DIR / "users.json"


def _read_users() -> list:
    try:
        p = _users_path()
        if p.exists():
            data = json.loads(p.read_text(encoding="utf-8"))
            return data if isinstance(data, list) else []
    except Exception:
        pass
    return []


def _write_users(users: list):
    DATA_DIR.mkdir(exist_ok=True)
    tmp = _users_path().with_suffix(".tmp")
    tmp.write_text(json.dumps(users, ensure_ascii=False, indent=2), encoding="utf-8")
    tmp.replace(_users_path())


def _norm_login(login) -> str:
    return str(login or "").strip().lower()


def _hash_password(password: str, salt: str) -> str:
    return hashlib.scrypt(password.encode("utf-8"), salt=salt.encode("utf-8"), n=16384, r=8, p=1, dklen=64).hex()


def _clean_color(value, fallback="#e11d48") -> str:
    v = str(value or "").strip()
    if re.fullmatch(r"#[0-9a-fA-F]{6}", v):
        return v.lower()
    if re.fullmatch(r"#[0-9a-fA-F]{3}", v):
        return ("#" + "".join(ch * 2 for ch in v[1:])).lower()
    return fallback


def _as_str_list(value) -> list:
    """Нормализует список строк. Поддерживает старый формат, где список был сохранён строкой."""
    if isinstance(value, list):
        out = []
        for item in value:
            s = str(item or "").strip()
            if s and s not in out:
                out.append(s[:80])
        return out
    if isinstance(value, str):
        s = value.strip()
        if not s:
            return []
        if s.startswith("[") and s.endswith("]"):
            try:
                parsed = ast.literal_eval(s)
                if isinstance(parsed, (list, tuple, set)):
                    return _as_str_list(list(parsed))
            except Exception:
                pass
        return [s[:80]]
    return []


def _as_dict(value) -> dict:
    return value if isinstance(value, dict) else {}


def _is_admin(u) -> bool:
    if not isinstance(u, dict):
        return False
    if u.get("isAdmin") is True:
        return True
    role = str(u.get("role") or "").strip().lower()
    return role in ("admin", "administrator", "главный администратор", "администратор")


def _is_chief_admin(u) -> bool:
    if not isinstance(u, dict):
        return False
    role = str(u.get("role") or "").strip().lower()
    return role.startswith("главный") or role in ("chief administrator", "chief admin")


def _public_user(u) -> dict:
    if not isinstance(u, dict):
        return {}
    widgets = _widgets_for_user(u)
    games = widgets.get("games") or {}
    return {
        "userId": u.get("user_id"),
        "login": u.get("login"),
        "displayName": u.get("displayName") or u.get("login") or "",
        "avatar": u.get("avatar") or "",
        "banner": u.get("banner") or "",
        "bannerPos": u.get("bannerPos") or "50% 50%",
        "bannerZoom": float(u.get("bannerZoom") or 1),
        "bannerColor": u.get("bannerColor") or u.get("preferredColor") or "#e11d48",
        "preferredColor": u.get("preferredColor") or "#e11d48",
        "bio": u.get("bio") or "",
        "status": u.get("status") or "",
        "nameStyle": u.get("nameStyle") or "default",
        "badge": u.get("badge") or "",
        "achievements": _as_str_list(u.get("achievements")),
        "achievementProgress": _as_dict(u.get("achievementProgress")),
        "role": str(u.get("role") or "Участник"),
        "isAdmin": _is_admin(u),
        "tierLists": u.get("tierLists") or 0,
        "wheelSpins": u.get("wheelSpins") or 0,
        "participatedYear2026": u.get("participatedYear2026") or False,
        "favoriteGame": games.get("favorite"),
        "favoriteGames": games.get("favorites") or [],
        "wishlist": games.get("wishlist") or [],
        "widgets": widgets,
        "customization": _clean_customization(u.get("customization")) or _default_customization(),
        "profileComplete": bool(u.get("profileComplete")),
        "createdAt": u.get("createdAt"),
    }


_SESSION_TTL_MS = 30 * 24 * 60 * 60 * 1000
_SESSIONS_LOCK = threading.Lock()
_SESSIONS = {}  # sha256(token) -> {"user_id": str, "expires": ms}
_SESSIONS_LOADED = False


def _sessions_path():
    return DATA_DIR / "sessions.json"


def _token_key(token: str) -> str:
    return hashlib.sha256(str(token or "").encode("utf-8")).hexdigest()


def _load_sessions():
    global _SESSIONS_LOADED
    if _SESSIONS_LOADED:
        return
    with _SESSIONS_LOCK:
        if _SESSIONS_LOADED:
            return
        sessions = {}
        try:
            p = _sessions_path()
            if p.exists():
                raw = json.loads(p.read_text(encoding="utf-8"))
                stamp = now_ms()
                if isinstance(raw, dict):
                    for key, value in raw.items():
                        if not isinstance(value, dict):
                            continue
                        uid = str(value.get("user_id") or "")
                        expires = as_int(value.get("expires"))
                        if uid and expires > stamp:
                            sessions[key] = {"user_id": uid, "expires": expires}
        except Exception:
            sessions = {}
        _SESSIONS.clear()
        _SESSIONS.update(sessions)
        _SESSIONS_LOADED = True


def _save_sessions_locked():
    try:
        DATA_DIR.mkdir(exist_ok=True)
        tmp = _sessions_path().with_suffix(".tmp")
        tmp.write_text(json.dumps(_SESSIONS, ensure_ascii=False, indent=2), encoding="utf-8")
        tmp.replace(_sessions_path())
    except Exception:
        pass


def _active_mashup_list_ids():
    """ID списков, которые реально существуют в общем состоянии MashApp.

    В tierlists.json остаются записи удалённых списков, поэтому для показа
    профиля сверяемся с актуальным состоянием. None = фильтровать нечем.
    """
    try:
        with STATE_LOCK:
            state = _read_state()
        data = _section_data(state.get("mashup"))
        if not isinstance(data, dict) or not isinstance(data.get("lists"), list):
            return None
        return {str(l.get("id")) for l in data["lists"] if isinstance(l, dict) and l.get("id")}
    except Exception:
        return None


def _load_tierlists():
    global _TIERLISTS_LOADED, _TIERLISTS
    if _TIERLISTS_LOADED:
        return
    with TIERLISTS_LOCK:
        if _TIERLISTS_LOADED:
            return
        try:
            p = TIERLISTS_FILE
            if p.exists():
                raw = json.loads(p.read_text(encoding="utf-8"))
                if isinstance(raw, dict):
                    _TIERLISTS.clear()
                    _TIERLISTS.update(raw)
        except Exception:
            _TIERLISTS = {}
        _TIERLISTS_LOADED = True


def _save_tierlists_locked():
    try:
        DATA_DIR.mkdir(exist_ok=True)
        tmp = TIERLISTS_FILE.with_suffix(".tmp")
        tmp.write_text(json.dumps(_TIERLISTS, ensure_ascii=False, indent=2), encoding="utf-8")
        tmp.replace(TIERLISTS_FILE)
    except Exception:
        pass


def _auth_token(headers) -> str:
    for part in (headers.get("Cookie", "") or "").split(";"):
        part = part.strip()
        if part.startswith("mashup_auth="):
            return part.split("=", 1)[1]
    return ""


def _make_session(user_id: str) -> str:
    token = secrets.token_urlsafe(32)
    key = _token_key(token)
    _load_sessions()
    with _SESSIONS_LOCK:
        stamp = now_ms()
        _SESSIONS[key] = {"user_id": user_id, "expires": stamp + _SESSION_TTL_MS}
        for old_key in [k for k, v in _SESSIONS.items() if as_int(v.get("expires")) <= stamp]:
            _SESSIONS.pop(old_key, None)
        _save_sessions_locked()
    return token


def _drop_session(token: str):
    if not token:
        return
    _load_sessions()
    with _SESSIONS_LOCK:
        if _SESSIONS.pop(_token_key(token), None) is not None:
            _save_sessions_locked()


def _session_user(headers):
    token = _auth_token(headers)
    if not token:
        return None
    _load_sessions()
    key = _token_key(token)
    with _SESSIONS_LOCK:
        entry = _SESSIONS.get(key)
        if not entry:
            return None
        if as_int(entry.get("expires")) <= now_ms():
            _SESSIONS.pop(key, None)
            _save_sessions_locked()
            return None
        uid = str(entry.get("user_id") or "")
    if not uid:
        return None
    for u in _read_users():
        if u.get("user_id") == uid:
            return u
    _drop_session(token)
    return None


def _find_user_by_login(login: str):
    nl = _norm_login(login)
    for u in _read_users():
        if u.get("login") == nl:
            return u
    return None


def _friend_list(value) -> list:
    if not isinstance(value, list):
        return []
    out = []
    for item in value:
        login = _norm_login(item)
        if login and login not in out:
            out.append(login)
    return sorted(out)


def _friends_payload(u) -> dict:
    with USERS_LOCK:
        users = _read_users()
    by_login = {_norm_login(x.get("login")): x for x in users}
    presence = {_norm_login(p.get("login")): p for p in _presence_snapshot()}
    order = {"online": 0, "inactive": 1, "offline": 2}

    def entry(login):
        row = by_login.get(login)
        if not row:
            return None
        live = presence.get(login) or {}
        return {
            "login": login,
            "displayName": row.get("displayName") or login,
            "avatar": row.get("avatar") or "",
            "status": live.get("status") or "offline",
            "page": live.get("page") or "",
        }

    friends = [x for x in (entry(l) for l in _friend_list(u.get("friends"))) if x]
    friends.sort(key=lambda x: (order.get(x["status"], 3), str(x["displayName"]).casefold()))
    incoming = [x for x in (entry(l) for l in _friend_list(u.get("friendIn"))) if x]
    outgoing = [x for x in (entry(l) for l in _friend_list(u.get("friendOut"))) if x]
    return {"ok": True, "friends": friends, "incoming": incoming, "outgoing": outgoing}


def _handle_friend_action(handler, action: str):
    u = _session_user(handler.headers)
    if not u:
        return 401, {"ok": False, "error": "Не авторизован"}
    data = _read_json_body(handler)
    target_login = _norm_login(data.get("login"))
    my_login = _norm_login(u.get("login"))
    if not target_login or target_login == my_login:
        return 400, {"ok": False, "error": "Укажи логин другого пользователя"}
    with USERS_LOCK:
        users = _read_users()
        mine = next((x for x in users if x.get("user_id") == u.get("user_id")), None)
        target = next((x for x in users if _norm_login(x.get("login")) == target_login), None)
        if not mine or not target:
            return 404, {"ok": False, "error": "Пользователь не найден"}
        mf = set(_friend_list(mine.get("friends")))
        mi = set(_friend_list(mine.get("friendIn")))
        mo = set(_friend_list(mine.get("friendOut")))
        tf = set(_friend_list(target.get("friends")))
        ti = set(_friend_list(target.get("friendIn")))
        to = set(_friend_list(target.get("friendOut")))
        if action == "request":
            if target_login in mf:
                return 409, {"ok": False, "error": "Уже в друзьях"}
            if target_login in mi:
                mf.add(target_login)
                tf.add(my_login)
                mi.discard(target_login)
                to.discard(my_login)
            elif target_login in mo:
                return 200, {"ok": True, "already": True}
            else:
                mo.add(target_login)
                ti.add(my_login)
        elif action == "accept":
            if target_login not in mi:
                return 400, {"ok": False, "error": "Нет заявки"}
            mf.add(target_login)
            tf.add(my_login)
            mi.discard(target_login)
            to.discard(my_login)
        elif action == "decline":
            mi.discard(target_login)
            to.discard(my_login)
        elif action == "cancel":
            mo.discard(target_login)
            ti.discard(my_login)
        elif action == "remove":
            mf.discard(target_login)
            tf.discard(my_login)
        else:
            return 400, {"ok": False, "error": "Неизвестное действие"}
        mine["friends"] = sorted(mf)
        mine["friendIn"] = sorted(mi)
        mine["friendOut"] = sorted(mo)
        target["friends"] = sorted(tf)
        target["friendIn"] = sorted(ti)
        target["friendOut"] = sorted(to)
        _write_users(users)
    return 200, {"ok": True}


_PRESENCE_LOCK = threading.Lock()
_PRESENCE = {}  # user_id -> {"login","displayName","avatar","page","at","lastActive"}
_PRESENCE_TTL_MS = 120 * 1000
_PRESENCE_INACTIVE_MS = 10 * 60 * 1000
_PRESENCE_OFFLINE_MS = 30 * 60 * 1000


def _presence_touch(user, page: str = "", idle_ms: int = 0) -> None:
    if not isinstance(user, dict) or not user.get("user_id"):
        return
    uid = str(user.get("user_id"))
    page = str(page or "")[:120]
    stamp = now_ms()
    idle = max(0, as_int(idle_ms))
    with _PRESENCE_LOCK:
        prev = _PRESENCE.get(uid) or {}
        prev_last = as_int(prev.get("lastActive") or 0)
        # Несколько вкладок одного пользователя: активность общая.
        # Берём самую свежую активность, а страницу — у активной вкладки.
        last_active = max(prev_last, stamp - idle)
        if stamp - last_active > _PRESENCE_OFFLINE_MS:
            _PRESENCE.pop(uid, None)
            return
        if idle <= 90 * 1000 and page:
            prev_page = page
        else:
            prev_page = prev.get("page") or page
        _PRESENCE[uid] = {
            "userId": uid,
            "login": user.get("login") or "",
            "displayName": user.get("displayName") or user.get("login") or "",
            "avatar": user.get("avatar") or "",
            "page": prev_page,
            "at": stamp,
            "lastActive": last_active,
        }


def _presence_remove(user_id) -> None:
    uid = str(user_id or "")
    if not uid:
        return
    with _PRESENCE_LOCK:
        _PRESENCE.pop(uid, None)


def _presence_snapshot() -> list:
    stamp = now_ms()
    rows = []
    with _PRESENCE_LOCK:
        for uid in list(_PRESENCE):
            entry = _PRESENCE[uid]
            idle = stamp - as_int(entry.get("lastActive") or entry.get("at"))
            if stamp - as_int(entry.get("at")) > _PRESENCE_TTL_MS or idle > _PRESENCE_OFFLINE_MS:
                _PRESENCE.pop(uid, None)
                continue
            entry["status"] = "inactive" if idle > _PRESENCE_INACTIVE_MS else "online"
            entry["idleMs"] = idle
            rows.append({k: entry.get(k) for k in ("userId", "login", "displayName", "avatar", "page", "status", "idleMs")})
    rows.sort(key=lambda v: (v.get("status") != "online", v.get("login") or ""))
    return rows


def _read_json_body(handler) -> dict:
    try:
        n = int(handler.headers.get("Content-Length", "0") or 0)
    except Exception:
        n = 0
    try:
        raw = handler.rfile.read(n) if n > 0 else b""
    except Exception:
        raw = b""
    try:
        data = json.loads((raw or b"").decode("utf-8") or "{}")
    except Exception:
        return {}
    return data if isinstance(data, dict) else {}


_PROFILE_FIELDS = ("displayName", "avatar", "banner", "bannerPos", "bannerZoom", "bannerColor", "preferredColor", "bio", "status", "nameStyle", "badge", "achievements", "achievementProgress", "tierLists")


def _apply_profile(u: dict, data: dict) -> dict:
    for key in _PROFILE_FIELDS:
        if key not in data:
            continue
        if key in ("bannerColor", "preferredColor"):
            u[key] = _clean_color(data.get(key), u.get(key) or "#e11d48")
        elif key == "bannerPos":
            raw = str(data.get(key) or "").strip()
            m = re.fullmatch(r"(\d{1,3}(?:\.\d+)?)% (\d{1,3}(?:\.\d+)?)%", raw)
            if m and 0 <= float(m.group(1)) <= 100 and 0 <= float(m.group(2)) <= 100:
                u[key] = raw
            else:
                u[key] = "50% 50%"
        elif key == "bannerZoom":
            try:
                zoom = float(data.get(key))
            except (TypeError, ValueError):
                zoom = 1.0
            u[key] = round(max(1.0, min(3.0, zoom)), 3)
        elif key == "nameStyle":
            v = str(data.get(key) or "default")
            u[key] = v if v in _ALLOWED_NAME_STYLES else "default"
        elif key == "achievements":
            u[key] = _as_str_list(data.get(key))
        elif key == "achievementProgress":
            u[key] = _as_dict(data.get(key))
        else:
            u[key] = str(data.get(key) or "")[:2000]
    if "customization" in data:
        cleaned = _clean_customization(data.get("customization"))
        if cleaned is not None:
            u["customization"] = cleaned
    if "widgets" in data:
        cleaned = _clean_widgets(data.get("widgets"))
        if cleaned is not None:
            merged = _widgets_for_user(u)
            raw = data.get("widgets") if isinstance(data.get("widgets"), dict) else {}
            for cat in WIDGET_CATEGORIES:
                if isinstance(raw.get(cat), dict):
                    merged[cat] = cleaned[cat]
            u["widgets"] = merged
    elif any(key in data for key in ("favoriteGame", "favoriteGames", "wishlist")):
        widgets = _widgets_for_user(u)
        if "favoriteGame" in data:
            widgets["games"]["favorite"] = _clean_media_item(data.get("favoriteGame"), "games")
        if "favoriteGames" in data:
            widgets["games"]["favorites"] = _clean_media_list(data.get("favoriteGames"), "games", 20)
        if "wishlist" in data:
            widgets["games"]["wishlist"] = _clean_media_list(data.get("wishlist"), "games", 100)
        u["widgets"] = widgets
    widgets = _widgets_for_user(u)
    games = widgets.get("games") or {}
    u["favoriteGame"] = games.get("favorite")
    u["favoriteGames"] = games.get("favorites") or []
    u["wishlist"] = games.get("wishlist") or []
    return u


ADMIN_ROLES = ("Участник", "Администратор", "Главный Администратор")


def _handle_admin_users(handler):
    u = _session_user(handler.headers)
    if not u:
        return 401, {"ok": False, "error": "Нужно войти в аккаунт MashApp"}
    if not _is_admin(u):
        return 403, {"ok": False, "error": "Недостаточно прав"}
    with USERS_LOCK:
        users = _read_users()
    items = [
        {
            "login": x.get("login"),
            "displayName": x.get("displayName") or x.get("login"),
            "avatar": x.get("avatar") or "",
            "role": str(x.get("role") or "Участник"),
            "isAdmin": _is_admin(x),
            "participatedYear2026": bool(x.get("participatedYear2026")),
            "createdAt": x.get("createdAt") or 0,
        }
        for x in users
    ]
    items.sort(key=lambda i: (not i["isAdmin"], str(i["displayName"]).casefold()))
    return 200, {"ok": True, "users": items, "roles": list(ADMIN_ROLES)}


def _handle_admin_role(handler):
    u = _session_user(handler.headers)
    if not u:
        return 401, {"ok": False, "error": "Нужно войти в аккаунт MashApp"}
    if not _is_admin(u):
        return 403, {"ok": False, "error": "Недостаточно прав"}
    data = _read_json_body(handler)
    login = _norm_login(data.get("login"))
    role = str(data.get("role") or "").strip()
    if role not in ADMIN_ROLES:
        return 400, {"ok": False, "error": "Неизвестная роль"}
    my_login = _norm_login(u.get("login"))
    if not login:
        return 400, {"ok": False, "error": "Не указан пользователь"}
    if login == my_login:
        return 400, {"ok": False, "error": "Нельзя менять свою роль"}
    is_chief = str(u.get("role") or "").strip().lower() == "главный администратор"
    with USERS_LOCK:
        users = _read_users()
        target = next((x for x in users if _norm_login(x.get("login")) == login), None)
        if not target:
            return 404, {"ok": False, "error": "Пользователь не найден"}
        target_is_chief = str(target.get("role") or "").strip().lower() == "главный администратор"
        if not is_chief and (role == "Главный Администратор" or target_is_chief):
            return 403, {"ok": False, "error": "Только главный администратор может менять эту роль"}
        target["role"] = role
        target["isAdmin"] = role in ("Администратор", "Главный Администратор")
        _write_users(users)
    return 200, {
        "ok": True,
        "login": login,
        "role": role,
        "isAdmin": role in ("Администратор", "Главный Администратор"),
    }


def _handle_auth(handler, path: str, method: str):
    """Returns (status, payload, cookie_or_none) or None when path is not auth."""
    if path == "/api/auth/register" and method == "POST":
        data = _read_json_body(handler)
        login = _norm_login(data.get("login"))
        password = str(data.get("password") or "")
        password2 = str(data.get("password2") or data.get("confirmPassword") or "")
        if not re.fullmatch(r"[a-z0-9_.-]{3,32}", login):
            return 400, {"ok": False, "error": "Логин: 3–32 символа (a-z, 0-9, _, ., -)"}, None
        if len(password) < 6:
            return 400, {"ok": False, "error": "Пароль минимум 6 символов"}, None
        if password2 and password != password2:
            return 400, {"ok": False, "error": "Пароли не совпадают"}, None
        color = _clean_color(data.get("preferredColor") or data.get("color"), "")
        if not color:
            return 400, {"ok": False, "error": "Выберите цвет"}, None
        with USERS_LOCK:
            if _find_user_by_login(login):
                return 409, {"ok": False, "error": "Логин уже занят"}, None
            salt = secrets.token_hex(16)
            user = {
                "user_id": uuid.uuid4().hex,
                "login": login,
                "salt": salt,
                "password_hash": _hash_password(password, salt),
                "displayName": str(data.get("displayName") or login)[:80],
                "avatar": "",
                "banner": "",
                "bannerColor": color,
                "preferredColor": color,
                "bio": "",
                "status": "",
                "nameStyle": "default",
                "badge": "",
                "achievements": [],
                "achievementProgress": {},
                "role": "Участник",
                "tierLists": 0,
                "wheelSpins": 0,
                "participatedYear2026": False,
                "favoriteGame": None,
                "favoriteGames": [],
                "wishlist": [],
                "friends": [],
                "friendIn": [],
                "friendOut": [],
                "widgets": _default_widgets(),
                "customization": _default_customization(),
                "profileComplete": False,
                "createdAt": now_ms(),
            }
            users = _read_users()
            users.append(user)
            _write_users(users)
        token = _make_session(user["user_id"])
        return 200, {"ok": True, "user": _public_user(user)}, token

    if path == "/api/auth/login" and method == "POST":
        data = _read_json_body(handler)
        login = _norm_login(data.get("login"))
        password = str(data.get("password") or "")
        u = _find_user_by_login(login)
        if not u or u.get("password_hash") != _hash_password(password, u.get("salt", "")):
            return 401, {"ok": False, "error": "Неверный логин или пароль"}, None
        token = _make_session(u["user_id"])
        return 200, {"ok": True, "user": _public_user(u)}, token

    if path == "/api/auth/password" and method == "POST":
        u = _session_user(handler.headers)
        if not u:
            return 401, {"ok": False, "error": "Не авторизован"}, None
        data = _read_json_body(handler)
        current = str(data.get("currentPassword") or "")
        new_password = str(data.get("newPassword") or "")
        if u.get("password_hash") != _hash_password(current, u.get("salt", "")):
            return 400, {"ok": False, "error": "Неверный текущий пароль"}, None
        if len(new_password) < 6:
            return 400, {"ok": False, "error": "Новый пароль минимум 6 символов"}, None
        with USERS_LOCK:
            users = _read_users()
            for i, cur in enumerate(users):
                if cur.get("user_id") == u.get("user_id"):
                    salt = secrets.token_hex(16)
                    cur["salt"] = salt
                    cur["password_hash"] = _hash_password(new_password, salt)
                    users[i] = cur
                    _write_users(users)
                    return 200, {"ok": True}, None
        return 404, {"ok": False, "error": "Пользователь не найден"}, None

    if path == "/api/auth/logout" and method == "POST":
        _u = _session_user(handler.headers)
        if _u:
            _presence_remove(_u.get("user_id"))
        _drop_session(_auth_token(handler.headers))
        return 200, {"ok": True}, ""

    if path == "/api/auth/me" and method == "GET":
        _grant_itogoved26()
        u = _session_user(handler.headers)
        if not u:
            return 200, {"ok": True, "authenticated": False, "user": None}, None
        return 200, {"ok": True, "authenticated": True, "user": _public_user(u)}, None

    if path == "/api/presence":
        u = _session_user(handler.headers)
        if method == "POST":
            data = _read_json_body(handler)
            if data.get("leave"):
                if u:
                    _presence_remove(u.get("user_id"))
            else:
                _presence_touch(u, str(data.get("page") or ""), data.get("idleMs") or 0)
        return 200, {"ok": True, "users": _presence_snapshot(), "self": (u.get("login") if u else "")}, None

    if path == "/api/auth/profile" and method in ("PATCH", "POST"):
        u = _session_user(handler.headers)
        if not u:
            return 401, {"ok": False, "error": "Не авторизован"}, None
        data = _read_json_body(handler)
        target = u
        wanted = _norm_login(data.get("targetLogin"))
        if wanted and wanted != _norm_login(u.get("login")):
            if not _is_chief_admin(u):
                return 403, {"ok": False, "error": "Редактировать чужой профиль может только главный администратор"}, None
            target = _find_user_by_login(wanted)
            if not target:
                return 404, {"ok": False, "error": "Пользователь не найден"}, None
        with USERS_LOCK:
            users = _read_users()
            for i, cur in enumerate(users):
                if cur.get("user_id") == target.get("user_id"):
                    cur = _apply_profile(cur, data)
                    cur["profileComplete"] = True
                    users[i] = cur
                    _write_users(users)
                    return 200, {"ok": True, "user": _public_user(cur)}, None
        return 404, {"ok": False, "error": "Пользователь не найден"}, None

    return None


ITOGI_2026_EVENT_DATE = "2026-12-19"
ITOGI_2026_DEADLINE_ISO = "2026-12-19T16:00:00+03:00"
ITOGI_2026_VOTE_DEADLINE_ISO = "2026-12-19T23:59:59+03:00"
ITOGI_2026_ACHIEVEMENT_ID = "year-26"
ITOGI_2026_ACHIEVEMENT_DATE_ISO = "2026-12-20T00:00:00+03:00"

# Живой показ 2026: одна номинация за раз для всех участников.
ITOGI_SHOW_INTRO_MS = 9000
ITOGI_SHOW_TRANSITION_MS = 1800
ITOGI_SHOW_NEXT_MS = 1600

# Голосование 2026: главы и номинации.
# ВАЖНО: «Артист года» — última Nominación — для интриги.
# Структура 2026 повторяет 2025: игры, музыка. Остальные capítulos перенесены или урезаны.
ITOGI_2026_CHAPTERS = [
    {
        "id": "music",
        "icon": "🎵",
        "title": "Глава 1 — Музыка",
        "subtitle": "Треки, артисты и альбомы года",
        "nominations": [
            {
                "id": "music-trek-god",
                "title": "Трек = год",
                "desc": "Песня, которая у вас ассоциируется с этим годом больше всего",
                "search": "music",
            },
            {
                "id": "music-otkrytie-goda",
                "title": "Открытие года",
                "desc": "Амбициозный новичок в индустрии или же популярный исполнитель, которого вы открыли только сейчас",
                "search": "music",
            },
            {
                "id": "music-klip-goda",
                "title": "Клип года",
                "desc": "Лучший визуальный ряд, хороший продакшн или же просто вайбовая атмосфера! Неважно по каким причинам, но ваш номер один в клипах.",
                "search": "music",
            },
            {
                "id": "music-mem-trekgoda",
                "title": "Мем-трекГода",
                "desc": "Что то вечно, а что то меметично. Какой же трек Вам запал в мемах?",
                "search": "music",
            },
            {
                "id": "music-novogodniy-vayb",
                "title": "Новогодний вайб",
                "desc": "Тот самый трек, который хочется включить в новогодние вечера и ощущать то самое чувство детской радости от простых мелочей или же меланхолично прикуривать сигаретку на балконе смотря на окна соседей, увешанных гирляндами с исходящим из соседней комнаты запахом ёлки.",
                "search": "music",
            },
            {
                "id": "music-ayaya-goda",
                "title": "AYAYA года",
                "desc": "Самое анимешное аниме проявление в формате mp3",
                "search": "music",
            },
            {
                "id": "music-fonk-goda",
                "title": "Фонк года",
                "desc": "Готовьтесь, ведь эдиты сами себя не склипают. Лучший фонк трек этого года — это...",
                "search": "music",
            },
            {
                "id": "music-ost-goda",
                "title": "OST Года",
                "desc": "Лучшая песняя прозвучавшая в играх, аниме, сериалах, фильмах и.т.д. Только лучшие из лучших!",
                "search": "music",
            },
            {
                "id": "music-bassuha-goda",
                "title": "Бассуха Года",
                "desc": "Ваш сабвуфер Вам спасибо не скажет, но DOLBIT NORMALNO.",
                "search": "music",
            },
            {
                "id": "music-ne-zashkvar-goda",
                "title": "(НЕ)Зашквар года",
                "desc": "Всеми непонятый гений или же просто для многих плохая композиция для Вас открылась с другой стороны и вы увидели в ней нечто прекрасное, что непостижимо увидеть другим.",
                "search": "music",
            },
            {
                "id": "music-razocharovanie-goda",
                "title": "Разочарование года",
                "desc": "Столько надежд, столько возможностей и всё мимо. Лучше бы это и вовсе не выходило.",
                "search": "music",
            },
            {
                "id": "music-artist-goda",
                "title": "Артист года",
                "desc": "Если бы этот исполнитель попался вам в 2007 году его постеры явно были бы наклеены по всей комнате, но сейчас уже другое время и уделить ему почесть можно выбрав его лучшим в 2026 году.",
                "search": "music",
            },
            {
                "id": "music-albom-goda",
                "title": "Альбом Года",
                "desc": "Может, это нашумевший хайп, который вам приглянулся или же что то менее популярное, но запавшее в самое нутро и неважно что это — важно то, как вы это цените!",
                "search": "music",
            },
            {
                "id": "music-trek-goda",
                "title": "Трек Года",
                "desc": "Песня, которая играла у вас весь этот год. Песня, которая залипла в Вашей голове надолго. Песня, которую вы хотите слышать в любой ситуации. В общем, главная среди главных в этом году.",
                "search": "music",
            },
        ],
    },
    {
        "id": "games",
        "icon": "🎮",
        "title": "Глава 2 — Игры",
        "subtitle": "Во что играли в 2025-м",
        "nominations": [
            {
                "id": "games-igra-goda",
                "title": "Игра года",
                "desc": "Главная игра года: во что вы залипали больше всего и к чему возвращались снова и снова.",
                "search": "games",
            },
            {
                "id": "games-zashkvar-goda",
                "title": "Зашквар года",
                "desc": "За что было стыдно, но вы всё равно это смотрели или играли.",
                "search": "games",
            },
            {
                "id": "games-luchshaya-adaptatsiya",
                "title": "Лучшая адаптация",
                "desc": "Лучший перенос любимой вселенной на другой экран.",
                "search": "games",
            },
            {
                "id": "games-samaya-ozhidaemaya-igra",
                "title": "Самая ожидаемая игра",
                "desc": "Игра, которую ждали больше всего.",
                "search": "games",
            },
            {
                "id": "games-mem-goda",
                "title": "Мем года",
                "desc": "Шутка, которая повторялась весь год.",
                "search": "games",
            },
            {
                "id": "games-lyubimoe-ditya",
                "title": "Любимое дитя",
                "desc": "Игра, в которой вы провели больше всего времени.",
                "search": "games",
            },
            {
                "id": "games-tupeyshiee-synische-shlyuhi",
                "title": "Тупейшиее сынище шлюхи?",
                "desc": "Самая спорная игра года.",
                "search": "games",
            },
            {
                "id": "games-vtoraya-zhizn",
                "title": "Вторая жизнь",
                "desc": "Старая игра, в которую снова вернулись.",
                "search": "games",
            },
            {
                "id": "games-otkrytie-goda",
                "title": "Открытие года",
                "desc": "Амбициозный новичок в индустрии игр или проект, который вы открыли только сейчас.",
                "search": "games",
            },
            {
                "id": "games-treyler-goda",
                "title": "Трейлер года",
                "desc": "Самый красивый или интригующий трейлер года.",
                "search": "games",
            },
        ],
    },
    {
        "id": "media",
        "icon": "🎬",
        "title": "Глава 3 — Медиа",
        "subtitle": "Кино, сериалы, аниме и интернет",
        "nominations": [
            {
                "id": "media-serial-goda",
                "title": "Сериал года",
                "desc": "Сериал, ради которого откладывались дела.",
                "search": "series",
            },
            {
                "id": "media-anime-goda",
                "title": "Аниме года",
                "desc": "Аниме, которое смотрели все.",
                "search": "anime",
            },
            {
                "id": "media-rofl-goda",
                "title": "Рофл года",
                "desc": "Самый смешной момент года.",
                "search": "none",
            },
            {
                "id": "media-zashkvar-goda",
                "title": "Зашквар года",
                "desc": "За что было стыдно, но вы всё равно это смотрели.",
                "search": "none",
            },
            {
                "id": "media-mem-goda",
                "title": "Мем года",
                "desc": "Шутка, которая повторялась весь год.",
                "search": "none",
            },
            {
                "id": "media-shou-goda",
                "title": "Шоу года",
                "desc": "Лучшее шоу года.",
                "search": "none",
            },
            {
                "id": "media-strimer-goda",
                "title": "Стример Года",
                "desc": "Стример, который зажигал в эфирах.",
                "search": "none",
            },
            {
                "id": "media-neozhidannoe-otkrytie",
                "title": "Неожиданное открытие",
                "desc": "То, что открылось совершенно неожиданно.",
                "search": "none",
            },
        ],
    },
    {
        "id": "local",
        "icon": "🔥",
        "title": "Глава 4 — Локальное",
        "subtitle": "Мемы и истории нашего круга",
        "nominations": [
            {
                "id": "local-mem-goda",
                "title": "Мем года",
                "desc": "Шутка, которая повторялась весь год.",
                "search": "none",
            },
            {
                "id": "local-razocharovanie-goda",
                "title": "Разочарование года",
                "desc": "Столько надежд, столько возможностей и всё мимо. Лучше бы это и вовсе не выходило.",
                "search": "none",
            },
            {
                "id": "local-klip-goda",
                "title": "Клип года",
                "desc": "Лучший клип нашего круга: самый смешной, красивый или безумный.",
                "search": "none",
            },
            {
                "id": "local-tsitata-goda",
                "title": "Цитата года",
                "desc": "Фраза, которая разошлась по чатам и до сих пор звучит в голове.",
                "search": "none",
            },
            {
                "id": "local-chelovek-mem",
                "title": "Человек-мем",
                "desc": "Тот, кто сам стал мемом: его шутки, реакции и вайб года.",
                "search": "none",
            },
        ],
    },
]


def _itogi_2026_nominations():
    for chapter in ITOGI_2026_CHAPTERS:
        for nom in chapter.get("nominations") or []:
            yield chapter, nom


def _nominee_entry(value) -> dict:
    """Приводит сохранённый голос к объекту: старый формат — просто строка."""
    if isinstance(value, dict):
        title = " ".join(str(value.get("title") or "").split())
        return {
            "title": title,
            "source": str(value.get("source") or "manual"),
            "sourceId": str(value.get("sourceId") or ""),
        }
    if isinstance(value, str):
        return {"title": " ".join(value.split()), "source": "manual", "sourceId": ""}
    return {"title": "", "source": "manual", "sourceId": ""}


def _nominee_key(title: str) -> str:
    return " ".join(str(title or "").casefold().split())


def _search_kind_for(chapter, nom) -> str:
    kind = str(nom.get("search") or "").strip().lower()
    title = str(nom.get("title") or "").strip().lower()
    cid = str(chapter.get("id") or "")
    if not kind:
        if cid == "music":
            kind = "music"
        elif cid == "games":
            kind = "games"
        elif "аниме" in title:
            kind = "anime"
        elif "сериал" in title:
            kind = "series"
        elif "фильм" in title:
            kind = "movie"
        else:
            kind = "none"
    if kind == "music" and cid == "music" and title in ("артист года", "открытие года"):
        return "artist"
    return kind


def _api_keys() -> dict:
    keys = {}
    try:
        path = DATA_DIR / "api_keys.json"
        if path.exists():
            raw = json.loads(path.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                keys.update({str(k): str(v) for k, v in raw.items() if v})
    except Exception:
        pass
    for env, key in (
        ("IGDB_CLIENT_ID", "igdb_client_id"),
        ("IGDB_CLIENT_SECRET", "igdb_client_secret"),
        ("TMDB_API_KEY", "tmdb_api_key"),
        ("SPOTIFY_CLIENT_ID", "spotify_client_id"),
        ("SPOTIFY_CLIENT_SECRET", "spotify_client_secret"),
    ):
        if os.environ.get(env):
            keys[key] = os.environ[env]
    return keys


def _http_json(url, data=None, headers=None, timeout=7):
    hdrs = dict(headers or {})
    hdrs.setdefault("User-Agent", "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Safari/537.36")
    req = urllib.request.Request(url, data=data, headers=hdrs)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8", "replace"))


_IGDB_TOKEN = {"token": "", "expires": 0.0}


def _igdb_auth(keys):
    now = time.time()
    if _IGDB_TOKEN["token"] and _IGDB_TOKEN["expires"] > now + 30:
        return _IGDB_TOKEN["token"]
    cid = keys.get("igdb_client_id")
    secret = keys.get("igdb_client_secret")
    if not cid or not secret:
        return ""
    body = urlencode({"client_id": cid, "client_secret": secret, "grant_type": "client_credentials"}).encode()
    data = _http_json("https://id.twitch.tv/oauth2/token", data=body)
    token = str(data.get("access_token") or "")
    _IGDB_TOKEN["token"] = token
    _IGDB_TOKEN["expires"] = now + int(data.get("expires_in") or 0)
    return token


def _search_deezer(query, artist=False):
    if artist:
        data = _http_json("https://api.deezer.com/search/artist?limit=8&q=" + quote(query))
        items = []
        for row in (data.get("data") or [])[:8]:
            name = str(row.get("name") or "").strip()
            if not name:
                continue
            items.append({"title": name, "meta": "Deezer · исполнитель", "source": "deezer-artist", "sourceId": str(row.get("id") or "")})
        return items
    data = _http_json("https://api.deezer.com/search?limit=8&q=" + quote(query))
    items = []
    for row in (data.get("data") or [])[:8]:
        artist = (row.get("artist") or {}).get("name") or ""
        title = str(row.get("title") or "").strip()
        name = (artist + " — " + title).strip(" —") if artist else title
        if not name:
            continue
        items.append({"title": name, "meta": "Deezer", "source": "deezer", "sourceId": str(row.get("id") or "")})
    return items


def _search_igdb(query, keys):
    cid = keys.get("igdb_client_id")
    token = _igdb_auth(keys)
    if not cid or not token:
        return [], "IGDB не настроен: добавь ключи в data/api_keys.json"
    body = ('search "' + query.replace('"', " ") + '"; fields name, first_release_date; limit 8;').encode()
    data = _http_json("https://api.igdb.com/v4/games", data=body, headers={
        "Client-ID": cid,
        "Authorization": "Bearer " + token,
        "Content-Type": "text/plain",
    })
    items = []
    for row in (data or [])[:8]:
        name = str(row.get("name") or "").strip()
        if not name:
            continue
        year = ""
        ts = row.get("first_release_date")
        if isinstance(ts, (int, float)) and ts:
            year = time.strftime("%Y", time.gmtime(ts))
        items.append({"title": name, "meta": "IGDB" + (" · " + year if year else ""), "source": "igdb", "sourceId": str(row.get("id") or "")})
    return items, ""


def _search_anilist(query):
    payload = json.dumps({
        "query": "query($q:String){Page(perPage:8){media(search:$q,type:ANIME){id title{romaji english native}}}}",
        "variables": {"q": query},
    }).encode()
    data = _http_json("https://graphql.anilist.co", data=payload, headers={
        "Content-Type": "application/json",
        "Accept": "application/json",
    })
    items = []
    for row in (((data.get("data") or {}).get("Page") or {}).get("media") or [])[:8]:
        title = row.get("title") or {}
        name = str(title.get("english") or title.get("romaji") or title.get("native") or "").strip()
        if not name:
            continue
        items.append({"title": name, "meta": "AniList", "source": "anilist", "sourceId": str(row.get("id") or "")})
    return items


def _search_tmdb(query, kind, keys):
    key = keys.get("tmdb_api_key")
    if not key:
        return [], "TMDB не настроен: добавь ключ в data/api_keys.json"
    endpoint = "movie" if kind == "movie" else "tv"
    data = _http_json("https://api.themoviedb.org/3/search/" + endpoint +
                      "?api_key=" + quote(key) + "&language=ru-RU&query=" + quote(query))
    items = []
    for row in (data.get("results") or [])[:8]:
        name = str(row.get("title") or row.get("name") or "").strip()
        if not name:
            continue
        date = str(row.get("release_date") or row.get("first_air_date") or "")[:4]
        items.append({"title": name, "meta": "TMDB" + (" · " + date if date else ""), "source": "tmdb", "sourceId": str(row.get("id") or "")})
    return items, ""


# --- Spotify / Яндекс.Музыка: ссылка превращается в карточку номинанта ---

_SPOTIFY_LINK_RE = re.compile(
    r"open\.spotify\.com/(?:intl-[a-z\-]+/)?(?P<kind>track|album|artist|playlist)/(?P<id>[A-Za-z0-9]+)"
    r"|spotify:(?P<kind2>track|album|artist|playlist):(?P<id2>[A-Za-z0-9]+)",
    re.I,
)
_YANDEX_LINK_RE = re.compile(
    r"music\.yandex\.[a-z]+/(?:[a-z]{2}/)?(?P<path>album/\d+(?:/track/\d+)?|track/\d+|artist/\d+)",
    re.I,
)
_SPOTIFY_TOKEN = {"token": "", "expires": 0.0}


def _looks_like_url(value: str) -> bool:
    return bool(re.match(r"^https?://", str(value or "").strip(), re.I))


def _http_text(url, timeout=9):
    req = urllib.request.Request(url, headers={
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Safari/537.36",
        "Accept-Language": "ru-RU,ru;q=0.9,en;q=0.8",
    })
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8", "replace")


def _meta_content(text: str, prop: str) -> str:
    if not text:
        return ""
    patterns = [
        r'<meta[^>]+(?:property|name)=["\']' + re.escape(prop) + r'["\'][^>]*content=["\'](.*?)["\']',
        r'<meta[^>]+content=["\'](.*?)["\'][^>]+(?:property|name)=["\']' + re.escape(prop) + r'["\']',
    ]
    for pat in patterns:
        m = re.search(pat, text, re.I | re.S)
        if m:
            return htmllib.unescape(m.group(1)).strip()
    return ""


def _cover_url(uri: str) -> str:
    uri = str(uri or "").strip()
    if not uri:
        return ""
    if uri.startswith("http://") or uri.startswith("https://"):
        return uri
    return "https://" + uri.replace("%%", "400x400")


def _spotify_token(keys):
    now = time.time()
    if _SPOTIFY_TOKEN["token"] and _SPOTIFY_TOKEN["expires"] > now + 30:
        return _SPOTIFY_TOKEN["token"]
    cid = keys.get("spotify_client_id") or ""
    secret = keys.get("spotify_client_secret") or ""
    if not cid or not secret:
        return ""
    auth = base64.b64encode((cid + ":" + secret).encode()).decode()
    body = urlencode({"grant_type": "client_credentials"}).encode()
    data = _http_json("https://accounts.spotify.com/api/token", data=body, headers={
        "Authorization": "Basic " + auth,
        "Content-Type": "application/x-www-form-urlencoded",
    })
    token = str(data.get("access_token") or "")
    _SPOTIFY_TOKEN["token"] = token
    _SPOTIFY_TOKEN["expires"] = now + int(data.get("expires_in") or 0)
    return token


def _spotify_meta(kind: str, sid: str, keys):
    """Возвращает {title, artist, preview, cover, is_artist} или None."""
    kind = str(kind or "").lower()
    token = _spotify_token(keys) if keys else ""
    if token:
        endpoint = {"track": "tracks", "album": "albums", "artist": "artists"}.get(kind)
        if endpoint:
            try:
                data = _http_json("https://api.spotify.com/v1/" + endpoint + "/" + sid,
                                  headers={"Authorization": "Bearer " + token})
                if kind == "track":
                    artists = [a.get("name") for a in data.get("artists") or [] if a.get("name")]
                    images = ((data.get("album") or {}).get("images") or [])
                    return {
                        "title": str(data.get("name") or ""),
                        "artist": ", ".join(artists),
                        "preview": str(data.get("preview_url") or ""),
                        "cover": str(images[0].get("url") or "") if images else "",
                        "is_artist": False,
                    }
                if kind == "album":
                    artists = [a.get("name") for a in data.get("artists") or [] if a.get("name")]
                    images = data.get("images") or []
                    return {
                        "title": str(data.get("name") or ""),
                        "artist": ", ".join(artists),
                        "preview": "",
                        "cover": str(images[0].get("url") or "") if images else "",
                        "is_artist": False,
                    }
                if kind == "artist":
                    images = data.get("images") or []
                    return {
                        "title": str(data.get("name") or ""),
                        "artist": "",
                        "preview": "",
                        "cover": str(images[0].get("url") or "") if images else "",
                        "is_artist": True,
                    }
            except Exception:
                pass
    try:
        canonical = "https://open.spotify.com/" + kind + "/" + sid
        data = _http_json("https://open.spotify.com/oembed?url=" + quote(canonical, safe=""))
    except Exception:
        return None
    return {
        "title": str(data.get("title") or ""),
        "artist": "",
        "preview": "",
        "cover": str(data.get("thumbnail_url") or ""),
        "is_artist": kind == "artist",
    }


def _yandex_meta(path: str):
    """path: album/123/track/456, track/456 или artist/789."""
    path = str(path or "").strip("/")
    parts = path.split("/")
    info = {"title": "", "artist": "", "cover": "", "is_artist": False}
    try:
        if len(parts) >= 4 and parts[0] == "album" and parts[2] == "track":
            data = _http_json("https://api.music.yandex.net/tracks/" + parts[3])
            rows = data.get("result") if isinstance(data.get("result"), list) else []
            row = rows[0] if rows else {}
            info["title"] = str(row.get("title") or "")
            info["artist"] = ", ".join(str(a.get("name") or "") for a in (row.get("artists") or []) if a.get("name"))
            info["cover"] = _cover_url(row.get("coverUri") or "")
        elif len(parts) >= 2 and parts[0] == "track":
            data = _http_json("https://api.music.yandex.net/tracks/" + parts[1])
            rows = data.get("result") if isinstance(data.get("result"), list) else []
            row = rows[0] if rows else {}
            info["title"] = str(row.get("title") or "")
            info["artist"] = ", ".join(str(a.get("name") or "") for a in (row.get("artists") or []) if a.get("name"))
            info["cover"] = _cover_url(row.get("coverUri") or "")
        elif len(parts) >= 2 and parts[0] == "album":
            data = _http_json("https://api.music.yandex.net/albums/" + parts[1] + "/with-tracks")
            row = data.get("result") if isinstance(data.get("result"), dict) else {}
            info["title"] = str(row.get("title") or "")
            info["artist"] = ", ".join(str(a.get("name") or "") for a in (row.get("artists") or []) if a.get("name"))
            info["cover"] = _cover_url(row.get("coverUri") or row.get("ogImage") or "")
        elif len(parts) >= 2 and parts[0] == "artist":
            data = _http_json("https://api.music.yandex.net/artists/" + parts[1])
            row = ((data.get("result") or {}).get("artist") or {}) if isinstance(data.get("result"), dict) else {}
            info["title"] = str(row.get("name") or "")
            info["artist"] = ""
            info["cover"] = _cover_url((row.get("cover") or {}).get("uri") or row.get("ogImage") or "")
            info["is_artist"] = True
    except Exception:
        pass
    if not info["title"]:
        try:
            text = _http_text("https://music.yandex.ru/" + path)
            info["title"] = _meta_content(text, "og:title")
            desc = _meta_content(text, "og:description")
            if parts and parts[0] == "artist":
                info["is_artist"] = True
            elif desc:
                first = re.split(r"\s*[•·]\s*|\s+—\s+", desc)[0].strip()
                if first:
                    info["artist"] = first
            info["cover"] = info["cover"] or _meta_content(text, "og:image")
        except Exception:
            pass
    return info if info["title"] else None


def _guess_artist(title: str) -> str:
    """Подтягивает исполнителя по названию трека, если ссылка его не отдала."""
    title = str(title or "").strip()
    if not title:
        return ""
    try:
        row = _itunes_best(title, entity="song")
        if row and row.get("artistName"):
            return str(row.get("artistName") or "").strip()
    except Exception:
        pass
    try:
        data = _http_json("https://api.music.yandex.net/search?type=all&page=0&nocorrect=false&text=" + quote(title))
        best = ((data.get("result") or {}).get("best") or {}).get("result") or {}
        names = [str(a.get("name") or "").strip() for a in (best.get("artists") or []) if a.get("name")]
        if names:
            return ", ".join(names)
    except Exception:
        pass
    try:
        data = _http_json("https://api.deezer.com/search?limit=1&q=" + quote(title))
        rows = data.get("data") or []
        if rows:
            return str((rows[0].get("artist") or {}).get("name") or "").strip()
    except Exception:
        pass
    return ""


def _resolve_music_link(url: str, artist_kind: bool = False):
    url = str(url or "").strip()
    if not _looks_like_url(url):
        return None
    sm = _SPOTIFY_LINK_RE.search(url)
    if sm:
        kind = (sm.group("kind") or sm.group("kind2") or "").lower()
        sid = sm.group("id") or sm.group("id2") or ""
        if not kind or not sid:
            return None
        canonical = "https://open.spotify.com/" + kind + "/" + sid
        meta = _spotify_meta(kind, sid, _api_keys())
        if not meta or not meta.get("title"):
            return None
        if artist_kind or meta.get("is_artist"):
            title = meta.get("artist") or meta.get("title") or ""
            artist = title
            is_artist = True
        else:
            title = meta.get("title") or ""
            artist = meta.get("artist") or ""
            if not artist and kind in ("track", "album"):
                artist = _guess_artist(title)
            is_artist = False
        if not title:
            return None
        display = (artist + " — " + title).strip(" —") if artist and not is_artist else title
        return {
            "title": display,
            "meta": "Spotify · " + ("исполнитель" if is_artist else "ссылка"),
            "source": "spotify-artist" if is_artist else "spotify",
            "sourceId": canonical,
        }
    ym = _YANDEX_LINK_RE.search(url)
    if ym:
        path = ym.group("path") or ""
        canonical = "https://music.yandex.ru/" + path
        meta = _yandex_meta(path)
        if not meta or not meta.get("title"):
            return None
        if artist_kind or meta.get("is_artist"):
            title = meta.get("artist") or meta.get("title") or ""
            artist = title
            is_artist = True
        else:
            title = meta.get("title") or ""
            artist = meta.get("artist") or ""
            is_artist = False
        if not title:
            return None
        display = (artist + " — " + title).strip(" —") if artist and not is_artist else title
        return {
            "title": display,
            "meta": "Яндекс Музыка · " + ("исполнитель" if is_artist else "ссылка"),
            "source": "yandex-artist" if is_artist else "yandex",
            "sourceId": canonical,
        }
    return None


def _itunes_rows(term: str, country: str = "US", entity: str = "song", limit: int = 8):
    query = "https://itunes.apple.com/search?term=" + quote(str(term or "")[:200]) + \
            "&entity=" + entity + "&limit=" + str(limit) + "&country=" + country
    data = _http_json(query)
    return data.get("results") or []


def _itunes_best(title: str, artist: str = "", entity: str = "song"):
    hint = artist + " " + title
    has_cjk = bool(re.search(r"[\u3040-\u30ff\u3400-\u9fff]", title or ""))
    countries = ["JP", "US"] if has_cjk else ["US", "RU"]
    best = None
    for country in countries:
        try:
            rows = _itunes_rows(hint.strip(), country=country, entity=entity)
        except Exception:
            continue
        title_key = [t for t in re.split(r"[^\w\u3040-\u30ff\u3400-\u9fff]+", (title or "").casefold()) if len(t) > 1]
        artist_key = [t for t in re.split(r"[^\w\u3040-\u30ff\u3400-\u9fff]+", (artist or "").casefold()) if len(t) > 1]
        for row in rows:
            row_title = str(row.get("trackName") or row.get("collectionName") or "")
            row_artist = str(row.get("artistName") or "")
            row_key = re.split(r"[^\w\u3040-\u30ff\u3400-\u9fff]+", (row_artist + " " + row_title).casefold())
            row_key = [t for t in row_key if t]
            score = sum(1 for t in title_key if t in row_key)
            if artist_key:
                score += sum(1 for t in artist_key if t in row_key)
            if title_key and score <= 0:
                continue
            if best is None or score > best[0]:
                best = (score, row)
        if best and best[0] > 0:
            break
    return best[1] if best and best[0] > 0 else None


def _itunes_preview(title: str, artist: str = ""):
    row = _itunes_best(title, artist=artist, entity="song")
    if row and row.get("previewUrl"):
        return {
            "preview": str(row.get("previewUrl")),
            "label": str(row.get("artistName") or artist) + " — " + str(row.get("trackName") or title),
        }
    return None


def _itunes_artist_preview(artist: str):
    try:
        rows = _itunes_rows(artist, entity="song", limit=25)
    except Exception:
        rows = []
    want = [t for t in re.split(r"[^\w\u3040-\u30ff\u3400-\u9fff]+", (artist or "").casefold()) if len(t) > 1]
    for row in rows:
        name = str(row.get("artistName") or "").casefold()
        if not want or any(t in name for t in want):
            if row.get("previewUrl"):
                return {
                    "preview": str(row.get("previewUrl")),
                    "label": str(row.get("artistName") or artist) + " — " + str(row.get("trackName") or ""),
                }
    return None


def _itogi_search_payload(query_string: str) -> dict:
    params = parse_qs(query_string or "")
    raw_q = " ".join((params.get("q") or [""])[0].split())
    q = raw_q[:500] if _looks_like_url(raw_q) else raw_q[:80]
    nom_id = (params.get("nomination") or [""])[0]
    chapter = None
    nom = None
    for ch, n in _itogi_2026_nominations():
        if n.get("id") == nom_id:
            chapter, nom = ch, n
            break
    if not nom:
        return {"ok": False, "error": "Номинация не найдена"}
    kind = _search_kind_for(chapter, nom)
    if not q:
        return {"ok": True, "kind": kind, "items": []}
    if kind == "none":
        return {"ok": True, "kind": kind, "items": [], "note": "Впиши номинанта вручную"}
    if _looks_like_url(q):
        if kind not in ("music", "artist"):
            return {"ok": True, "kind": kind, "items": [], "note": "Ссылки поддерживаются только для музыкальных номинаций"}
        item = _resolve_music_link(q, artist_kind=(kind == "artist"))
        if item:
            return {"ok": True, "kind": kind, "items": [item], "note": "Ссылка распознана — можно добавить"}
        return {"ok": True, "kind": kind, "items": [], "note": "Ссылку не удалось распознать. Поддерживаются Spotify и Яндекс.Музыка."}
    keys = _api_keys()
    try:
        if kind in ("music", "artist"):
            items, note = _search_deezer(q, artist=(kind == "artist")), ""
        elif kind == "games":
            items, note = _search_igdb(q, keys)
        elif kind == "anime":
            items, note = _search_anilist(q), ""
        elif kind in ("series", "movie"):
            items, note = _search_tmdb(q, kind, keys)
        else:
            items, note = [], ""
    except Exception:
        items, note = [], "Поиск недоступен — впиши номинанта вручную"
    return {"ok": True, "kind": kind, "items": items, "note": note}


def _itogi_preview_audio(query_string: str) -> dict:
    params = parse_qs(query_string or "")
    nom_id = (params.get("nomination") or [""])[0]
    title = " ".join((params.get("title") or [""])[0].split())[:120]
    source = str((params.get("source") or [""])[0] or "").strip().lower()
    source_id = str((params.get("sourceId") or [""])[0] or "").strip()[:500]
    chapter = None
    nom = None
    for ch, n in _itogi_2026_nominations():
        if n.get("id") == nom_id:
            chapter, nom = ch, n
            break
    if not nom or not title:
        return {"ok": False, "error": "Нет данных"}
    kind = _search_kind_for(chapter, nom)
    if kind not in ("music", "artist"):
        return {"ok": False, "error": "Для этой номинации нет превью"}

    keys = _api_keys()
    resolved = None
    if _looks_like_url(source_id):
        try:
            resolved = _resolve_music_link(source_id, artist_kind=(kind == "artist"))
        except Exception:
            resolved = None
    if resolved and resolved.get("title"):
        title = resolved["title"]

    artist_hint = ""
    track_title = title
    if " — " in title:
        artist_hint, track_title = [x.strip() for x in title.split(" — ", 1)]
    elif " - " in title:
        artist_hint, track_title = [x.strip() for x in title.split(" - ", 1)]

    # 1) Точное превью Spotify, если добавлены ключи API.
    if source in ("spotify", "spotify-artist") and source_id:
        try:
            sm = _SPOTIFY_LINK_RE.search(source_id)
            if sm:
                skind = (sm.group("kind") or sm.group("kind2") or "").lower()
                sid = sm.group("id") or sm.group("id2") or ""
                if skind == "track":
                    meta = _spotify_meta("track", sid, keys)
                    if meta and meta.get("preview"):
                        return {
                            "ok": True,
                            "preview": meta["preview"],
                            "label": (meta.get("artist") + " — " + meta.get("title")).strip(" —"),
                            "kind": kind,
                        }
        except Exception:
            pass

    try:
        if kind == "artist":
            # Deezer: самый популярный трек исполнителя.
            try:
                found = _http_json("https://api.deezer.com/search/artist?limit=1&q=" + quote(title))
                artists = found.get("data") or []
                if artists:
                    top = _http_json("https://api.deezer.com/artist/" + str(artists[0].get("id")) + "/top?limit=1")
                    rows = top.get("data") or []
                    if rows and rows[0].get("preview"):
                        row = rows[0]
                        return {
                            "ok": True,
                            "preview": row.get("preview"),
                            "label": str((row.get("artist") or {}).get("name") or title) + " — " + str(row.get("title") or ""),
                            "kind": "artist",
                        }
            except Exception:
                pass
            # iTunes: первый трек этого исполнителя.
            it = _itunes_artist_preview(title)
            if it:
                return {"ok": True, "preview": it["preview"], "label": it["label"], "kind": "artist"}
            return {"ok": False, "error": "Превью не найдено"}

        # Deezer: ищем трек по названию.
        try:
            found = _http_json("https://api.deezer.com/search?limit=8&q=" + quote(title))
            rows = found.get("data") or []
            best = None
            q_key = _nominee_key(title)
            for row in rows:
                name_key = _nominee_key(str((row.get("artist") or {}).get("name") or "") + " " + str(row.get("title") or ""))
                score = sum(1 for token in q_key.split() if len(token) > 1 and token in name_key)
                if best is None or score > best[0]:
                    best = (score, row)
            if best and best[0] > 0 and best[1].get("preview"):
                row = best[1]
                return {
                    "ok": True,
                    "preview": row.get("preview"),
                    "label": str((row.get("artist") or {}).get("name") or "") + " — " + str(row.get("title") or ""),
                    "kind": kind,
                }
        except Exception:
            pass
        # iTunes: запасной вариант для треков, которых нет в Deezer.
        it = _itunes_preview(track_title or title, artist=artist_hint)
        if it:
            return {"ok": True, "preview": it["preview"], "label": it["label"], "kind": kind}
        return {"ok": False, "error": "Превью не найдено"}
    except Exception:
        return {"ok": False, "error": "Сервис превью недоступен"}


def _itogi_visual_url(value: str) -> str:
    url = str(value or "").strip()
    if url.startswith("//"):
        url = "https:" + url
    if url.startswith("http://"):
        url = "https://" + url[len("http://"):]
    return url if url.startswith("https://") else ""


def _itogi_preview_visual(query_string: str) -> dict:
    params = parse_qs(query_string or "")
    nom_id = (params.get("nomination") or [""])[0]
    title = " ".join((params.get("title") or [""])[0].split())[:120]
    source_id = str((params.get("sourceId") or [""])[0] or "").strip()[:500]
    chapter = None
    nom = None
    for ch, n in _itogi_2026_nominations():
        if n.get("id") == nom_id:
            chapter, nom = ch, n
            break
    if not nom or not title:
        return {}
    kind = _search_kind_for(chapter, nom)
    if kind not in ("music", "artist"):
        return {}
    if _looks_like_url(source_id):
        try:
            resolved = _resolve_music_link(source_id, artist_kind=(kind == "artist"))
            if resolved and resolved.get("title"):
                title = resolved["title"]
        except Exception:
            pass

    artist_hint = ""
    track_title = title
    if " — " in title:
        artist_hint, track_title = [x.strip() for x in title.split(" — ", 1)]
    elif " - " in title:
        artist_hint, track_title = [x.strip() for x in title.split(" - ", 1)]

    out = {
        "mediaKind": kind,
        "artist": artist_hint,
        "track": track_title,
        "cover": "",
        "artistCover": "",
    }

    def score_row(row: dict) -> int:
        name_key = _nominee_key(
            str(((row.get("artist") or {}).get("name")) or row.get("artistName") or "")
            + " " + str(row.get("title") or row.get("trackName") or "")
        )
        q_key = _nominee_key(title)
        return sum(1 for token in q_key.split() if len(token) > 1 and token in name_key)

    if kind == "artist":
        try:
            found = _http_json("https://api.deezer.com/search/artist?limit=6&q=" + quote(title))
            artists = found.get("data") or []
            best = None
            q_key = _nominee_key(title)
            for artist in artists:
                name_key = _nominee_key(str(artist.get("name") or ""))
                score = sum(1 for token in q_key.split() if len(token) > 1 and token in name_key)
                if best is None or score > best[0]:
                    best = (score, artist)
            if best and best[1]:
                artist = best[1]
                out["artist"] = str(artist.get("name") or title)
                out["artistCover"] = _itogi_visual_url(
                    artist.get("picture_xl") or artist.get("picture_big") or artist.get("picture_medium") or ""
                )
        except Exception:
            pass
        if not out["artistCover"]:
            try:
                rows = _itunes_rows(out["artist"] or title, entity="song", limit=10)
                for row in rows:
                    art = _itogi_visual_url(str(row.get("artworkUrl100") or ""))
                    if art:
                        out["artistCover"] = art.replace("100x100", "600x600")
                        break
            except Exception:
                pass
        return out

    try:
        found = _http_json("https://api.deezer.com/search?limit=8&q=" + quote(title))
        rows = found.get("data") or []
        best = None
        for row in rows:
            score = score_row(row)
            if best is None or score > best[0]:
                best = (score, row)
        if best and best[1]:
            row = best[1]
            artist = row.get("artist") or {}
            album = row.get("album") or {}
            out["artist"] = str(artist.get("name") or artist_hint)
            out["track"] = str(row.get("title") or track_title)
            out["cover"] = _itogi_visual_url(
                album.get("cover_xl") or album.get("cover_big") or album.get("cover_medium") or album.get("cover") or ""
            )
            if artist.get("id"):
                try:
                    info = _http_json("https://api.deezer.com/artist/" + str(artist["id"]))
                    out["artistCover"] = _itogi_visual_url(
                        info.get("picture_xl") or info.get("picture_big") or info.get("picture_medium") or ""
                    )
                except Exception:
                    pass
    except Exception:
        pass

    if not out["cover"]:
        try:
            row = _itunes_best(track_title or title, artist=artist_hint, entity="song")
            if row:
                art = _itogi_visual_url(str(row.get("artworkUrl100") or ""))
                if art:
                    out["cover"] = art.replace("100x100", "600x600")
                if not out["artist"]:
                    out["artist"] = str(row.get("artistName") or "")
                if not out["track"]:
                    out["track"] = str(row.get("trackName") or "")
        except Exception:
            pass
    if not out["artistCover"]:
        out["artistCover"] = out["cover"]
    return out


def _itogi_preview_payload(query_string: str) -> dict:
    data = _itogi_preview_audio(query_string)
    try:
        visual = _itogi_preview_visual(query_string)
    except Exception:
        visual = {}
    if visual:
        data = dict(data)
        for key, value in visual.items():
            if value:
                data.setdefault(key, value)
    return data


def _itogi_2026_vote_closed() -> bool:
    import datetime as _dt
    deadline = _dt.datetime.fromisoformat(ITOGI_2026_VOTE_DEADLINE_ISO)
    return _dt.datetime.now(_dt.timezone.utc) >= deadline


ITOGI_2026_VOTES_FILE = DATA_DIR / "itogi2026.json"
ITOGI_2026_VOTES_LOCK = threading.Lock()


def _read_itogi_votes() -> dict:
    try:
        if ITOGI_2026_VOTES_FILE.exists():
            raw = json.loads(ITOGI_2026_VOTES_FILE.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                votes = raw.get("votes")
                out = {
                    "published": bool(raw.get("published")),
                    "votes": votes if isinstance(votes, dict) else {},
                }
                show = raw.get("show")
                if isinstance(show, dict):
                    out["show"] = show
                return out
    except Exception:
        pass
    return {"published": False, "votes": {}}


def _write_itogi_votes(data: dict):
    DATA_DIR.mkdir(exist_ok=True)
    tmp = ITOGI_2026_VOTES_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
    tmp.replace(ITOGI_2026_VOTES_FILE)


def _itogi_show_default(preview: bool = False, preview_by: str = "") -> dict:
    now = now_ms()
    return {
        "index": 0,
        "stage": "intro",
        "stageAt": now,
        "ready": {},
        "preview": bool(preview),
        "previewBy": _norm_login(preview_by) if preview_by else "",
        "startedAt": now,
        "updatedAt": now,
        "active": True,
    }


def _itogi_show_required_logins(show, registered_logins, is_admin: bool = False):
    if show.get("preview"):
        by = _norm_login(show.get("previewBy"))
        if by:
            return {by}
    return set(registered_logins)


def _itogi_show_registered(users=None):
    if users is None:
        with USERS_LOCK:
            users = _read_users()
    logins = {_norm_login(u.get("login")) for u in users if u.get("participatedYear2026")}
    logins.discard("")
    return logins, users


def _itogi_show_tick(state: dict, now: int = None) -> bool:
    """Продвигает живой показ по времени/голосам. Возвращает True, если что-то изменилось."""
    now = int(now or now_ms())
    show = state.get("show")
    if not isinstance(show, dict) or not show.get("active"):
        return False
    noms = list(_itogi_2026_nominations())
    total = len(noms)
    idx = max(0, int(show.get("index") or 0))
    stage = str(show.get("stage") or "intro")
    stage_at = float(show.get("stageAt") or now)
    if idx >= total:
        if stage != "finished":
            show["stage"] = "finished"
            show["stageAt"] = now
            show["updatedAt"] = now
            return True
        return False

    changed = False
    if stage == "intro" and now - stage_at >= ITOGI_SHOW_INTRO_MS:
        stage = "transition"
        stage_at = stage_at + ITOGI_SHOW_INTRO_MS
        changed = True
    if stage == "transition" and now - stage_at >= ITOGI_SHOW_TRANSITION_MS:
        stage = "vote"
        stage_at = stage_at + ITOGI_SHOW_TRANSITION_MS
        changed = True

    votes = state.get("votes") if isinstance(state.get("votes"), dict) else {}
    nom_id = noms[idx][1].get("id") if idx < total else None

    if stage == "vote":
        registered, _ = _itogi_show_registered()
        required = _itogi_show_required_logins(show, registered)
        nom_votes = votes.get(nom_id) if isinstance(votes.get(nom_id), dict) else {}

        def _has_vote(login):
            return bool(_nominee_entry(nom_votes.get(login))["title"])

        if required and all(_has_vote(login) for login in required):
            stage = "results"
            stage_at = now
            show["ready"] = {}
            changed = True

    if stage == "results":
        registered, _ = _itogi_show_registered()
        required = _itogi_show_required_logins(show, registered)
        ready = show.get("ready") if isinstance(show.get("ready"), dict) else {}
        ready_norm = {_norm_login(k) for k in ready.keys()}
        if required and all(login in ready_norm for login in required):
            stage = "next"
            stage_at = now
            changed = True

    if stage == "next" and now - stage_at >= ITOGI_SHOW_NEXT_MS:
        idx += 1
        show["index"] = idx
        show["ready"] = {}
        stage = "finished" if idx >= total else "intro"
        stage_at = now
        changed = True

    if changed:
        show["stage"] = stage
        show["stageAt"] = stage_at
        show["updatedAt"] = now
    return changed


def _itogi_show_ensure(user=None) -> dict:
    """Лениво запускает живой показ в 16:00 и сохраняет изменения этапа."""
    now = now_ms()
    live_due = _itogi_2026_is_closed()
    changed = False
    with ITOGI_2026_VOTES_LOCK:
        state = _read_itogi_votes()
        show = state.get("show")
        is_preview = isinstance(show, dict) and bool(show.get("preview"))
        if live_due and is_preview:
            # Предпросмотр главного админа не должен попасть в настоящий эфир.
            state["votes"] = {}
            state["show"] = _itogi_show_default(preview=False)
            changed = True
        elif not isinstance(show, dict):
            if live_due and user and (user.get("participatedYear2026") or _is_admin(user)):
                state["show"] = _itogi_show_default(preview=False)
                changed = True
        elif not show.get("active") and live_due and user and (user.get("participatedYear2026") or _is_admin(user)):
            state["show"] = _itogi_show_default(preview=False)
            changed = True
        if isinstance(state.get("show"), dict) and state["show"].get("active"):
            changed = _itogi_show_tick(state, now) or changed
        if changed:
            _write_itogi_votes(state)
    return state


def _itogi_show_snapshot(state: dict, user=None, now: int = None):
    now = int(now or now_ms())
    show = state.get("show")
    if not isinstance(show, dict) or not show.get("active"):
        return None
    if not user:
        return None
    is_admin = _is_admin(user)
    my_login = _norm_login(user.get("login")) if user else ""
    if show.get("preview") and my_login != _norm_login(show.get("previewBy")) and not is_admin:
        return None
    noms = list(_itogi_2026_nominations())
    total = len(noms)
    idx = max(0, int(show.get("index") or 0))
    stage = str(show.get("stage") or "intro")
    if idx >= total:
        stage = "finished"
    registered, users = _itogi_show_registered()
    display_by_login = {
        _norm_login(u.get("login")): (u.get("displayName") or u.get("login"))
        for u in users
        if u.get("participatedYear2026")
    }
    required = _itogi_show_required_logins(show, registered, is_admin)
    votes = state.get("votes") if isinstance(state.get("votes"), dict) else {}
    ready_raw = show.get("ready") if isinstance(show.get("ready"), dict) else {}
    ready_norm = {_norm_login(k) for k in ready_raw.keys()}
    ready_users = sorted(
        [{"login": l, "name": display_by_login.get(l, l)} for l in required if l in ready_norm],
        key=lambda x: str(x["name"]).casefold(),
    )
    pending_ready = sorted(
        [{"login": l, "name": display_by_login.get(l, l)} for l in required if l not in ready_norm],
        key=lambda x: str(x["name"]).casefold(),
    )
    stage_at = float(show.get("stageAt") or now)
    durations = {
        "intro": ITOGI_SHOW_INTRO_MS,
        "transition": ITOGI_SHOW_TRANSITION_MS,
        "next": ITOGI_SHOW_NEXT_MS,
    }
    left = durations.get(stage)
    out = {
        "active": True,
        "preview": bool(show.get("preview")),
        "index": idx,
        "number": min(idx + 1, total),
        "total": total,
        "stage": stage,
        "stageAt": int(stage_at),
        "serverNow": now,
        "stageLeftMs": max(0, int(left - (now - stage_at))) if left else 0,
        "requiredCount": len(required),
        "readyUsers": ready_users,
        "pendingReady": pending_ready,
        "myReady": my_login in ready_norm,
        "allReady": bool(required and required <= ready_norm),
        "isAdmin": is_admin,
    }
    if stage == "finished" or idx >= total:
        out["stage"] = "finished"
        out["nomination"] = None
        out["reveals"] = []
        out["tallies"] = []
        out["winner"] = None
        return out

    chapter, nom = noms[idx]
    nom_id = nom.get("id")
    nom_votes = votes.get(nom_id) if isinstance(votes.get(nom_id), dict) else {}
    entries = []
    for login, value in nom_votes.items():
        nl = _norm_login(login)
        if nl not in registered:
            continue
        entry = _nominee_entry(value)
        if entry["title"]:
            entries.append((nl, entry))
    voted_logins = {nl for nl, _ in entries}
    pending_voters = sorted(
        [{"login": l, "name": display_by_login.get(l, l)} for l in required if l not in voted_logins],
        key=lambda x: str(x["name"]).casefold(),
    )
    my_vote = next((e["title"] for nl, e in entries if nl == my_login), None)
    reveals = []
    tallies = []
    if stage in ("results", "next") or is_admin:
        vote_map = {nl: e for nl, e in entries}
        reveals = sorted(
            [{
                "login": nl,
                "name": display_by_login.get(nl, nl),
                "title": vote_map[nl]["title"],
                "source": vote_map[nl].get("source", ""),
                "sourceId": vote_map[nl].get("sourceId", ""),
            } for nl in vote_map],
            key=lambda x: str(x.get("name") or x.get("login")).casefold(),
        )
        tally_map = {}
        for nl, entry in entries:
            key = _nominee_key(entry["title"])
            if key not in tally_map:
                tally_map[key] = {
                    "title": entry["title"],
                    "count": 0,
                    "source": entry.get("source", ""),
                    "sourceId": entry.get("sourceId", ""),
                }
            tally_map[key]["count"] += 1
        tallies = sorted(tally_map.values(), key=lambda x: (-x["count"], x["title"].casefold()))
    out.update({
        "chapter": {
            "id": chapter.get("id"),
            "icon": chapter.get("icon"),
            "title": chapter.get("title"),
            "subtitle": chapter.get("subtitle"),
        },
        "nomination": {
            "id": nom_id,
            "title": nom.get("title"),
            "desc": nom.get("desc"),
            "search": _search_kind_for(chapter, nom),
        },
        "votedCount": len([l for l in required if l in voted_logins]),
        "pendingVoters": pending_voters,
        "myVote": my_vote,
        "allVoted": bool(required and required <= voted_logins),
        "reveals": reveals,
        "tallies": tallies,
        "winner": tallies[0] if tallies else None,
    })
    return out


def _itogi_2026_achievement_due() -> bool:
    import datetime as _dt
    return _dt.datetime.now(_dt.timezone.utc) >= _dt.datetime.fromisoformat(ITOGI_2026_ACHIEVEMENT_DATE_ISO)


def _grant_itogoved26(force: bool = False) -> int:
    """Выдаёт ачивку «Итоговед '26» всем зарегистрировавшимся. После 20.12.2026 — автоматически."""
    if not force and not _itogi_2026_achievement_due():
        return 0
    granted = 0
    with USERS_LOCK:
        users = _read_users()
        changed = False
        for u in users:
            if not u.get("participatedYear2026"):
                continue
            ach = _as_str_list(u.get("achievements"))
            if ITOGI_2026_ACHIEVEMENT_ID not in ach:
                ach.append(ITOGI_2026_ACHIEVEMENT_ID)
                granted += 1
            if u.get("achievements") != ach:
                u["achievements"] = ach
                changed = True
        if changed:
            _write_users(users)
    return granted


def _achievement_worker():
    while True:
        try:
            _grant_itogoved26()
        except Exception:
            pass
        time.sleep(300)


def _itogi_2026_vote_state(user=None) -> dict:
    data = _itogi_show_ensure(user)
    with USERS_LOCK:
        users = _read_users()
    participants = [u for u in users if u.get("participatedYear2026")]
    registered_logins = {_norm_login(u.get("login")) for u in participants}
    registered_logins.discard("")
    display_by_login = {
        _norm_login(u.get("login")): (u.get("displayName") or u.get("login"))
        for u in participants
    }
    my_login = _norm_login(user.get("login")) if user else ""
    is_admin = _is_admin(user)

    votes = data.get("votes") if isinstance(data.get("votes"), dict) else {}
    nom_ids = [nom.get("id") for _, nom in _itogi_2026_nominations()]
    my_votes = 0
    completed = True
    chapters_out = []

    for chapter in ITOGI_2026_CHAPTERS:
        noms_out = []
        for nom in chapter.get("nominations") or []:
            nom_id = nom.get("id")
            raw_votes = votes.get(nom_id) if isinstance(votes.get(nom_id), dict) else {}
            entries = []
            for login, value in raw_votes.items():
                nl = _norm_login(login)
                if nl not in registered_logins:
                    continue
                entry = _nominee_entry(value)
                if not entry["title"]:
                    continue
                entries.append((nl, entry))
            tally_map = {}
            for _, entry in entries:
                key = _nominee_key(entry["title"])
                if key not in tally_map:
                    tally_map[key] = {"title": entry["title"], "count": 0}
                tally_map[key]["count"] += 1
            tallies = sorted(tally_map.values(), key=lambda x: (-x["count"], x["title"].casefold()))
            my_vote = next((e["title"] for nl, e in entries if nl == my_login), None)
            if my_vote:
                my_votes += 1
            else:
                completed = False
            reveals = []
            if entries and (is_admin or (registered_logins and len(entries) >= len(registered_logins))):
                vote_map = {login: entry for login, entry in entries}
                reveals = [
                    {
                        "login": login,
                        "name": display_by_login.get(login, login),
                        "title": vote_map[login]["title"],
                    }
                    for login in sorted(vote_map, key=lambda l: str(display_by_login.get(l, l)).casefold())
                ]
            noms_out.append({
                "id": nom_id,
                "title": nom.get("title"),
                "desc": nom.get("desc"),
                "search": _search_kind_for(chapter, nom),
                "tallies": tallies,
                "reveals": reveals,
                "totalVotes": len(entries),
                "votedCount": len(entries),
                "myVote": my_vote,
            })
        chapters_out.append({
            "id": chapter.get("id"),
            "icon": chapter.get("icon"),
            "title": chapter.get("title"),
            "subtitle": chapter.get("subtitle"),
            "nominations": noms_out,
        })

    all_noms = len(nom_ids)

    def _has_vote(login, nid):
        nom_votes = votes.get(nid)
        if not isinstance(nom_votes, dict):
            return False
        return bool(_nominee_entry(nom_votes.get(login))["title"])

    completed_voters = 0
    if registered_logins and all_noms:
        for login in registered_logins:
            if all(_has_vote(login, nid) for nid in nom_ids):
                completed_voters += 1
    voted_users = 0
    for login in registered_logins:
        if any(_has_vote(login, nid) for nid in nom_ids):
            voted_users += 1

    registered_count = len(registered_logins)
    all_voted = registered_count > 0 and completed_voters >= registered_count

    admin_participants = []
    if is_admin:
        for u in participants:
            login = _norm_login(u.get("login"))
            done = sum(1 for nid in nom_ids if _has_vote(login, nid))
            admin_participants.append({
                "login": u.get("login"),
                "displayName": u.get("displayName") or u.get("login"),
                "votes": done,
                "total": all_noms,
                "completed": done >= all_noms,
            })

    return {
        "ok": True,
        "chapters": chapters_out,
        "registered": registered_count,
        "votedUsers": voted_users,
        "completedVoters": completed_voters,
        "allVoted": all_voted,
        "published": bool(data.get("published")),
        "closed": _itogi_2026_vote_closed(),
        "myVotes": my_votes,
        "myTotal": all_noms,
        "myCompleted": bool(my_login and all_noms and completed),
        "canVote": bool(user and (user.get("participatedYear2026") or is_admin) and not _itogi_2026_vote_closed() and not data.get("published")),
        "isAdmin": is_admin,
        "authenticated": bool(user),
        "login": my_login,
        "participated": bool(user and user.get("participatedYear2026")),
        "participants": admin_participants,
        "show": _itogi_show_snapshot(data, user),
        "serverNow": now_ms(),
    }


def _handle_itogi_vote(handler):
    u = _session_user(handler.headers)
    if not u:
        return 401, {"ok": False, "error": "Нужно войти в аккаунт MashApp"}
    is_admin = _is_admin(u)
    if not u.get("participatedYear2026") and not is_admin:
        return 403, {"ok": False, "error": "Голосовать могут только зарегистрированные участники"}
    if _itogi_2026_vote_closed():
        return 403, {"ok": False, "error": "Голосование закрыто"}
    data = _read_json_body(handler)
    nom_id = str(data.get("nomination") or "").strip()
    title = " ".join(str(data.get("title") or "").split())[:120]
    source = str(data.get("source") or "manual").strip()[:24] or "manual"
    source_id = str(data.get("sourceId") or "").strip()[:500]
    found_nom = None
    for _, nom in _itogi_2026_nominations():
        if nom.get("id") == nom_id:
            found_nom = nom
            break
    if not found_nom:
        return 400, {"ok": False, "error": "Номинация не найдена"}
    if not title:
        return 400, {"ok": False, "error": "Впиши имя номинанта"}
    login = _norm_login(u.get("login"))
    if not login:
        return 400, {"ok": False, "error": "Некорректный аккаунт"}

    state = _itogi_show_ensure(u)
    show = state.get("show")
    if not isinstance(show, dict) or not show.get("active"):
        return 409, {"ok": False, "error": "Показ ещё не начался"}
    stage = str(show.get("stage") or "")
    idx = max(0, int(show.get("index") or 0))
    noms = list(_itogi_2026_nominations())
    current_id = noms[idx][1].get("id") if idx < len(noms) else None
    if stage != "vote" or current_id != nom_id:
        return 409, {"ok": False, "error": "Сейчас другой этап показа. Дождись своей номинации."}
    if show.get("preview") and login != _norm_login(show.get("previewBy")) and not is_admin:
        return 403, {"ok": False, "error": "Сейчас идёт предпросмотр показа"}

    with ITOGI_2026_VOTES_LOCK:
        state = _read_itogi_votes()
        if state.get("published"):
            return 403, {"ok": False, "error": "Голосование уже завершено"}
        votes = state.get("votes")
        if not isinstance(votes, dict):
            votes = {}
        nom_votes = votes.get(nom_id)
        if not isinstance(nom_votes, dict):
            nom_votes = {}
        prev = _nominee_entry(nom_votes.get(login))
        already = _nominee_key(prev["title"]) == _nominee_key(title)
        nom_votes[login] = {"title": title, "source": source, "sourceId": source_id}
        votes[nom_id] = nom_votes
        state["votes"] = votes
        _itogi_show_tick(state)
        _write_itogi_votes(state)
        snapshot = _itogi_show_snapshot(state, u)
    return 200, {"ok": True, "already": already, "nomination": nom_id, "title": title, "show": snapshot}


def _handle_itogi_show(handler):
    u = _session_user(handler.headers)
    if not u:
        return 401, {"ok": False, "error": "Нужно войти в аккаунт MashApp"}
    is_admin = _is_admin(u)
    login = _norm_login(u.get("login"))
    data = _read_json_body(handler)
    action = str(data.get("action") or "").strip()
    live = _itogi_2026_is_closed()

    with ITOGI_2026_VOTES_LOCK:
        state = _read_itogi_votes()
        show = state.get("show") if isinstance(state.get("show"), dict) else None

        if action == "start":
            if not is_admin:
                if not u.get("participatedYear2026"):
                    return 403, {"ok": False, "error": "Показ доступен только участникам"}
                if not live:
                    return 403, {"ok": False, "error": "Показ откроется 19.12.2026 в 16:00 МСК"}
                if isinstance(show, dict) and show.get("active"):
                    return 200, {"ok": True, "action": action, "show": _itogi_show_snapshot(state, u)}
            state["votes"] = {}
            state["show"] = _itogi_show_default(preview=not live, preview_by=login if not live else "")
            _itogi_show_tick(state)
            _write_itogi_votes(state)
            return 200, {"ok": True, "action": action, "show": _itogi_show_snapshot(state, u)}

        if not isinstance(show, dict) or not show.get("active"):
            return 409, {"ok": False, "error": "Показ не запущен"}

        if action == "ready":
            registered, _ = _itogi_show_registered()
            required = _itogi_show_required_logins(show, registered, is_admin)
            if login not in required:
                return 403, {"ok": False, "error": "Ты не участвуешь в этом показе"}
            if str(show.get("stage") or "") not in ("results", "next"):
                return 409, {"ok": False, "error": "Сейчас ещё не этап итогов"}
            ready = show.get("ready") if isinstance(show.get("ready"), dict) else {}
            ready[login] = now_ms()
            show["ready"] = ready
        elif action == "force-results":
            if not is_admin:
                return 403, {"ok": False, "error": "Недостаточно прав"}
            show["stage"] = "results"
            show["stageAt"] = now_ms()
            show["ready"] = {}
        elif action == "force-next":
            if not is_admin:
                return 403, {"ok": False, "error": "Недостаточно прав"}
            idx = max(0, int(show.get("index") or 0)) + 1
            show["index"] = idx
            show["stage"] = "finished" if idx >= len(list(_itogi_2026_nominations())) else "intro"
            show["stageAt"] = now_ms()
            show["ready"] = {}
        elif action == "skip-intro":
            if not is_admin:
                return 403, {"ok": False, "error": "Недостаточно прав"}
            show["stage"] = "vote"
            show["stageAt"] = now_ms()
            show["ready"] = {}
        elif action == "restart":
            if not is_admin:
                return 403, {"ok": False, "error": "Недостаточно прав"}
            state["votes"] = {}
            state["show"] = _itogi_show_default(preview=not live, preview_by=login if not live else "")
        elif action == "reset":
            if not is_admin:
                return 403, {"ok": False, "error": "Недостаточно прав"}
            state["votes"] = {}
            state.pop("show", None)
            _write_itogi_votes(state)
            return 200, {"ok": True, "action": action, "show": None}
        else:
            return 400, {"ok": False, "error": "Неизвестное действие"}

        _itogi_show_tick(state)
        _write_itogi_votes(state)
        return 200, {"ok": True, "action": action, "show": _itogi_show_snapshot(state, u)}


def _handle_itogi_admin(handler):
    u = _session_user(handler.headers)
    if not u:
        return 401, {"ok": False, "error": "Нужно войти в аккаунт MashApp"}
    if not _is_admin(u):
        return 403, {"ok": False, "error": "Недостаточно прав"}
    data = _read_json_body(handler)
    action = str(data.get("action") or "").strip()
    with ITOGI_2026_VOTES_LOCK:
        state = _read_itogi_votes()
        if action == "publish":
            state["published"] = True
        elif action == "unpublish":
            state["published"] = False
        elif action == "reset-votes":
            state["votes"] = {}
            state["published"] = False
            state.pop("show", None)
        elif action == "grant-achievements":
            granted = _grant_itogoved26(force=True)
            return 200, {"ok": True, "action": action, "granted": granted}
        else:
            return 400, {"ok": False, "error": "Неизвестное действие"}
        _write_itogi_votes(state)
    return 200, {"ok": True, "action": action, "published": bool(state.get("published"))}



def _itogi_2026_is_closed() -> bool:
    import datetime as _dt
    deadline = _dt.datetime.fromisoformat(ITOGI_2026_DEADLINE_ISO)
    return _dt.datetime.now(_dt.timezone.utc) >= deadline


def _itogi_2026_registered_count(users=None) -> int:
    if users is None:
        with USERS_LOCK:
            users = _read_users()
    return sum(1 for u in users if u.get("participatedYear2026"))


def _itogi_2026_status(user=None) -> dict:
    return {
        "ok": True,
        "eventDate": ITOGI_2026_EVENT_DATE,
        "deadline": ITOGI_2026_DEADLINE_ISO,
        "voteDeadline": ITOGI_2026_VOTE_DEADLINE_ISO,
        "closed": _itogi_2026_is_closed(),
        "voteClosed": _itogi_2026_vote_closed(),
        "registered": _itogi_2026_registered_count(),
        "authenticated": bool(user),
        "participated": bool(user and user.get("participatedYear2026")),
        "isAdmin": _is_admin(user),
        "role": str((user or {}).get("role") or ""),
    }


def _handle_itogi_register(handler):
    u = _session_user(handler.headers)
    if not u:
        return 401, {"ok": False, "error": "Нужно войти в аккаунт MashApp"}
    if _itogi_2026_is_closed():
        return 403, {"ok": False, "error": "Регистрация закрыта: 19.12.2026, 16:00 МСК"}
    updated = None
    already = False
    with USERS_LOCK:
        users = _read_users()
        for i, cur in enumerate(users):
            if cur.get("user_id") == u.get("user_id"):
                already = bool(cur.get("participatedYear2026"))
                cur["participatedYear2026"] = True
                users[i] = cur
                _write_users(users)
                updated = cur
                break
        count = _itogi_2026_registered_count(users)
    if updated is None:
        return 404, {"ok": False, "error": "Пользователь не найден"}
    return 200, {"ok": True, "already": already, "registered": count, "user": _public_user(updated)}


def _send_auth(handler, status: int, payload: dict, token):
    body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    handler.send_response(status)
    handler.send_header("Content-Type", "application/json; charset=utf-8")
    handler.send_header("Content-Length", str(len(body)))
    handler.send_header("Cache-Control", "no-store")
    if token is not None:
        secure = "; Secure" if handler.headers.get("X-Forwarded-Proto", "") == "https" else ""
        max_age = "; Max-Age=0" if token == "" else "; Max-Age=2592000"
        handler.send_header("Set-Cookie", "mashup_auth=" + token + "; HttpOnly; Path=/; SameSite=Lax" + secure + max_age)
    handler.end_headers()
    handler.wfile.write(body)


def _public_state(state: dict) -> dict:
    return {
        "protocol": state.get("protocol", PROTOCOL),
        "updatedAt": as_int(state.get("updatedAt")),
        "mashup": state.get("mashup"),
        "itogi": state.get("itogi"),
        "library": state.get("library"),
    }


def _merge_state(current: dict, incoming: dict) -> dict:
    stamp = now_ms()
    touched = {}

    itogi = incoming.get("itogi")
    legacy_storage = incoming.get("storage")
    if isinstance(itogi, dict) or isinstance(legacy_storage, dict):
        section = dict(itogi) if isinstance(itogi, dict) else {}
        existing = current.get("itogi")
        existing_storage = existing.get("storage") if isinstance(existing, dict) else {}
        merged_storage = dict(existing_storage) if isinstance(existing_storage, dict) else {}
        merged_storage.update(_clean_itogi_storage(section.get("storage")))
        merged_storage.update(_clean_itogi_storage(legacy_storage))
        section["updatedAt"] = stamp
        section["storage"] = merged_storage
        current["itogi"] = section
        touched["itogi"] = stamp

    mashup = incoming.get("mashup")
    incoming_data = _section_data(mashup)
    if incoming_data is not None:
        baseline = as_int(mashup.get("updatedAt")) or as_int(incoming_data.get("updatedAt")) or 1
        incoming_data = _init_sync_meta(incoming_data, baseline)
        current_section = current.get("mashup")
        current_data = _section_data(current_section)
        if current_data is None:
            merged_data = _merge_mashup_data({}, incoming_data)
        else:
            current_baseline = (
                as_int(current_section.get("updatedAt"))
                or as_int(current_data.get("updatedAt"))
                or 1
            )
            current_data = _init_sync_meta(current_data, current_baseline)
            merged_data = _merge_mashup_data(current_data, incoming_data)
            merged_data = _protect_no_silent_drop(current_data, incoming_data, merged_data)
        current["mashup"] = {"updatedAt": stamp, "data": merged_data}
        touched["mashup"] = stamp

    if incoming.get("library") is not None:
        touched.update(_library_merge(current, incoming))

    current["protocol"] = PROTOCOL
    current["updatedAt"] = stamp
    return touched


# --- Колесо Фортуны: Random.org, история прокрутов и достижения ---
WHEEL_HISTORY_FILE = DATA_DIR / "wheel.json"
WHEEL_HISTORY_LOCK = threading.Lock()
WHEEL_HISTORY_LIMIT = 300
WHEEL_MAX_ITEMS = 500
WHEEL_LIST_FILE = DATA_DIR / "wheel_lists.json"
WHEEL_LIST_LOCK = threading.Lock()
WHEEL_LIST_ITEMS_LIMIT = 120
WHEEL_ACHIEVEMENTS = (("wheel-1", 1), ("wheel-5", 5), ("wheel-10", 10))


def _wheel_clean_item(raw):
    if not isinstance(raw, dict):
        return None
    code = str(raw.get("code") or "").strip()[:80]
    img = str(raw.get("img") or "").strip()[:800]
    eid = str(raw.get("id") or "").strip()[:120]
    if not code and not img:
        return None
    if img and not (img.startswith("https://") or img.startswith("http://") or img.startswith("/")):
        img = ""
    return {"id": eid, "code": code or "—", "img": img}


def _wheel_read_history():
    try:
        if WHEEL_HISTORY_FILE.exists():
            raw = json.loads(WHEEL_HISTORY_FILE.read_text(encoding="utf-8"))
            spins = raw.get("spins") if isinstance(raw, dict) else raw
            if isinstance(spins, list):
                return [s for s in spins if isinstance(s, dict)][:WHEEL_HISTORY_LIMIT]
    except Exception:
        pass
    return []


def _wheel_write_history(spins):
    DATA_DIR.mkdir(exist_ok=True)
    tmp = WHEEL_HISTORY_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps({"spins": spins[:WHEEL_HISTORY_LIMIT]}, ensure_ascii=False, indent=2), encoding="utf-8")
    tmp.replace(WHEEL_HISTORY_FILE)


def _wheel_read_lists():
    try:
        if WHEEL_LIST_FILE.exists():
            raw = json.loads(WHEEL_LIST_FILE.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                return raw
    except Exception:
        pass
    return {}


def _wheel_write_lists(lists):
    DATA_DIR.mkdir(exist_ok=True)
    tmp = WHEEL_LIST_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(lists, ensure_ascii=False, indent=2), encoding="utf-8")
    tmp.replace(WHEEL_LIST_FILE)


def _wheel_clean_items(raw, limit=WHEEL_LIST_ITEMS_LIMIT):
    if not isinstance(raw, list):
        return []
    out = []
    seen = set()
    for value in raw[: max(0, limit)]:
        item = _wheel_clean_item(value)
        if not item:
            continue
        key = item["id"] or (item["code"] + "|" + item["img"])
        if key in seen:
            continue
        seen.add(key)
        out.append(item)
    return out


def _wheel_clean_mode(value):
    return "elimination" if str(value or "").strip().lower() == "elimination" else "normal"


def _wheel_clean_duration(value):
    try:
        duration = float(value)
    except (TypeError, ValueError):
        return 6.0
    if duration != duration or duration in (float("inf"), float("-inf")):
        return 6.0
    if duration <= 0:
        return 6.0
    return round(duration, 3)


def _wheel_random_index(max_value):
    max_value = max(1, min(as_int(max_value) or 1, WHEEL_MAX_ITEMS))
    if max_value <= 1:
        return 0, "random.org"
    key = (os.environ.get("RANDOM_ORG_API_KEY") or _api_keys().get("random_org_api_key") or "").strip()
    if key:
        try:
            payload = json.dumps({
                "jsonrpc": "2.0",
                "method": "generateIntegers",
                "params": {"apiKey": key, "n": 1, "min": 0, "max": max_value - 1, "replacement": True, "base": 10},
                "id": 1,
            }).encode("utf-8")
            data = _http_json(
                "https://api.random.org/json-rpc/4/invoke",
                data=payload,
                headers={"Content-Type": "application/json"},
                timeout=8,
            )
            value = int(data["result"]["random"]["data"][0])
            if 0 <= value < max_value:
                return value, "random.org"
        except Exception:
            pass
    try:
        query = urlencode({
            "num": 1,
            "min": 0,
            "max": max_value - 1,
            "col": 1,
            "base": 10,
            "format": "plain",
            "rnd": "new",
        })
        req = urllib.request.Request(
            "https://www.random.org/integers/?" + query,
            headers={"User-Agent": "MashAppWheel/1.0"},
        )
        with urllib.request.urlopen(req, timeout=8) as resp:
            text = resp.read(200).decode("utf-8", "replace").strip()
        value = int(text)
        if 0 <= value < max_value:
            return value, "random.org"
    except Exception:
        pass
    return secrets.randbelow(max_value), "local"


# Поиск игр: внешние API не должны блокировать ответ сервера.
_STEAM_SEARCH_DOWN_UNTIL = 0.0
_EXT_SEARCH_POOL = concurrent.futures.ThreadPoolExecutor(max_workers=4, thread_name_prefix="mash-ext")


class SiteHandler(SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=str(ROOT), **kwargs)

    def _send_json(self, status: int, payload: dict):
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _read_body(self) -> bytes:
        length = int(self.headers.get("Content-Length", "0") or "0")
        return self.rfile.read(length) if length > 0 else b""

    def end_headers(self):
        try:
            if unquote(urlparse(self.path).path).endswith(".html"):
                self.send_header("Cache-Control", "no-store")
        except Exception:
            pass
        super().end_headers()

    def do_GET(self):
        parsed = urlparse(self.path)
        path = unquote(parsed.path)
        if path == "/api/auth/me":
            r = _handle_auth(self, path, "GET")
            if r is not None:
                status, payload, token = r
                return _send_auth(self, status, payload, token)
        if path == "/api/presence":
            r = _handle_auth(self, path, "GET")
            if r is not None:
                status, payload, token = r
                return _send_auth(self, status, payload, token)
        if path == "/api/user":
            login = _norm_login((parse_qs(parsed.query).get("login") or [""])[0])
            if not login:
                return self._send_json(400, {"ok": False, "error": "login required"})
            target = _find_user_by_login(login)
            if not target:
                return self._send_json(404, {"ok": False, "error": "Пользователь не найден"})
            return self._send_json(200, {"ok": True, "user": _public_user(target)})
        if path == "/api/friends":
            u = _session_user(self.headers)
            if not u:
                return self._send_json(401, {"ok": False, "error": "Не авторизован"})
            return self._send_json(200, _friends_payload(u))
        if path == "/api/itogi/status":
            return self._send_json(200, _itogi_2026_status(_session_user(self.headers)))
        if path == "/api/admin/users":
            status, payload = _handle_admin_users(self)
            return self._send_json(status, payload)
        if path == "/api/itogi/vote-state":
            return self._send_json(200, _itogi_2026_vote_state(_session_user(self.headers)))
        if path == "/api/wheel/random":
            u = _session_user(self.headers)
            if not u:
                return self._send_json(401, {"ok": False, "error": "Не авторизован"})
            try:
                max_n = int((parse_qs(parsed.query).get("max") or ["0"])[0])
            except Exception:
                max_n = 0
            if max_n < 1 or max_n > WHEEL_MAX_ITEMS:
                return self._send_json(400, {"ok": False, "error": f"max должен быть от 1 до {WHEEL_MAX_ITEMS}"})
            index, source = _wheel_random_index(max_n)
            return self._send_json(200, {"ok": True, "index": index, "source": source})
        if path == "/api/wheel/history":
            params = parse_qs(parsed.query)
            login = _norm_login((params.get("login") or [""])[0])
            with WHEEL_HISTORY_LOCK:
                spins = _wheel_read_history()
            if login:
                user = _find_user_by_login(login)
                if not user:
                    return self._send_json(404, {"ok": False, "error": "Пользователь не найден"})
                own = [s for s in spins if _norm_login(s.get("user")) == login]
                return self._send_json(200, {
                    "ok": True,
                    "login": login,
                    "userName": user.get("displayName") or user.get("login") or login,
                    "avatar": user.get("avatar") or "",
                    "wheelSpins": as_int(user.get("wheelSpins")),
                    "spins": own,
                })
            u = _session_user(self.headers)
            if not u:
                return self._send_json(401, {"ok": False, "error": "Не авторизован"})
            return self._send_json(200, {"ok": True, "spins": spins, "wheelSpins": as_int(u.get("wheelSpins"))})
        if path == "/api/wheel/list":
            u = _session_user(self.headers)
            if not u:
                return self._send_json(401, {"ok": False, "error": "Не авторизован"})
            with WHEEL_LIST_LOCK:
                lists = _wheel_read_lists()
            saved = lists.get(str(u.get("user_id") or ""))
            if not isinstance(saved, dict):
                saved = {}
            items = _wheel_clean_items(saved.get("items"))
            original = _wheel_clean_items(saved.get("originalItems")) or list(items)
            champion = _wheel_clean_item(saved.get("champion")) if isinstance(saved.get("champion"), dict) else None
            payload = {
                "items": items,
                "originalItems": original,
                "mode": _wheel_clean_mode(saved.get("mode")),
                "duration": _wheel_clean_duration(saved.get("duration")),
                "champion": champion,
                "updatedAt": as_int(saved.get("updatedAt")),
            }
            return self._send_json(200, {"ok": True, "list": payload})
        if path == "/api/itogi/search":
            return self._send_json(200, _itogi_search_payload(parsed.query))
        if path == "/api/itogi/preview":
            return self._send_json(200, _itogi_preview_payload(parsed.query))
        if path == "/api/state":
            with STATE_LOCK:
                state = _read_state()
            return self._send_json(200, _public_state(state))
        if path == "/api/library":
            with STATE_LOCK:
                state = _read_state()
            return self._send_json(200, self._library_payload(state, parsed.query))
        if path == "/api/library/search":
            with STATE_LOCK:
                state = _read_state()
            return self._send_json(200, self._library_search_payload(state, parsed.query))
        if path == "/api/media/search":
            return self._send_json(200, _media_search_payload(parsed.query))
        if path == "/api/music/search":
            return self._send_json(200, _music_search_payload_v2(parsed.query))
        if path == "/api/music/artist":
            return self._send_json(200, _music_artist_payload(parsed.query))
        if path == "/api/music/recommendations":
            return self._send_json(200, _music_recommendations_payload(parsed.query))
        if path == "/api/music/stream":
            track_id = (parse_qs(parsed.query).get("id") or [""])[0]
            fs = _music_stream_file(track_id)
            if not fs:
                return self._send_json(404, {"ok": False, "error": "Превью недоступно"})
            return self._serve_music(fs)
        if path == "/api/music/full":
            params = parse_qs(parsed.query)
            artist = (params.get("artist") or [""])[0]
            title = (params.get("title") or [""])[0]
            found = _audius_full_track(artist, title)
            if not found:
                return self._send_json(200, {"ok": False})
            return self._send_json(200, {"ok": True, **found})
        if path == "/api/music/audius":
            track_id = (parse_qs(parsed.query).get("id") or [""])[0]
            url = _audius_stream_url(track_id)
            if not url:
                return self._send_json(404, {"ok": False, "error": "Полный трек недоступен"})
            return self._serve_remote_audio(url)
        if path == "/api/mashup/user-lists":
            params = parse_qs(parsed.query)
            login = _norm_login((params.get("login") or [""])[0])
            allow_suffix = (params.get("suffix") or [""])[0] == "1"
            _load_tierlists()
            if login:
                user = _find_user_by_login(login)
                if not user and allow_suffix and login.endswith("list") and len(login) > 4:
                    alt = login[:-4]
                    alt_user = _find_user_by_login(alt)
                    if alt_user:
                        login = alt
                        user = alt_user
                if not user:
                    return self._send_json(404, {"ok": False, "error": "Пользователь не найден"})
                public_view = True
            else:
                user = _session_user(self.headers)
                if not user:
                    return self._send_json(200, {"ok": True, "lists": []})
                public_view = False
            user_id = user.get("user_id")
            active_ids = _active_mashup_list_ids()
            user_lists = [
                v for v in _TIERLISTS.values()
                if v.get("creatorId") == user_id and (active_ids is None or str(v.get("id")) in active_ids)
            ]
            out = []
            for v in user_lists:
                data = v.get("data") if isinstance(v.get("data"), dict) else {}
                items = data.get("items") if isinstance(data.get("items"), dict) else {}
                entry = {
                    "id": v.get("id"),
                    "title": v.get("title"),
                    "creatorLogin": v.get("creatorLogin"),
                    "creatorName": v.get("creatorName"),
                    "creatorId": v.get("creatorId"),
                    "createdAt": v.get("createdAt"),
                    "updatedAt": v.get("updatedAt"),
                    "itemCount": len(items),
                }
                if not public_view:
                    entry["data"] = data
                out.append(entry)
            out.sort(key=lambda x: as_int(x.get("updatedAt", 0)), reverse=True)
            return self._send_json(200, {
                "ok": True,
                "login": _norm_login(user.get("login")),
                "userName": user.get("displayName") or user.get("login") or "",
                "avatar": user.get("avatar") or "",
                "lists": out,
            })
        if path == "/api/mashup/public-lists":
            _load_tierlists()
            active_ids = _active_mashup_list_ids()
            public_lists = []
            for v in _TIERLISTS.values():
                if active_ids is not None and str(v.get("id")) not in active_ids:
                    continue
                public_lists.append({
                    "id": v.get("id"),
                    "title": v.get("title"),
                    "creatorLogin": v.get("creatorLogin"),
                    "creatorName": v.get("creatorName"),
                    "creatorId": v.get("creatorId"),
                    "createdAt": v.get("createdAt"),
                    "updatedAt": v.get("updatedAt"),
                })
            public_lists.sort(key=lambda x: as_int(x.get("updatedAt", 0)), reverse=True)
            return self._send_json(200, {"ok": True, "lists": public_lists})
        if path == "/":
            self.path = "/index.html"
        wheel_user_page = re.match(r"^/wheel_beta_([^/]{1,64})/?$", path)
        if wheel_user_page and not path.endswith(".html"):
            self.path = "/wheel_history.html"
            return super().do_GET()
        mashup_user_page = re.match(r"^/mashup_beta_([^/]{1,64})/?$", path)
        if mashup_user_page and not path.endswith(".html"):
            self.path = "/mashup_lists.html"
            return super().do_GET()
        norm = posixpath.normpath(path)
        blocked = norm == "/data" or norm.startswith("/data/") or norm in ("/server.py",)
        if blocked:
            return self._send_json(404, {"ok": False, "error": "Not found"})
        media = self._media_file(path)
        if media:
            return self._serve_media(media)
        return super().do_GET()

    MEDIA_EXT = (".mp3", ".m4a", ".aac", ".ogg", ".oga", ".wav", ".flac", ".webm", ".mp4")

    def _media_file(self, path: str):
        if not path.lower().endswith(self.MEDIA_EXT):
            return None
        try:
            fs = self.translate_path(self.path)
        except Exception:
            return None
        return fs if os.path.isfile(fs) else None

    def _serve_media(self, fs: str, head_only: bool = False):
        try:
            st = os.stat(fs)
        except OSError:
            self.send_error(404, "File not found")
            return None
        size = st.st_size
        ctype = mimetypes.guess_type(fs)[0] or "application/octet-stream"
        start, end = 0, size - 1
        status = 200
        range_header = (self.headers.get("Range") or "").strip()
        if range_header and "," not in range_header:
            m = re.match(r"^bytes=(\d*)-(\d*)$", range_header)
            if m:
                first, last = m.group(1), m.group(2)
                if first:
                    start = int(first)
                    end = int(last) if last else size - 1
                elif last:
                    start = max(0, size - int(last))
                if start >= size or end < start:
                    self.send_response(416)
                    self.send_header("Content-Range", f"bytes */{size}")
                    self.send_header("Content-Length", "0")
                    self.end_headers()
                    return None
                end = min(end, size - 1)
                status = 206
        length = end - start + 1
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Length", str(length))
        if status == 206:
            self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
        self.send_header("Last-Modified", self.date_time_string(st.st_mtime))
        self.send_header("Cache-Control", "public, max-age=3600")
        self.end_headers()
        if head_only:
            return None
        try:
            with open(fs, "rb") as f:
                f.seek(start)
                remaining = length
                while remaining > 0:
                    chunk = f.read(min(65536, remaining))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    remaining -= len(chunk)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            pass
        return None

    def _serve_remote_audio(self, url: str, head_only: bool = False):
        headers = {"User-Agent": "Mozilla/5.0", "Accept": "*/*"}
        range_header = (self.headers.get("Range") or "").strip()
        if range_header:
            headers["Range"] = range_header
        resp = None
        try:
            req = urllib.request.Request(url, headers=headers)
            resp = urllib.request.urlopen(req, timeout=20)
            status = getattr(resp, "status", 200) or 200
            self.send_response(status)
            self.send_header("Content-Type", resp.headers.get("Content-Type") or "audio/mpeg")
            self.send_header("Accept-Ranges", resp.headers.get("Accept-Ranges") or "bytes")
            length = resp.headers.get("Content-Length")
            if length:
                self.send_header("Content-Length", length)
            content_range = resp.headers.get("Content-Range")
            if content_range:
                self.send_header("Content-Range", content_range)
            self.send_header("Cache-Control", "private, max-age=3600")
            self.end_headers()
            if head_only:
                return None
            while True:
                chunk = resp.read(65536)
                if not chunk:
                    break
                self.wfile.write(chunk)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            pass
        except Exception:
            try:
                self.send_error(502, "Full track unavailable")
            except Exception:
                pass
        finally:
            try:
                if resp is not None:
                    resp.close()
            except Exception:
                pass
        return None

    def _serve_music(self, fs: str, head_only: bool = False):
        try:
            st = os.stat(fs)
        except OSError:
            self.send_error(404, "File not found")
            return None
        size = st.st_size
        ctype = "audio/mpeg"
        start, end = 0, size - 1
        status = 200
        range_header = (self.headers.get("Range") or "").strip()
        if range_header and "," not in range_header:
            m = re.match(r"^bytes=(\d*)-(\d*)$", range_header)
            if m:
                first, last = m.group(1), m.group(2)
                if first:
                    start = int(first)
                    end = int(last) if last else size - 1
                elif last:
                    start = max(0, size - int(last))
                if start >= size or end < start:
                    self.send_response(416)
                    self.send_header("Content-Range", f"bytes */{size}")
                    self.send_header("Content-Length", "0")
                    self.send_header("Access-Control-Allow-Origin", "*")
                    self.end_headers()
                    return None
                end = min(end, size - 1)
                status = 206
        length = end - start + 1
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Length", str(length))
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Cross-Origin-Resource-Policy", "cross-origin")
        self.send_header("Cache-Control", "public, max-age=86400")
        if status == 206:
            self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
        self.end_headers()
        if head_only:
            return None
        try:
            with open(fs, "rb") as f:
                f.seek(start)
                remaining = length
                while remaining > 0:
                    chunk = f.read(min(65536, remaining))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    remaining -= len(chunk)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            pass
        return None

    def do_HEAD(self):
        parsed = urlparse(self.path)
        path = unquote(parsed.path)
        if path == "/api/music/stream":
            track_id = (parse_qs(parsed.query).get("id") or [""])[0]
            fs = _music_stream_file(track_id)
            if not fs:
                return self.send_error(404, "Preview not found")
            return self._serve_music(fs, head_only=True)
        media = self._media_file(path)
        if media:
            return self._serve_media(media, head_only=True)
        return super().do_HEAD()

    def _library_payload(self, state: dict, query: str) -> dict:
        try:
            params = parse_qs(query)
        except Exception:
            params = {}
        q = (params.get("q") or [""])[0]
        try:
            limit = int((params.get("limit") or [str(LIBRARY_SEARCH_LIMIT)])[0])
        except (TypeError, ValueError):
            limit = LIBRARY_SEARCH_LIMIT
        limit = max(1, limit)
        games = _library_games_list(state)
        if q and q.strip():
            ql = q.strip().lower()
            games = [g for g in games if ql in str(g.get("name") or "").lower()]
        lib = state.get("library") if isinstance(state, dict) else None
        return {"ok": True, "updatedAt": as_int(lib.get("updatedAt")) if isinstance(lib, dict) else 0, "games": games[:limit]}

    def _library_search_payload(self, state: dict, query: str) -> dict:
        global _STEAM_SEARCH_DOWN_UNTIL
        try:
            params = parse_qs(query)
        except Exception:
            params = {}
        q = (params.get("q") or [""])[0]
        try:
            limit = int((params.get("limit") or [str(LIBRARY_SEARCH_LIMIT)])[0])
        except (TypeError, ValueError):
            limit = LIBRARY_SEARCH_LIMIT
        limit = max(1, min(limit, 100))
        year = (params.get("year") or [""])[0]
        genre = (params.get("genre") or [""])[0]
        platform = (params.get("platform") or [""])[0]
        try:
            offset = max(0, int((params.get("offset") or ["0"])[0] or 0))
        except (TypeError, ValueError):
            offset = 0

        has_filters = bool(year or genre or platform)
        ql = q.strip().lower()

        # Сначала локальная библиотека: она доступна мгновенно и всегда.
        persisted = []
        for g in _library_games_list(state):
            release_date = g.get("releaseDate") or ""
            genres = g.get("genres") or []
            platforms = g.get("platforms") or []
            # У сохранённых игр метаданные могут быть пустыми: не скрываем их
            # из-за фильтра, который просто нечего проверять.
            if year and release_date and not _release_year(release_date) == str(year):
                continue
            if genre and genres and str(genre).lower() not in [str(x).lower() for x in genres if str(x).strip()]:
                continue
            if platform and platforms:
                pl_norm = _norm_platform_name(platform).lower()
                if pl_norm not in [_norm_platform_name(x).lower() for x in platforms if _norm_platform_name(x)]:
                    continue
            if str(g.get("type") or "game").lower() != "game":
                continue
            if ql and ql not in str(g.get("name") or "").lower():
                continue
            persisted.append(g)

        results = []
        # Внешний поиск (IGDB/Steam) ограничен по времени: сломанная сеть
        # не должна блокировать всю страницу. После таймаута отдыхаем 10 минут.
        if (ql or has_filters) and time.time() >= _STEAM_SEARCH_DOWN_UNTIL:
            def external_search():
                if _igdb_available():
                    igdb_page = _igdb_search(q, year=year, genre=genre, platform=platform, limit=max(1, limit), offset=offset)
                    if igdb_page:
                        return igdb_page
                base = _steam_search(q, max(limit * 2, 40), include_featured=not has_filters)
                enriched = _steam_appdetails([g.get("steamAppId") for g in base])
                found = []
                for g in base:
                    det = enriched.get(g.get("steamAppId")) or {}
                    release_date = det.get("releaseDate") or g.get("releaseDate") or ""
                    genres = det.get("genres") or g.get("genres") or []
                    platforms = det.get("platforms") or g.get("platforms") or []
                    if year and not _release_year(release_date) == str(year):
                        continue
                    if genre and str(genre).lower() not in [str(x).lower() for x in genres if str(x).strip()]:
                        continue
                    if platform:
                        pl_norm = _norm_platform_name(platform).lower()
                        pl_list = [_norm_platform_name(x).lower() for x in platforms if _norm_platform_name(x)]
                        if pl_norm not in pl_list:
                            continue
                    gtype = str(det.get("type") or g.get("type") or "game").lower()
                    if gtype != "game":
                        continue
                    found.append({
                        "id": g.get("id") or ("game_" + str(g.get("steamAppId") or "")),
                        "name": det.get("name") or g.get("name") or "",
                        "steamAppId": str(g.get("steamAppId") or ""),
                        "cover": g.get("cover") or "",
                        "releaseDate": release_date,
                        "genres": genres,
                        "platforms": platforms,
                        "source": "steam",
                        "type": "game",
                    })
                return found

            try:
                results = _EXT_SEARCH_POOL.submit(external_search).result(timeout=2.5) or []
            except concurrent.futures.TimeoutError:
                _STEAM_SEARCH_DOWN_UNTIL = time.time() + 600
                results = []
            except Exception:
                _STEAM_SEARCH_DOWN_UNTIL = time.time() + 300
                results = []

        seen = set()
        merged = []
        for g in persisted + results:
            key = str(g.get("steamAppId") or g.get("id") or "")
            if key in seen:
                continue
            seen.add(key)
            merged.append(g)
        if ql:
            merged = [g for g in merged if ql in str(g.get("name") or "").lower()]
        total = len(merged)
        page = merged[offset:offset + max(1, limit)]
        has_more = offset + len(page) < total
        return {"ok": True, "games": page, "query": q, "total": total, "hasMore": has_more}

    def do_PATCH(self):
        parsed = urlparse(self.path)
        path = unquote(parsed.path)
        if path.startswith("/api/auth/"):
            r = _handle_auth(self, path, "PATCH")
            if r is not None:
                status, payload, token = r
                return _send_auth(self, status, payload, token)
        return self._send_json(404, {"ok": False, "error": "Not found"})

    def do_POST(self):
        parsed = urlparse(self.path)
        path = unquote(parsed.path)
        ensure_storage()

        if path.startswith("/api/auth/"):
            r = _handle_auth(self, path, "POST")
            if r is not None:
                status, payload, token = r
                return _send_auth(self, status, payload, token)

        if path == "/api/presence":
            r = _handle_auth(self, path, "POST")
            if r is not None:
                status, payload, token = r
                return _send_auth(self, status, payload, token)

        if path == "/api/admin/role":
            status, payload = _handle_admin_role(self)
            return self._send_json(status, payload)

        if path.startswith("/api/friends/"):
            status, payload = _handle_friend_action(self, path.rsplit("/", 1)[-1])
            return self._send_json(status, payload)

        if path == "/api/itogi/register-2026":
            status, payload = _handle_itogi_register(self)
            return self._send_json(status, payload)

        if path == "/api/itogi/vote":
            status, payload = _handle_itogi_vote(self)
            return self._send_json(status, payload)

        if path == "/api/itogi/show":
            status, payload = _handle_itogi_show(self)
            return self._send_json(status, payload)

        if path == "/api/itogi/admin":
            status, payload = _handle_itogi_admin(self)
            return self._send_json(status, payload)

        if path == "/api/wheel/list":
            u = _session_user(self.headers)
            if not u:
                return self._send_json(401, {"ok": False, "error": "Не авторизован"})
            body = _read_json_body(self)
            items = _wheel_clean_items(body.get("items"))
            original = _wheel_clean_items(body.get("originalItems")) or list(items)
            champion = _wheel_clean_item(body.get("champion")) if isinstance(body.get("champion"), dict) else None
            entry = {
                "items": items,
                "originalItems": original,
                "mode": _wheel_clean_mode(body.get("mode")),
                "duration": _wheel_clean_duration(body.get("duration")),
                "champion": champion,
                "updatedAt": now_ms(),
            }
            try:
                with WHEEL_LIST_LOCK:
                    lists = _wheel_read_lists()
                    lists[str(u.get("user_id") or "")] = entry
                    _wheel_write_lists(lists)
            except Exception as e:
                return self._send_json(500, {"ok": False, "error": f"Не удалось сохранить список: {e}"})
            return self._send_json(200, {"ok": True, "list": entry})

        if path == "/api/wheel/spin":
            u = _session_user(self.headers)
            if not u:
                return self._send_json(401, {"ok": False, "error": "Не авторизован"})
            body = _read_json_body(self)
            winner = _wheel_clean_item(body.get("winner"))
            if not winner:
                return self._send_json(400, {"ok": False, "error": "winner required"})
            prev_raw = body.get("prev") if isinstance(body.get("prev"), list) else []
            prev = [x for x in (_wheel_clean_item(p) for p in prev_raw[:2]) if x]
            random_source = str(body.get("randomSource") or "").strip()
            if random_source not in ("random.org", "local"):
                random_source = ""
            mode = _wheel_clean_mode(body.get("mode"))
            count = max(1, min(as_int(body.get("count")) or 1, WHEEL_MAX_ITEMS))
            if mode == "elimination":
                remaining = max(0, count - 1)
                is_final = count <= 2
            else:
                remaining = count
                is_final = True
            entry = {
                "id": uuid.uuid4().hex[:12],
                "at": now_ms(),
                "user": _norm_login(u.get("login")),
                "userName": u.get("displayName") or u.get("login") or "",
                "winner": winner,
                "prev": prev,
                "index": max(0, min(as_int(body.get("index")), WHEEL_MAX_ITEMS)),
                "count": count,
                "mode": mode,
                "remaining": remaining,
                "final": is_final,
                "duration": _wheel_clean_duration(body.get("duration")),
                "randomSource": random_source,
            }
            achievements = []
            spins = as_int(u.get("wheelSpins"))
            try:
                with USERS_LOCK:
                    users = _read_users()
                    for i, cur in enumerate(users):
                        if cur.get("user_id") == u.get("user_id"):
                            if is_final:
                                spins = as_int(cur.get("wheelSpins")) + 1
                                cur["wheelSpins"] = spins
                            else:
                                spins = as_int(cur.get("wheelSpins"))
                            ach = _as_str_list(cur.get("achievements"))
                            changed = False
                            for aid, need in WHEEL_ACHIEVEMENTS:
                                if spins >= need and aid not in ach:
                                    ach.append(aid)
                                    achievements.append(aid)
                                    changed = True
                            if changed:
                                cur["achievements"] = ach
                            users[i] = cur
                            _write_users(users)
                            break
            except Exception as e:
                return self._send_json(500, {"ok": False, "error": f"Не удалось обновить профиль: {e}"})
            try:
                with WHEEL_HISTORY_LOCK:
                    spins_list = _wheel_read_history()
                    spins_list.insert(0, entry)
                    _wheel_write_history(spins_list)
            except Exception as e:
                return self._send_json(500, {"ok": False, "error": f"Не удалось сохранить историю: {e}"})
            return self._send_json(200, {"ok": True, "spin": entry, "wheelSpins": spins, "final": is_final, "achievements": achievements})

        if path == "/api/state":
            try:
                data = json.loads(self._read_body().decode("utf-8") or "{}")
                if not isinstance(data, dict):
                    return self._send_json(400, {"ok": False, "error": "Expected JSON object"})
                with STATE_LOCK:
                    current = _read_state()
                    touched = _merge_state(current, data)
                    _write_state(current)
                return self._send_json(200, {
                    "ok": True,
                    "protocol": PROTOCOL,
                    "updatedAt": current["updatedAt"],
                    "sections": touched,
                    "mashup": current.get("mashup"),
                })
            except Exception as e:
                return self._send_json(400, {"ok": False, "error": str(e)})

        if path == "/api/library/add":
            try:
                payload = json.loads(self._read_body().decode("utf-8") or "{}")
                if not isinstance(payload, dict):
                    return self._send_json(400, {"ok": False, "error": "Expected JSON object"})
                name = str(payload.get("name") or "").strip()
                steam_app_id = str(payload.get("steamAppId") or "").strip()
                game_id = str(payload.get("id") or payload.get("gameId") or "").strip()
                if not name and not steam_app_id and not game_id:
                    return self._send_json(400, {"ok": False, "error": "name required"})
                stamp = now_ms()
                key = steam_app_id or game_id or _slugify_game(name)
                game = {
                    "id": game_id or ("game_" + key),
                    "name": name or key,
                    "steamAppId": steam_app_id,
                    "cover": str(payload.get("cover") or payload.get("image") or ""),
                    "releaseDate": str(payload.get("releaseDate") or ""),
                    "genres": payload.get("genres") if isinstance(payload.get("genres"), list) else [],
                    "platforms": payload.get("platforms") if isinstance(payload.get("platforms"), list) else [],
                    "source": str(payload.get("source") or "user"),
                    "addedBy": str(payload.get("addedBy") or "user"),
                    "addedAt": stamp,
                    "u": stamp,
                    "d": 0,
                }
                with STATE_LOCK:
                    current = _read_state()
                    touched = _library_merge(current, {"library": {"games": [game]}})
                    _write_state(current)
                return self._send_json(200, {"ok": True, "touched": touched, "library": current.get("library"), "game": game})
            except Exception as e:
                return self._send_json(400, {"ok": False, "error": str(e)})

        if path == "/api/library/remove":
            try:
                payload = json.loads(self._read_body().decode("utf-8") or "{}")
                if not isinstance(payload, dict):
                    return self._send_json(400, {"ok": False, "error": "Expected JSON object"})
                stamp = now_ms()
                key = str(payload.get("steamAppId") or payload.get("id") or "").strip()
                name = str(payload.get("name") or "").strip()
                if not key and not name:
                    return self._send_json(400, {"ok": False, "error": "id required"})
                keys_to_remove = set()
                if key:
                    keys_to_remove.add(key)
                if name:
                    keys_to_remove.add(_slugify_game(name))
                with STATE_LOCK:
                    current = _read_state()
                    lib = current.get("library") if isinstance(current.get("library"), dict) else {}
                    games = [g for g in (lib.get("games") or []) if isinstance(g, dict)]
                    kept = []
                    for g in games:
                        k = str(g.get("steamAppId") or g.get("id") or _slugify_game(str(g.get("name") or "")))
                        match = k in keys_to_remove or str(g.get("id")) in keys_to_remove or str(g.get("steamAppId")) in keys_to_remove
                        if match:
                            marked = dict(g); marked["d"] = stamp; marked["u"] = as_int(g.get("u")); kept.append(marked)
                        else:
                            kept.append(g)
                    # rebuild library applying tombstones (d>u filters out)
                    current["library"] = {"updatedAt": stamp, "games": kept}
                    _library_merge(current, {"library": {"games": []}})
                    _write_state(current)
                return self._send_json(200, {"ok": True, "library": current.get("library")})
            except Exception as e:
                return self._send_json(400, {"ok": False, "error": str(e)})

        if path == "/api/media/fetch-image":
            try:
                if not _session_user(self.headers):
                    return self._send_json(401, {"ok": False, "error": "Не авторизован"})
                payload = json.loads(self._read_body().decode("utf-8") or "{}")
                url = str(payload.get("url") or "").strip()
                if not re.match(r"^https?://[^\s]+$", url) or len(url) > 1200:
                    return self._send_json(400, {"ok": False, "error": "Нужна ссылка http(s)"})
                host = (urlparse(url).hostname or "").lower()
                if host in ("localhost", "127.0.0.1", "0.0.0.0", "::1") or host.endswith(".local"):
                    return self._send_json(400, {"ok": False, "error": "Локальные адреса запрещены"})
                req = urllib.request.Request(url, headers={
                    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) MashupProfile/1.0",
                    "Accept": "image/png,image/gif,image/webp,image/jpeg,image/*",
                })
                with urllib.request.urlopen(req, timeout=15) as resp:
                    ctype = (resp.headers.get("Content-Type") or "").split(";")[0].strip().lower()
                    blob = resp.read(8 * 1024 * 1024 + 1)
                if len(blob) > 8 * 1024 * 1024:
                    return self._send_json(400, {"ok": False, "error": "Картинка больше 8 МБ"})
                if not blob:
                    return self._send_json(400, {"ok": False, "error": "Пустой файл"})
                ext_map = {
                    "image/png": ".png", "image/gif": ".gif",
                    "image/webp": ".webp", "image/jpeg": ".jpg", "image/jpg": ".jpg",
                }
                ext = ext_map.get(ctype)
                if not ext:
                    head = blob[:16]
                    if head.startswith(b"\x89PNG"):
                        ext = ".png"
                    elif head.startswith(b"GIF8"):
                        ext = ".gif"
                    elif head.startswith(b"RIFF") and b"WEBP" in blob[:16]:
                        ext = ".webp"
                    elif head.startswith(b"\xff\xd8"):
                        ext = ".jpg"
                    else:
                        return self._send_json(400, {"ok": False, "error": "Это не PNG/GIF/JPEG/WebP"})
                saved_name = f"{now_ms()}_{uuid.uuid4().hex[:8]}{ext}"
                (UPLOADS_DIR / saved_name).write_bytes(blob)
                return self._send_json(200, {"ok": True, "url": f"/uploads/{saved_name}"})
            except Exception as e:
                return self._send_json(400, {"ok": False, "error": f"Не удалось загрузить картинку: {e}"})

        if path == "/api/upload":
            try:
                payload = json.loads(self._read_body().decode("utf-8") or "{}")
                filename = str(payload.get("filename") or "image.png")
                b64 = str(payload.get("dataBase64") or "")
                if "," in b64 and b64.lstrip().startswith("data:"):
                    b64 = b64.split(",", 1)[1]
                ext = Path(filename).suffix.lower() or ".png"
                if ext not in ALLOWED_EXT:
                    ext = ".png"
                img_bytes = base64.b64decode(b64, validate=False)
                if not img_bytes:
                    return self._send_json(400, {"ok": False, "error": "Empty file"})
                saved_name = f"{now_ms()}_{uuid.uuid4().hex[:8]}{ext}"
                (UPLOADS_DIR / saved_name).write_bytes(img_bytes)
                return self._send_json(200, {"ok": True, "url": f"/uploads/{saved_name}"})
            except Exception as e:
                return self._send_json(400, {"ok": False, "error": str(e)})

        if path == "/api/mashup/save-list":
            u = _session_user(self.headers)
            if not u:
                return self._send_json(401, {"ok": False, "error": "Не авторизован"})
            try:
                payload = json.loads(self._read_body().decode("utf-8") or "{}")
                if not isinstance(payload, dict):
                    return self._send_json(400, {"ok": False, "error": "Expected JSON object"})
                list_data = payload.get("list")
                if not list_data or not isinstance(list_data, dict):
                    return self._send_json(400, {"ok": False, "error": "list data required"})
                stamp = now_ms()
                list_id = str(list_data.get("id") or "list_" + str(stamp))
                entry = {
                    "id": list_id,
                    "title": str(list_data.get("title") or "Тир-лист"),
                    "creatorId": u.get("user_id"),
                    "creatorLogin": u.get("login"),
                    "creatorName": u.get("displayName") or u.get("login"),
                    "createdAt": list_data.get("createdAt") or stamp,
                    "updatedAt": stamp,
                    "data": list_data,
                }
                with TIERLISTS_LOCK:
                    _load_tierlists()
                    _TIERLISTS[list_id] = entry
                    _save_tierlists_locked()
                return self._send_json(200, {"ok": True, "id": list_id, "list": entry})
            except Exception as e:
                return self._send_json(400, {"ok": False, "error": str(e)})

        return self._send_json(404, {"ok": False, "error": "Not found"})


if __name__ == "__main__":
    ensure_storage()
    threading.Thread(target=_achievement_worker, daemon=True).start()
    server = ThreadingHTTPServer(("127.0.0.1", PORT), SiteHandler)
    print(f"Python server running at http://127.0.0.1:{PORT}")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped.")
