/* MashApp shared UI: акцент, фон, вкладка «Активность» и общая шапка. */
(function () {
  'use strict';

  var root = document.documentElement;
  var path = (location.pathname.split('/').pop() || 'index.html').replace(/\.html$/i, '');
  var page = path === '' || path === 'index' ? 'index' : path;
  root.setAttribute('data-mash-page', page);

  /* ---------- accent from the main site ---------- */
  try {
    var saved = localStorage.getItem('mashapp_accent') || '';
    if (/^#[0-9a-fA-F]{6}$/.test(saved)) {
      var r = parseInt(saved.slice(1, 3), 16);
      var g = parseInt(saved.slice(3, 5), 16);
      var b = parseInt(saved.slice(5, 7), 16);
      root.style.setProperty('--mash-accent', saved);
      root.style.setProperty('--mash-accent-rgb', r + ',' + g + ',' + b);
      root.style.setProperty('--mash-accent-hover', 'rgb(' + Math.round(r * 0.82) + ',' + Math.round(g * 0.82) + ',' + Math.round(b * 0.82) + ')');
      root.style.setProperty('--accent', saved);
      root.style.setProperty('--accent-rgb', r + ',' + g + ',' + b);
    }
  } catch (e) { /* localStorage недоступен */ }

  /* ---------- ambient background ---------- */
  if (!document.getElementById('mashAmbient')) {
    var ambient = document.createElement('div');
    ambient.id = 'mashAmbient';
    ambient.setAttribute('aria-hidden', 'true');
    document.body.insertBefore(ambient, document.body.firstChild);
  }

  /* ---------- activity tab ---------- */
  var PAGE_LABELS = {
    'index.html': 'главная',
    'authorize.html': 'профиль',
    'player.html': 'плеер',
    'itogi_beta.html': 'итоги года',
    'mashup_beta.html': 'тир-листы',
    'mashup_lists.html': 'списки',
    'wheel_beta.html': 'колесо',
    'wheel_history.html': 'история колеса',
    'updates_beta.html': 'обновления'
  };
  var widget = null;
  var btn = null;
  var pop = null;
  var presence = [];
  var selfLogin = '';
  var heartbeatTimer = 0;
  var lastActive = Date.now();
  var TAB_KEY = 'mashapp_presence_tabs_v1';
  var TAB_ID = 'tab_' + Math.random().toString(36).slice(2) + Date.now().toString(36);
  var TAB_TTL = 120 * 1000;

  function readTabs() {
    try {
      var raw = localStorage.getItem(TAB_KEY) || '{}';
      var map = JSON.parse(raw);
      return map && typeof map === 'object' ? map : {};
    } catch (e) { return {}; }
  }

  function writeTabs(map) {
    try { localStorage.setItem(TAB_KEY, JSON.stringify(map)); } catch (e) {}
  }

  function pruneTabs(map) {
    var now = Date.now();
    Object.keys(map).forEach(function (id) {
      if (!map[id] || now - Number(map[id]) > TAB_TTL) delete map[id];
    });
    return map;
  }

  function registerTab() {
    var map = pruneTabs(readTabs());
    map[TAB_ID] = Date.now();
    writeTabs(map);
  }

  function unregisterTab() {
    var map = pruneTabs(readTabs());
    delete map[TAB_ID];
    writeTabs(map);
    return Object.keys(map).length === 0;
  }

  function leavePresence() {
    try {
      var body = JSON.stringify({ leave: true, page: pageFile() });
      if (navigator.sendBeacon) {
        navigator.sendBeacon('/api/presence', new Blob([body], { type: 'application/json' }));
      } else {
        fetch('/api/presence', {
          method: 'POST',
          credentials: 'same-origin',
          headers: { 'Content-Type': 'application/json' },
          body: body,
          keepalive: true
        });
      }
    } catch (e) {}
  }

  function markActive() { lastActive = Date.now(); }

  ['pointerdown', 'keydown', 'mousemove', 'touchstart', 'wheel', 'focus'].forEach(function (evt) {
    window.addEventListener(evt, markActive, { passive: true });
  });
  document.addEventListener('visibilitychange', function () {
    if (document.visibilityState === 'visible') markActive();
  });

  var PEOPLE_SVG = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="9" cy="8" r="3.2"/><path d="M2.5 20a6.5 6.5 0 0 1 13 0"/><circle cx="18" cy="9" r="2.4"/><path d="M15.5 14.2a5.5 5.5 0 0 1 6 5.8"/></svg>';

  function initials(name) {
    var clean = String(name || '?').replace(/[^0-9a-zA-Zа-яА-ЯёЁ ]/g, ' ').trim();
    var parts = clean.split(/\s+/).filter(Boolean);
    if (!parts.length) return '?';
    if (parts.length === 1) return parts[0].slice(0, 1).toUpperCase();
    return (parts[0][0] + parts[1][0]).toUpperCase();
  }

  function pageLabel(file) {
    var name = String(file || '').split('/').pop();
    return PAGE_LABELS[name] || (name ? name.replace(/\.html$/i, '') : 'MashApp');
  }

  function row(name, state, status, login, isSelf) {
    var cls = status === 'online' ? ' is-on' : (status === 'inactive' ? ' is-idle' : '');
    var tag = login && !isSelf ? 'a' : 'div';
    var href = tag === 'a' ? ' href="authorize.html?user=' + encodeURIComponent(String(login).toLowerCase()) + '"' : '';
    return '<' + tag + ' class="mash-activity__row' + cls + '"' + href + '>' +
      '<span class="mash-activity__avatar">' + initials(name) + '</span>' +
      '<span class="mash-activity__who"><span class="mash-activity__name">' + name + '</span>' +
      '<span class="mash-activity__state">' + state + '</span></span>' +
      '</' + tag + '>';
  }

  function paint() {
    if (!pop) return;
    var seen = {};
    var rows = [];
    presence.forEach(function (u) {
      var login = String(u.login || '').toLowerCase();
      if (!login || seen[login]) return;
      seen[login] = true;
      var isSelf = login === String(selfLogin || '').toLowerCase();
      var idle = u.status === 'inactive';
      rows.push(row(
        u.displayName || u.login || 'Участник',
        (idle ? 'неактивен' : 'онлайн') + ' · ' + pageLabel(u.page) + (isSelf ? ' · это ты' : ''),
        idle ? 'inactive' : 'online',
        login,
        isSelf
      ));
    });
    if (!rows.length) {
      rows.push('<div class="mash-activity__empty">Пока никого нет на сайте</div>');
    }
    var body = pop.querySelector('.mash-activity__rows');
    if (body) body.innerHTML = rows.join('');
  }

  function pageFile() {
    return location.pathname.split('/').pop() || 'index.html';
  }

  function heartbeat() {
    registerTab();
    try {
      fetch('/api/presence', {
        method: 'POST',
        credentials: 'same-origin',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ page: pageFile(), idleMs: Math.max(0, Date.now() - lastActive) })
      })
        .then(function (res) { return res.ok ? res.json() : null; })
        .then(function (data) {
          if (!data || !data.ok) return;
          presence = Array.isArray(data.users) ? data.users : [];
          selfLogin = String(data.self || '');
          paint();
        })
        .catch(function () {});
    } catch (e) {}
  }

  function startHeartbeat() {
    heartbeat();
    if (heartbeatTimer) return;
    heartbeatTimer = setInterval(heartbeat, 25000);
    document.addEventListener('visibilitychange', function () {
      if (document.visibilityState === 'visible') {
        markActive();
        heartbeat();
      }
    });
    window.addEventListener('pagehide', function () {
      if (unregisterTab()) leavePresence();
    });
  }

  function close() {
    if (!pop || !widget) return;
    pop.hidden = true;
    widget.classList.remove('is-open');
    if (btn) btn.setAttribute('aria-expanded', 'false');
  }

  function open() {
    if (!pop || !widget) return;
    pop.hidden = false;
    widget.classList.add('is-open');
    if (btn) btn.setAttribute('aria-expanded', 'true');
    heartbeat();
    paint();
  }

  function injectChrome() {
    var topbar = document.querySelector('header.topbar') || document.querySelector('.topbar') || document.querySelector('header');
    if (!topbar || topbar.querySelector('.traffic')) return topbar;
    var traffic = document.createElement('div');
    traffic.className = 'traffic';
    traffic.setAttribute('aria-hidden', 'true');
    traffic.innerHTML = '<i></i><i></i><i></i>';
    var host = topbar.querySelector('.topbar-inner') || topbar.firstElementChild || topbar;
    host.insertBefore(traffic, host.firstChild);
    return topbar;
  }

  function mount() {
    if (document.getElementById('mashActivity')) return;
    var topbar = injectChrome();
    var actions = document.querySelector('.topbar-actions') ||
      document.querySelector('.topbar-inner') ||
      document.querySelector('.topbar > div') ||
      topbar ||
      document.querySelector('.topbar');
    var float = false;
    if (!actions) {
      actions = document.body;
      float = true;
    }

    widget = document.createElement('div');
    widget.className = 'mash-activity' + (float ? ' mash-activity--float' : '');
    widget.id = 'mashActivity';
    widget.innerHTML =
      '<button class="mash-activity__btn" id="mashActivityBtn" type="button" aria-haspopup="dialog" aria-expanded="false" aria-controls="mashActivityPop">' +
        PEOPLE_SVG + '<span>Активность</span><span class="mash-activity__dot" aria-hidden="true"></span>' +
      '</button>' +
      '<div class="mash-activity__pop" id="mashActivityPop" role="dialog" aria-label="Активность" hidden>' +
        '<div class="mash-activity__head">' +
          '<div><span class="mash-activity__kicker">MashApp · live</span><h4>Активность</h4></div>' +
          '<button class="mash-activity__close" type="button" aria-label="Закрыть">✕</button>' +
        '</div>' +
        '<p class="mash-activity__hint">Кто из компании сейчас в сети и на какой странице MashApp.</p>' +
        '<div class="mash-activity__rows"></div>' +
        '<a class="mash-activity__all" href="authorize.html">Открыть профиль →</a>' +
      '</div>';
    actions.appendChild(widget);

    btn = widget.querySelector('#mashActivityBtn');
    pop = widget.querySelector('#mashActivityPop');
    btn.addEventListener('click', function (e) {
      e.stopPropagation();
      if (pop.hidden) open(); else close();
    });
    widget.querySelector('.mash-activity__close').addEventListener('click', close);
    pop.addEventListener('click', function (e) { e.stopPropagation(); });
    document.addEventListener('click', function () { close(); });
    document.addEventListener('keydown', function (e) {
      if (e.key === 'Escape') close();
    });
    paint();
    startHeartbeat();
  }

  window.MashUI = {
    openActivity: open,
    closeActivity: close,
    page: page
  };

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', mount);
  } else {
    mount();
  }
})();
