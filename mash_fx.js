/* MashApp holiday effects.
   Общий слой для всех вкладок. Эффекты показываются только в праздничные
   окна (примерно 30 дней до конца праздника), без переключателей. */
(function () {
  'use strict';

  var DAY = 86400000;

  // end: последний день праздника. Окно = [end - 31 день, end].
  // priority решает, что показать, если окна пересекаются.
  var HOLIDAYS = [
    { id: 'newyear',   title: 'Новый год',              end: [1, 9],  priority: 100, kind: 'snow' },
    { id: 'halloween', title: 'Хэллоуин',               end: [11, 1], priority: 90,  kind: 'halloween' },
    { id: 'valentine', title: 'День святого Валентина', end: [2, 15], priority: 80,  kind: 'hearts' },
    { id: 'women',     title: '8 Марта',                end: [3, 9],  priority: 70,  kind: 'flowers' },
    { id: 'defender',  title: '23 Февраля',             end: [2, 24], priority: 65,  kind: 'stars' },
    { id: 'spring',    title: '1 Мая',                  end: [5, 2],  priority: 64,  kind: 'petals' },
    { id: 'victory',   title: '9 Мая',                  end: [5, 10], priority: 60,  kind: 'fireworks' },
    { id: 'russia',    title: '12 Июня',                end: [6, 13], priority: 50,  kind: 'fireworks' },
    { id: 'unity',     title: '4 Ноября',               end: [11, 5], priority: 45,  kind: 'leaves' }
  ];

  var KINDS = {
    snow:      { chars: null, colors: ['#ffffff'], min: 1.4, max: 4.6, speed: [0.35, 1.05], sway: [0.25, 0.7] },
    hearts:    { chars: ['❤', '💖', '💕', '💗'], colors: ['#ff5c8a', '#ff8fb3', '#ff2d6f'], min: 12, max: 24, speed: [0.4, 1.0], sway: [0.5, 1.2] },
    halloween: { chars: ['🎃', '👻', '🦇', '🕷️'], colors: ['#ffa94d'], min: 14, max: 26, speed: [0.35, 0.9], sway: [0.6, 1.4] },
    flowers:   { chars: ['🌷', '🌸', '💐', '🌺'], colors: ['#ff8fbf'], min: 12, max: 22, speed: [0.35, 0.9], sway: [0.4, 1.0] },
    leaves:    { chars: ['🍂', '🍁', '🍃'], colors: ['#e8a35c'], min: 12, max: 22, speed: [0.35, 0.9], sway: [0.6, 1.4] },
    stars:     { chars: ['★', '✦'], colors: ['#ffd76a', '#ffffff', '#8fb3ff'], min: 7, max: 15, speed: [0.25, 0.7], sway: [0.3, 0.8] },
    petals:    { chars: ['🌸', '🌺', '🍃', '🌼'], colors: ['#ffb3d1'], min: 10, max: 20, speed: [0.35, 0.9], sway: [0.5, 1.1] }
  };

  function pad2(n) { return (n < 10 ? '0' : '') + n; }

  function holidayEnd(h, year) {
    return new Date(year, h.end[0] - 1, h.end[1], 23, 59, 59, 999);
  }

  function findHoliday(date) {
    var best = null;
    var bestEnd = 0;
    for (var i = 0; i < HOLIDAYS.length; i++) {
      var h = HOLIDAYS[i];
      for (var y = date.getFullYear() - 1; y <= date.getFullYear() + 1; y++) {
        var end = holidayEnd(h, y);
        var start = new Date(end.getTime() - 31 * DAY);
        start.setHours(0, 0, 0, 0);
        if (date < start || date > end) continue;
        // Если окна пересекаются, показываем праздник, который закончится раньше.
        if (!best || end.getTime() < bestEnd || (end.getTime() === bestEnd && h.priority > best.priority)) {
          best = h;
          bestEnd = end.getTime();
        }
      }
    }
    return best;
  }

  var override = '';
  try { override = new URLSearchParams(location.search).get('fx') || ''; } catch (e) {}
  var holiday = null;
  if (override) {
    for (var i = 0; i < HOLIDAYS.length; i++) {
      if (HOLIDAYS[i].id === override) holiday = HOLIDAYS[i];
    }
  }
  // Неизвестное значение ?fx= не отключает эффект: берём праздник по дате.
  if (!holiday) holiday = findHoliday(new Date());

  window.MashFX = {
    holiday: holiday ? holiday.id : null,
    title: holiday ? holiday.title : '',
    holidayFor: function (date) {
      var h = findHoliday(date instanceof Date ? date : new Date(date));
      return h ? h.id : null;
    }
  };
  if (!holiday) return;

  function ready(fn) {
    if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', fn);
    else fn();
  }

  ready(function () {
    if (document.getElementById('mashHolidayFx')) return;
    var canvas = document.createElement('canvas');
    canvas.id = 'mashHolidayFx';
    canvas.setAttribute('aria-hidden', 'true');
    // Эффекты живут на фоне: под контентом, но над фоном страницы.
    canvas.style.cssText = 'position:fixed;inset:0;width:100%;height:100%;pointer-events:none;z-index:0;';
    document.body.insertBefore(canvas, document.body.firstChild);
    var ctx = canvas.getContext('2d');
    if (!ctx) return;

    function liftContent() {
      Array.prototype.forEach.call(document.body.children, function (el) {
        if (el === canvas) return;
        if (/^(SCRIPT|STYLE|LINK|META|NOSCRIPT|TEMPLATE)$/.test(el.tagName)) return;
        var pos = window.getComputedStyle(el).position;
        if (pos === 'static') {
          el.style.position = 'relative';
          el.style.zIndex = '1';
        }
      });
    }
    liftContent();
    setTimeout(liftContent, 900);
    if (window.MutationObserver) {
      new MutationObserver(liftContent).observe(document.body, { childList: true });
    }

    var reduced = !!(window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches);
    var W = 0, H = 0, DPR = 1;
    var running = false, raf = 0, lastTs = 0;
    var particles = [];
    var conf = KINDS[holiday.kind] || KINDS.snow;
    var fireworks = holiday.kind === 'fireworks';
    var rockets = [], sparks = [], lastLaunch = 0;
    var fwColors = holiday.id === 'russia'
      ? ['#ffffff', '#5b8dff', '#ff5b6e']
      : ['#ffb347', '#ffd76a', '#ffffff', '#ff7a3d'];

    function resize() {
      W = window.innerWidth;
      H = window.innerHeight;
      DPR = Math.min(window.devicePixelRatio || 1, 2);
      canvas.width = Math.round(W * DPR);
      canvas.height = Math.round(H * DPR);
      ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
    }

    function rand(a, b) { return a + Math.random() * (b - a); }
    function pick(list) { return list[Math.floor(Math.random() * list.length)]; }

    function spawn(initial) {
      var chars = conf.chars;
      var p = {
        x: Math.random() * W,
        y: initial ? Math.random() * H : -30,
        size: rand(conf.min, conf.max),
        speed: rand(conf.speed[0], conf.speed[1]),
        sway: rand(conf.sway[0], conf.sway[1]),
        phase: Math.random() * Math.PI * 2,
        swaySpeed: rand(0.006, 0.02),
        rot: Math.random() * Math.PI * 2,
        rotSpeed: rand(-0.02, 0.02),
        alpha: rand(0.35, 0.9),
        color: pick(conf.colors),
        char: chars ? pick(chars) : ''
      };
      return p;
    }

    function reset(p) {
      p.x = Math.random() * W;
      p.y = -30;
      p.size = rand(conf.min, conf.max);
      p.speed = rand(conf.speed[0], conf.speed[1]);
      p.sway = rand(conf.sway[0], conf.sway[1]);
      p.alpha = rand(0.35, 0.9);
      if (conf.chars) p.char = pick(conf.chars);
      p.color = pick(conf.colors);
    }

    function drawSnow(p) {
      ctx.save();
      ctx.globalAlpha = p.alpha;
      ctx.fillStyle = '#ffffff';
      ctx.shadowColor = 'rgba(255,255,255,.7)';
      ctx.shadowBlur = p.size > 3 ? 5 : 2;
      ctx.beginPath();
      ctx.arc(p.x, p.y, p.size, 0, Math.PI * 2);
      ctx.fill();
      if (p.size > 3.2) {
        ctx.strokeStyle = 'rgba(255,255,255,.85)';
        ctx.lineWidth = Math.max(0.8, p.size * 0.14);
        ctx.translate(p.x, p.y);
        for (var i = 0; i < 3; i++) {
          ctx.rotate(Math.PI / 3);
          ctx.beginPath();
          ctx.moveTo(-p.size * 0.9, 0);
          ctx.lineTo(p.size * 0.9, 0);
          ctx.stroke();
        }
      }
      ctx.restore();
    }

    function drawChar(p) {
      ctx.save();
      ctx.globalAlpha = p.alpha;
      ctx.translate(p.x, p.y);
      ctx.rotate(p.rot);
      ctx.font = p.size + 'px "Segoe UI Emoji", "Apple Color Emoji", serif';
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.fillStyle = p.color;
      ctx.fillText(p.char, 0, 0);
      ctx.restore();
    }

    function update(p, dt) {
      p.phase += p.swaySpeed * dt;
      p.y += p.speed * dt;
      p.x += Math.sin(p.phase) * p.sway * dt + 0.08 * dt;
      p.rot += p.rotSpeed * dt;
      if (p.y > H + 40 || p.x < -60 || p.x > W + 60) reset(p);
    }

    function launchRocket() {
      rockets.push({
        x: rand(W * 0.15, W * 0.85),
        y: H + 8,
        vy: rand(-7.5, -4.8),
        target: rand(H * 0.12, H * 0.45),
        color: pick(fwColors)
      });
    }

    function explode(x, y, color) {
      var n = reduced ? 14 : 30;
      for (var i = 0; i < n; i++) {
        var a = (Math.PI * 2 * i) / n + rand(-0.15, 0.15);
        var sp = rand(1.2, 4.2);
        sparks.push({
          x: x, y: y,
          vx: Math.cos(a) * sp,
          vy: Math.sin(a) * sp,
          life: 1,
          color: Math.random() < 0.35 ? '#ffffff' : color
        });
      }
    }

    function updateFireworks(dt, ts) {
      if (ts - lastLaunch > 800) {
        lastLaunch = ts;
        launchRocket();
      }
      for (var i = rockets.length - 1; i >= 0; i--) {
        var r = rockets[i];
        r.y += r.vy * dt;
        r.vy += 0.06 * dt;
        ctx.save();
        ctx.globalAlpha = 0.9;
        ctx.fillStyle = r.color;
        ctx.beginPath();
        ctx.arc(r.x, r.y, 2, 0, Math.PI * 2);
        ctx.fill();
        ctx.restore();
        if (r.y <= r.target || r.vy >= 0) {
          explode(r.x, r.y, r.color);
          rockets.splice(i, 1);
        }
      }
      for (var j = sparks.length - 1; j >= 0; j--) {
        var s = sparks[j];
        s.x += s.vx * dt;
        s.y += s.vy * dt;
        s.vy += 0.05 * dt;
        s.vx *= 0.985;
        s.life -= 0.012 * dt;
        if (s.life <= 0) { sparks.splice(j, 1); continue; }
        ctx.save();
        ctx.globalAlpha = Math.max(0, s.life);
        ctx.fillStyle = s.color;
        ctx.beginPath();
        ctx.arc(s.x, s.y, 1.6, 0, Math.PI * 2);
        ctx.fill();
        ctx.restore();
      }
    }

    function frame(ts) {
      if (!running) return;
      var dt = lastTs ? Math.min(2.5, (ts - lastTs) / 16.67) : 1;
      lastTs = ts;
      ctx.clearRect(0, 0, W, H);
      if (fireworks) updateFireworks(dt, ts);
      for (var i = 0; i < particles.length; i++) {
        var p = particles[i];
        update(p, dt);
        if (conf.chars) drawChar(p); else drawSnow(p);
      }
      raf = requestAnimationFrame(frame);
    }

    function build() {
      resize();
      var count = Math.min(80, Math.max(16, Math.round(W / 28)));
      if (holiday.kind === 'snow') count = Math.min(110, Math.max(30, Math.round(W / 20)));
      if (reduced) count = Math.max(8, Math.round(count / 3));
      particles = [];
      for (var i = 0; i < count; i++) particles.push(spawn(true));
      if (reduced) {
        ctx.clearRect(0, 0, W, H);
        for (var j = 0; j < particles.length; j++) {
          var p = particles[j];
          if (conf.chars) drawChar(p); else drawSnow(p);
        }
        return;
      }
      running = true;
      lastTs = 0;
      raf = requestAnimationFrame(frame);
    }

    document.addEventListener('visibilitychange', function () {
      if (document.hidden) {
        running = false;
        cancelAnimationFrame(raf);
      } else if (!reduced && !running) {
        running = true;
        lastTs = 0;
        raf = requestAnimationFrame(frame);
      }
    });

    var resizeTimer = 0;
    window.addEventListener('resize', function () {
      clearTimeout(resizeTimer);
      resizeTimer = setTimeout(function () {
        resize();
        particles = particles.map(function () { return spawn(true); });
      }, 200);
    });

    build();
  });
})();
