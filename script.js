'use strict';
/* ================= Konstanta ================= */
const HOME_SCALE = 36;   
const MIN_SCALE = 8;
const MAX_SCALE = 400;
const HIT_R = 11;        
const HIT_TOUCH = 20;    
const ANIM_MS = 900;     
const PRESETS = {
  triangle: [[1, 1], [3, 1], [2, 3]],
  square: [[1, 1], [3, 1], [3, 3], [1, 3]],
  rectangle: [[1, 1], [5, 1], [5, 3], [1, 3]]
};
// Urutan transformasi: t=translasi, r=rotasi, f=refleksi, d=dilatasi
const ORDER = ['t', 'r', 'f', 'd'];
/* ================= Elemen DOM ================= */
const $ = (id) => document.getElementById(id);
const on = (el, ev, fn) => { if (el) el.addEventListener(ev, fn); };
const cv = $('canvas');
const ctx = cv.getContext('2d');
const elZoomIn = $('btnZoomIn');
const elZoomOut = $('btnZoomOut');
const elHome = $('btnHome');
const elSnap = $('snap');
const elCursor = $('cursorInfo');
const elTable = $('infoTable');
const elThAfter = $('thAfter');
const elCalc = $('pointCalc');
const elShape = $('shape');
const elDraw = $('btnDraw');
const elUseT = $('useT');
const elTx = $('tx');
const elTy = $('ty');
const elUseR = $('useR');
const elAngle = $('angle');
const elCxR = $('cxR');
const elCyR = $('cyR');
const elUseF = $('useF');
const elAxis = $('axis');
const elRefH = $('refH');
const elRefK = $('refK');
const elRefA = $('refA');
const elRefB = $('refB');
const elReflH = $('reflH');
const elReflK = $('reflK');
const elReflP = $('reflP');
const elUseD = $('useD');
const elScale = $('scale');
const elCxD = $('cxD');
const elCyD = $('cyD');
const elUseAnim = $('useAnim');
const elApply = $('btnApply');
const elUndo = $('btnUndo');
const elReset = $('btnReset');
const elMsg = $('msg');
const elHist = $('histList');
const elDetail = $('stepDetail');
/* ================= Warna (dari CSS variables) ================= */
const rootStyle = getComputedStyle(document.documentElement);
const cssVar = (n, d) => rootStyle.getPropertyValue(n).trim() || d;
const COL = {
  ink: cssVar('--ink', '#004789'),       
  red: cssVar('--red', '#EE212E'),       
  butter: cssVar('--butter', '#FCEEA8'), 
  white: cssVar('--white', '#FFFFFF')    
};

function rgba(hex, a) {
  let h = hex.replace('#', '');
  if (h.length === 3) h = h.split('').map((c) => c + c).join('');
  const n = parseInt(h, 16);
  return 'rgba(' + ((n >> 16) & 255) + ',' + ((n >> 8) & 255) + ',' + (n & 255) + ',' + a + ')';
}
/* ================= State ================= */
let W = 0, H = 0;                      
const view = { k: HOME_SCALE, ox: 0, oy: 0 }; 
let curShape = 'triangle';              
let basePts = toPts(PRESETS.triangle);  
let customPts = null;                   
let log = [];                           
let selStep = null;                     
let selPoint = -1;                      
let animPts = null, rafId = 0;          
let drawMode = false, drawPts = [], drawCursor = null;
let dragIdx = -1, hoverIdx = -1, pan = null;
const ptrs = new Map();                 
let pinch = null;                       
/* ================= Util titik & format ================= */
function toPts(arr) { return arr.map(([x, y]) => ({ x, y })); }
function clonePts(pts) { return pts.map((p) => ({ x: p.x, y: p.y })); }
function clamp(v, a, b) { return Math.min(Math.max(v, a), b); }
function clean(n) { return Math.round(n * 1e10) / 1e10; }

function fmt(n) {
  let v = Math.round(n * 100) / 100;
  if (v === 0) v = 0;
  return String(v).replace('-', '−');
}
function pm(n) { return n < 0 && Math.round(n * 100) !== 0 ? '(' + fmt(n) + ')' : fmt(n); }
function fmtPt(p) { return '(' + fmt(p.x) + ', ' + fmt(p.y) + ')'; }
function pointLabel(i) {
  return String.fromCharCode(65 + (i % 26)) + (i >= 26 ? Math.floor(i / 26) : '');
}
const SUBS = '₀₁₂₃₄₅₆₇₈₉';
function subNum(n) { return String(n).split('').map((d) => SUBS[+d]).join(''); }
// Ambil angka dari input; kosong/tidak valid -> nilai default
function num(el, def) {
  const v = el ? parseFloat(el.value) : NaN;
  return isFinite(v) ? v : def;
}
let toastTimer = 0;
function setMsg(t) {
  clearTimeout(toastTimer);
  elMsg.classList.remove('info');
  elMsg.textContent = t;
}
function mk(tag, cls, text) {
  const el = document.createElement(tag);
  if (cls) el.className = cls;
  if (text !== undefined) el.textContent = text;
  return el;
}
// ==== Transformasi sebagai matriks affine ====
const IDN = [1, 0, 0, 1, 0, 0];
const small = (v) => Math.abs(v) < 0.005;
function aboutCenter(m, cx, cy) {
  const [a, b, c, d] = m;
  return [a, b, c, d, cx - (a * cx + b * cy), cy - (c * cx + d * cy)];
}
function affineOf(s) {
  switch (s.type) {
    case 't': return [1, 0, 0, 1, s.tx, s.ty];
    case 'r': {
      const r = s.deg * Math.PI / 180, c = Math.cos(r), n = Math.sin(r);
      return aboutCenter([c, -n, n, c], s.cx, s.cy);
    }
    case 'd': return aboutCenter([s.k, 0, 0, s.k], s.cx, s.cy);
    case 'f':
      switch (s.axis) {
        case 'x': return [1, 0, 0, -1, 0, 0];
        case 'y': return [-1, 0, 0, 1, 0, 0];
        case 'yx': return [0, 1, 1, 0, 0, 0];
        case 'origin': return [-1, 0, 0, -1, 0, 0];
        case 'vline': return [-1, 0, 0, 1, 2 * s.a, 0];   
        case 'hline': return [1, 0, 0, -1, 0, 2 * s.a];   
        case 'point': return [-1, 0, 0, -1, 2 * s.a, 2 * s.b]; 
      }
  }
  return IDN.slice();
}
function applyAffine(af, p) {
  return { x: clean(af[0] * p.x + af[1] * p.y + af[4]), y: clean(af[2] * p.x + af[3] * p.y + af[5]) };
}
// Gabungan: 'second' dijalankan setelah 'first'
function compose(second, first) {
  const [a1, b1, c1, d1, e1, f1] = first;
  const [a2, b2, c2, d2, e2, f2] = second;
  return [
    a2 * a1 + b2 * c1, a2 * b1 + b2 * d1,
    c2 * a1 + d2 * c1, c2 * b1 + d2 * d1,
    a2 * e1 + b2 * f1 + e2, c2 * e1 + d2 * f1 + f2
  ];
}
function affineUpTo(n) {
  let m = IDN.slice();
  for (let i = 0; i < n; i++) m = compose(affineOf(log[i]), m);
  return m;
}
function partialStep(pts, s, t) {
  let af;
  switch (s.type) {
    case 't': af = affineOf({ type: 't', tx: s.tx * t, ty: s.ty * t }); break;
    case 'r': af = affineOf({ type: 'r', deg: s.deg * t, cx: s.cx, cy: s.cy }); break;
    case 'd': af = affineOf({ type: 'd', k: 1 + (s.k - 1) * t, cx: s.cx, cy: s.cy }); break;
    default: { // refleksi: interpolasi linear ke hasil akhir
      const full = affineOf(s);
      return pts.map((p) => {
        const r = applyAffine(full, p);
        return { x: p.x + (r.x - p.x) * t, y: p.y + (r.y - p.y) * t };
      });
    }
  }
  return pts.map((p) => applyAffine(af, p));
}
function statesUpTo(n) {
  const out = [clonePts(basePts)];
  for (let i = 0; i < n; i++) {
    const af = affineOf(log[i]);
    out.push(out[i].map((p) => applyAffine(af, p)));
  }
  return out;
}
function stateAt(count) { return statesUpTo(count)[count]; }
function effCount() {
  return selStep == null ? log.length : Math.min(selStep, log.length);
}
/* ================= Teks aturan & matriks ================= */
function linExpr(a, b, e) {
  const parts = [];
  const add = (c, v) => {
    if (small(c)) return;
    const abs = Math.abs(c);
    const t = v ? (Math.abs(abs - 1) < 0.005 ? v : fmt(abs) + v) : fmt(abs);
    parts.push({ neg: c < 0, t });
  };
  add(a, 'x'); add(b, 'y'); add(e, '');
  if (!parts.length) return '0';
  return parts.map((p, i) => (i === 0 ? (p.neg ? '−' : '') + p.t : (p.neg ? ' − ' : ' + ') + p.t)).join('');
}
function ruleText(af) {
  return '(x, y) → (' + linExpr(af[0], af[1], af[4]) + ', ' + linExpr(af[2], af[3], af[5]) + ')';
}
// Matriks 2×2 (hanya linear) atau 3×3 homogen (jika ada pergeseran/pusat)
function matEl(af) {
  const hom = !(small(af[4]) && small(af[5]));
  const cells = hom ? [af[0], af[1], af[4], af[2], af[3], af[5], 0, 0, 1] : [af[0], af[1], af[2], af[3]];
  const wrap = mk('div', 'mat-wrap');
  const m = mk('div', 'mat');
  m.style.gridTemplateColumns = 'repeat(' + (hom ? 3 : 2) + ', auto)';
  cells.forEach((v) => m.appendChild(mk('span', '', fmt(v))));
  wrap.appendChild(m);
  if (hom) wrap.appendChild(mk('p', 'note', 'Matriks 3×3 (koordinat homogen), dikalikan dengan (x, y, 1).'));
  return wrap;
}
/* ================= Perhitungan satu titik ================= */
function calcLines(s, p) {
  const x = p.x, y = p.y;
  const r = applyAffine(affineOf(s), p);
  const L = [];
  switch (s.type) {
    case 't':
      L.push('x′ = x + Tx = ' + fmt(x) + ' + ' + pm(s.tx) + ' = ' + fmt(r.x));
      L.push('y′ = y + Ty = ' + fmt(y) + ' + ' + pm(s.ty) + ' = ' + fmt(r.y));
      break;
    case 'r': {
      const rad = s.deg * Math.PI / 180, c = Math.cos(rad), n = Math.sin(rad);
      L.push('cos ' + fmt(s.deg) + '° = ' + fmt(c) + ', sin ' + fmt(s.deg) + '° = ' + fmt(n));
      if (!s.cx && !s.cy) {
        L.push('x′ = x·cos θ − y·sin θ = ' + pm(x) + '·' + pm(c) + ' − ' + pm(y) + '·' + pm(n) + ' = ' + fmt(r.x));
        L.push('y′ = x·sin θ + y·cos θ = ' + pm(x) + '·' + pm(n) + ' + ' + pm(y) + '·' + pm(c) + ' = ' + fmt(r.y));
      } else {
        L.push('Pusat (a, b) = (' + fmt(s.cx) + ', ' + fmt(s.cy) + ')');
        L.push('x′ = a + (x − a)cos θ − (y − b)sin θ');
        L.push('   = ' + pm(s.cx) + ' + (' + fmt(x) + ' − ' + pm(s.cx) + ')·' + pm(c) + ' − (' + fmt(y) + ' − ' + pm(s.cy) + ')·' + pm(n) + ' = ' + fmt(r.x));
        L.push('y′ = b + (x − a)sin θ + (y − b)cos θ');
        L.push('   = ' + pm(s.cy) + ' + (' + fmt(x) + ' − ' + pm(s.cx) + ')·' + pm(n) + ' + (' + fmt(y) + ' − ' + pm(s.cy) + ')·' + pm(c) + ' = ' + fmt(r.y));
      }
      break;
    }
    case 'd':
      if (!s.cx && !s.cy) {
        L.push('x′ = k·x = ' + pm(s.k) + '·' + pm(x) + ' = ' + fmt(r.x));
        L.push('y′ = k·y = ' + pm(s.k) + '·' + pm(y) + ' = ' + fmt(r.y));
      } else {
        L.push('Pusat (a, b) = (' + fmt(s.cx) + ', ' + fmt(s.cy) + ')');
        L.push('x′ = a + k(x − a) = ' + pm(s.cx) + ' + ' + pm(s.k) + '(' + fmt(x) + ' − ' + pm(s.cx) + ') = ' + fmt(r.x));
        L.push('y′ = b + k(y − b) = ' + pm(s.cy) + ' + ' + pm(s.k) + '(' + fmt(y) + ' − ' + pm(s.cy) + ') = ' + fmt(r.y));
      }
      break;
    case 'f':
      switch (s.axis) {
        case 'x': L.push('(x, y) → (x, −y)', '= (' + fmt(x) + ', ' + fmt(-y) + ')'); break;
        case 'y': L.push('(x, y) → (−x, y)', '= (' + fmt(-x) + ', ' + fmt(y) + ')'); break;
        case 'yx': L.push('(x, y) → (y, x)', '= (' + fmt(y) + ', ' + fmt(x) + ')'); break;
        case 'origin': L.push('(x, y) → (−x, −y)', '= (' + fmt(-x) + ', ' + fmt(-y) + ')'); break;
        case 'vline': L.push('(x, y) → (2h − x, y), h = ' + fmt(s.a), '= (2·' + pm(s.a) + ' − ' + pm(x) + ', ' + fmt(y) + ')'); break;
        case 'hline': L.push('(x, y) → (x, 2k − y), k = ' + fmt(s.a), '= (' + fmt(x) + ', 2·' + pm(s.a) + ' − ' + pm(y) + ')'); break;
        case 'point': L.push('(x, y) → (2a − x, 2b − y), (a, b) = (' + fmt(s.a) + ', ' + fmt(s.b) + ')', '= (2·' + pm(s.a) + ' − ' + pm(x) + ', 2·' + pm(s.b) + ' − ' + pm(y) + ')'); break;
      }
      break;
  }
  return { lines: L, out: r };
}

function renderCalc() {
  if (!elCalc) return;
  elCalc.innerHTML = '';
  if (selPoint < 0 || selPoint >= basePts.length) { elCalc.hidden = true; return; }
  elCalc.hidden = false;
  const n = effCount();
  const name = pointLabel(selPoint);
  let cur = { x: basePts[selPoint].x, y: basePts[selPoint].y };

  elCalc.appendChild(mk('h3', '', 'Perhitungan titik ' + name + ' ' + fmtPt(cur)));
  if (n === 0) {
    elCalc.appendChild(mk('div', '', 'Belum ada transformasi, jadi titik ' + name + ' belum berubah.'));
    return;
  }
  for (let i = 0; i < n; i++) {
    const s = log[i];
    const res = calcLines(s, cur);
    const box = mk('div', 'cstep');
    box.appendChild(mk('b', '', 'Langkah ' + (i + 1) + ': ' + s.text));
    res.lines.forEach((t) => box.appendChild(mk('div', 'cline', t)));
    box.appendChild(mk('div', 'cres', '→ ' + fmtPt(res.out)));
    elCalc.appendChild(box);
    cur = res.out;
  }
  elCalc.appendChild(mk('div', 'cfinal', 'Hasil: ' + name + '′ = ' + fmtPt(cur) + '  (pembulatan 2 desimal)'));
}
/* ================= Koordinat & snap ================= */
function toScreen(x, y) { return [view.ox + x * view.k, view.oy - y * view.k]; }
function toWorld(px, py) { return [(px - view.ox) / view.k, (view.oy - py) / view.k]; }
// Snap aktif: bulatkan ke integer; mati: bulatkan ke 2 desimal
function snapVal(v) { return elSnap.checked ? Math.round(v) : Math.round(v * 100) / 100; }
function getPos(e) {
  const r = cv.getBoundingClientRect();
  return { x: e.clientX - r.left, y: e.clientY - r.top };
}
// Jarak dan titik tengah dua pointer pertama (untuk pinch zoom)
function pinchMetrics() {
  const [a, b] = [...ptrs.values()];
  return { d: Math.hypot(a.x - b.x, a.y - b.y), mx: (a.x + b.x) / 2, my: (a.y + b.y) / 2 };
}
/* ================= Ukuran canvas ================= */
function resize() {
  const dpr = window.devicePixelRatio || 1;
  const w = cv.clientWidth, h = cv.clientHeight;
  if (!w || !h) return;
  if (W === 0) { view.ox = w / 2; view.oy = h / 2; }
  else { view.ox += (w - W) / 2; view.oy += (h - H) / 2; }
  W = w; H = h;
  cv.width = Math.round(w * dpr);
  cv.height = Math.round(h * dpr);
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  render();
}
/* ================= Zoom & home ================= */
// Zoom berpusat di titik (px, py) pada kanvas
function zoomAt(px, py, f) {
  const nk = clamp(view.k * f, MIN_SCALE, MAX_SCALE);
  const real = nk / view.k;
  view.ox = px - (px - view.ox) * real;
  view.oy = py - (py - view.oy) * real;
  view.k = nk;
  render();
}
function goHome() {
  view.k = HOME_SCALE;
  view.ox = W / 2;
  view.oy = H / 2;
  render();
}
/* ================= Menggambar ================= */
// Langkah grid "nice": 1/2/5/10 x 10^n, minimal ~60px
function niceStep() {
  const raw = 60 / view.k;
  const p = Math.pow(10, Math.floor(Math.log10(raw)));
  for (const m of [1, 2, 5, 10]) if (m * p >= raw) return m * p;
  return 10 * p;
}
// Teks dengan halo putih agar mudah dibaca
function drawText(str, x, y, align, base, color) {
  ctx.font = '12px "Segoe UI", sans-serif';
  ctx.textAlign = align;
  ctx.textBaseline = base;
  ctx.lineJoin = 'round';
  ctx.lineWidth = 3;
  ctx.strokeStyle = COL.white;
  ctx.strokeText(str, x, y);
  ctx.fillStyle = color || COL.ink;
  ctx.fillText(str, x, y);
}
// Grid: garis mayor (step) dan minor (step/5), sumbu, serta angka sumbu
function drawGrid() {
  const step = niceStep(), minor = step / 5;
  const minX = toWorld(0, 0)[0], maxX = toWorld(W, 0)[0];
  const maxY = toWorld(0, 0)[1], minY = toWorld(0, H)[1];
  const kx0 = Math.floor(minX / minor), kx1 = Math.ceil(maxX / minor);
  const ky0 = Math.floor(minY / minor), ky1 = Math.ceil(maxY / minor);
  // Garis minor lalu mayor
  for (const major of [false, true]) {
    ctx.beginPath();
    ctx.lineWidth = 1;
    ctx.strokeStyle = rgba(COL.ink, major ? 0.38 : 0.16);
    for (let k = kx0; k <= kx1; k++) {
      if ((k % 5 === 0) !== major) continue;
      const px = Math.round(view.ox + k * minor * view.k) + 0.5;
      ctx.moveTo(px, 0); ctx.lineTo(px, H);
    }
    for (let k = ky0; k <= ky1; k++) {
      if ((k % 5 === 0) !== major) continue;
      const py = Math.round(view.oy - k * minor * view.k) + 0.5;
      ctx.moveTo(0, py); ctx.lineTo(W, py);
    }
    ctx.stroke();
  }
  // Sumbu X dan Y
  ctx.beginPath();
  ctx.lineWidth = 1.5;
  ctx.strokeStyle = COL.ink;
  ctx.moveTo(0, Math.round(view.oy) + 0.5); ctx.lineTo(W, Math.round(view.oy) + 0.5);
  ctx.moveTo(Math.round(view.ox) + 0.5, 0); ctx.lineTo(Math.round(view.ox) + 0.5, H);
  ctx.stroke();
  // Angka sumbu (posisi di-clamp agar tetap terlihat)
  const ty = clamp(view.oy + 5, 3, H - 18);
  const lx = clamp(view.ox - 7, 34, W - 4);
  const val = (k) => String(parseFloat((k * minor).toPrecision(12))).replace('-', '−');
  for (let k = kx0; k <= kx1; k++) {
    if (k % 5 !== 0 || k === 0) continue;
    const px = view.ox + k * minor * view.k;
    if (px < -20 || px > W + 20) continue;
    drawText(val(k), px, ty, 'center', 'top');
  }
  for (let k = ky0; k <= ky1; k++) {
    if (k % 5 !== 0 || k === 0) continue;
    const py = view.oy - k * minor * view.k;
    if (py < -10 || py > H + 10) continue;
    drawText(val(k), lx, py, 'right', 'middle');
  }
  drawText('0', lx, ty, 'right', 'top');
}
// Garis/titik bantu: sumbu/titik refleksi dan pusat rotasi/dilatasi
function auxItems() {
  const items = [];
  const seen = new Set();
  const push = (kind, a, b) => {
    const key = kind + '|' + a + '|' + b;
    if (!seen.has(key)) { seen.add(key); items.push({ kind, a, b }); }
  };
  const n = effCount();
  for (let i = 0; i < n; i++) {
    const s = log[i];
    if (s.type === 'f') push(s.axis, s.a, s.b);
    else if ((s.type === 'r' || s.type === 'd') && (s.cx || s.cy)) push('center', s.cx, s.cy);
  }
  // Pratinjau dari pilihan di panel
  if (elUseF.checked) {
    const ax = elAxis.value;
    if (ax === 'vline') push(ax, num(elRefH, 0), 0);
    else if (ax === 'hline') push(ax, num(elRefK, 0), 0);
    else if (ax === 'point') push(ax, num(elRefA, 0), num(elRefB, 0));
    else push(ax, 0, 0);
  } else if (elUseR.checked) {
    const cx = num(elCxR, 0), cy = num(elCyR, 0);
    if (cx || cy) push('center', cx, cy);
  } else if (elUseD.checked) {
    const cx = num(elCxD, 0), cy = num(elCyD, 0);
    if (cx || cy) push('center', cx, cy);
  }
  return items;
}
function drawAux() {
  const dashed = (x1, y1, x2, y2) => {
    ctx.save();
    ctx.setLineDash([7, 5]);
    ctx.lineWidth = 1.5;
    ctx.strokeStyle = COL.red;
    ctx.beginPath(); ctx.moveTo(x1, y1); ctx.lineTo(x2, y2); ctx.stroke();
    ctx.restore();
  };
  const dot = (x, y) => {
    ctx.beginPath(); ctx.arc(x, y, 5, 0, Math.PI * 2);
    ctx.fillStyle = COL.red; ctx.fill();
    ctx.lineWidth = 2; ctx.strokeStyle = COL.butter; ctx.stroke();
  };
  auxItems().forEach((it) => {
    switch (it.kind) {
      case 'yx': {
        const lo = Math.min(toWorld(0, 0)[0], toWorld(0, H)[1]);
        const hi = Math.max(toWorld(W, 0)[0], toWorld(0, 0)[1]);
        const a = toScreen(lo, lo), b = toScreen(hi, hi);
        dashed(a[0], a[1], b[0], b[1]);
        break;
      }
      case 'vline': { const x = toScreen(it.a, 0)[0]; dashed(x, 0, x, H); break; }
      case 'hline': { const y = toScreen(0, it.a)[1]; dashed(0, y, W, y); break; }
      case 'origin': { const [x, y] = toScreen(0, 0); dot(x, y); break; }
      case 'point': {
        const [x, y] = toScreen(it.a, it.b); dot(x, y);
        drawText('titik ' + fmtPt({ x: it.a, y: it.b }), x + 8, y + 8, 'left', 'top', COL.red);
        break;
      }
      case 'center': {
        const [x, y] = toScreen(it.a, it.b); dot(x, y);
        drawText('pusat ' + fmtPt({ x: it.a, y: it.b }), x + 8, y + 8, 'left', 'top', COL.red);
        break;
      }
    }
  });
}
function polyPath(pts) {
  ctx.beginPath();
  pts.forEach((p, i) => {
    const [x, y] = toScreen(p.x, p.y);
    if (i) ctx.lineTo(x, y); else ctx.moveTo(x, y);
  });
  ctx.closePath();
}
// Titik + label berisi nama dan nilai koordinat, mis. A(1, 1)
function drawPoint(p, name, fill, r, below) {
  const [x, y] = toScreen(p.x, p.y);
  ctx.beginPath(); ctx.arc(x, y, r, 0, Math.PI * 2);
  ctx.fillStyle = fill; ctx.fill();
  ctx.lineWidth = 2; ctx.strokeStyle = COL.butter; ctx.stroke();
  const label = name + fmtPt(p);
  const col = fill === COL.red ? COL.red : COL.ink;
  if (below) drawText(label, x + r + 3, y + r + 2, 'left', 'top', col);
  else drawText(label, x + r + 3, y - r - 2, 'left', 'bottom', col);
}
function drawTrail(st, idx) {
  ctx.save();
  ctx.setLineDash([4, 4]);
  ctx.lineWidth = 1.5;
  ctx.strokeStyle = rgba(COL.red, 0.4);
  polyPath(st);
  ctx.stroke();
  ctx.restore();
  st.forEach((p, i) => {
    const [x, y] = toScreen(p.x, p.y);
    ctx.beginPath(); ctx.arc(x, y, 3, 0, Math.PI * 2);
    ctx.fillStyle = rgba(COL.red, 0.55); ctx.fill();
    drawText(pointLabel(i) + subNum(idx), x + 6, y - 4, 'left', 'bottom', rgba(COL.red, 0.85));
  });
}
// Garis sambung dari titik awal ke hasil
function drawConnectors(base, mids, res) {
  ctx.save();
  ctx.lineWidth = 1.25;
  ctx.strokeStyle = rgba(COL.red, 0.75);
  ctx.fillStyle = rgba(COL.red, 0.75);
  base.forEach((b, i) => {
    const pts = [b].concat(mids.map((m) => m[i]), [res[i]]).map((p) => toScreen(p.x, p.y));
    ctx.setLineDash([5, 4]);
    ctx.beginPath();
    pts.forEach(([x, y], j) => { if (j) ctx.lineTo(x, y); else ctx.moveTo(x, y); });
    ctx.stroke();
    const [x1, y1] = pts[pts.length - 2], [x2, y2] = pts[pts.length - 1];
    if (Math.hypot(x2 - x1, y2 - y1) > 16) {
      ctx.setLineDash([]);
      const ang = Math.atan2(y2 - y1, x2 - x1);
      const tx = x2 - Math.cos(ang) * 7, ty = y2 - Math.sin(ang) * 7;
      ctx.beginPath();
      ctx.moveTo(tx, ty);
      ctx.lineTo(tx - 8 * Math.cos(ang - 0.4), ty - 8 * Math.sin(ang - 0.4));
      ctx.lineTo(tx - 8 * Math.cos(ang + 0.4), ty - 8 * Math.sin(ang + 0.4));
      ctx.closePath();
      ctx.fill();
    }
  });
  ctx.restore();
}
function anyOffscreen(pts) {
  return pts.some((p) => {
    const [x, y] = toScreen(p.x, p.y);
    return x < 0 || x > W || y < 0 || y > H;
  });
}
// Pratinjau objek kustom yang sedang digambar
function drawDraft() {
  if (drawPts.length) {
    ctx.beginPath();
    drawPts.forEach((p, i) => {
      const [x, y] = toScreen(p.x, p.y);
      if (i) ctx.lineTo(x, y); else ctx.moveTo(x, y);
    });
    ctx.lineWidth = 2; ctx.strokeStyle = COL.ink; ctx.stroke();
    if (drawCursor) {
      const l = drawPts[drawPts.length - 1];
      const a = toScreen(l.x, l.y), b = toScreen(drawCursor.x, drawCursor.y);
      ctx.save();
      ctx.setLineDash([5, 4]); ctx.strokeStyle = COL.red;
      ctx.beginPath(); ctx.moveTo(a[0], a[1]); ctx.lineTo(b[0], b[1]); ctx.stroke();
      ctx.restore();
    }
    drawPts.forEach((p, i) => {
      const big = i === 0 && drawPts.length >= 3;
      drawPoint(p, pointLabel(i), COL.ink, big ? 7.5 : 5);
    });
  }
  if (drawCursor) {
    const [x, y] = toScreen(drawCursor.x, drawCursor.y);
    ctx.beginPath(); ctx.arc(x, y, 4, 0, Math.PI * 2);
    ctx.fillStyle = rgba(COL.ink, 0.45); ctx.fill();
  }
  drawText('Mode gambar: klik untuk menambah titik.', 12, 12, 'left', 'top');
  drawText('Klik titik A atau tombol Selesai untuk menutup.', 12, 30, 'left', 'top');
}
function baseModified() {
  const src = curShape === 'custom' && customPts ? customPts : toPts(PRESETS[curShape]);
  return src.length !== basePts.length || src.some((p, i) => p.x !== basePts[i].x || p.y !== basePts[i].y);
}
// Aktif/nonaktifkan Undo & Reset sesuai kondisi
let lastBtnState = '';
function syncButtons() {
  const n = log.length;
  const canUndo = !drawMode && n > 0;
  const canReset = drawMode || n > 0 || baseModified();
  const key = [canUndo, canReset, n].join();
  if (key === lastBtnState) return;
  lastBtnState = key;
  elUndo.disabled = !canUndo;
  elReset.disabled = !canReset;
}
function render() {
  syncButtons();
  if (!W) return;
  ctx.fillStyle = COL.white;
  ctx.fillRect(0, 0, W, H);
  drawGrid();
  drawAux();

  if (drawMode) { drawDraft(); return; }
  const n = effCount();
  const states = statesUpTo(n);
  const res = animPts || (n ? states[n] : null);
  const mids = states.slice(1, n); // posisi antara (setelah langkah 1..n-1)
  // Objek awal
  polyPath(basePts);
  ctx.fillStyle = rgba(COL.ink, 0.12); ctx.fill();
  ctx.lineWidth = 2; ctx.strokeStyle = COL.ink; ctx.stroke();
  // Jejak langkah sebelumnya + garis sambung awal → hasil
  mids.forEach((st, i) => drawTrail(st, i + 1));
  if (res) drawConnectors(states[0], mids, res);
  // Hasil transformasi (hanya jika sudah ada)
  if (res) {
    polyPath(res);
    ctx.fillStyle = rgba(COL.butter, 0.55); ctx.fill();
    ctx.lineWidth = 2; ctx.strokeStyle = COL.red; ctx.stroke();
    res.forEach((p, i) => {
      const b = toScreen(basePts[i].x, basePts[i].y), q = toScreen(p.x, p.y);
      const overlap = Math.hypot(b[0] - q[0], b[1] - q[1]) < 8; // titik awal & hasil berimpit: label hasil di bawah
      drawPoint(p, pointLabel(i) + '′', COL.red, 5, overlap);
    });
  }
  basePts.forEach((p, i) => drawPoint(p, pointLabel(i), COL.ink, i === hoverIdx || i === dragIdx ? 7.5 : 5));
  // Penanda jika sedang melihat langkah yang bukan terakhir
  if (selStep != null) {
    drawText('Menampilkan langkah ' + n + ' dari ' + log.length, 12, 12, 'left', 'top', COL.red);
  }
  // Petunjuk jika sebagian objek/hasil berada di luar kanvas
  if (anyOffscreen(res ? basePts.concat(res) : basePts)) {
    drawText('Sebagian objek di luar layar. Zoom out untuk melihatnya.', 12, H - 12, 'left', 'bottom');
  }
}
/* ================= Tabel & riwayat ================= */
function renderTable() {
  const tb = elTable.tBodies[0];
  tb.innerHTML = '';
  const n = effCount();
  const after = n ? stateAt(n) : null;
  if (elThAfter) elThAfter.textContent = selStep != null ? 'Sesudah (langkah ' + n + ')' : 'Sesudah';
  basePts.forEach((p, i) => {
    const tr = document.createElement('tr');
    tr.tabIndex = 0;
    tr.title = 'Klik untuk melihat cara menghitung titik ' + pointLabel(i);
    if (i === selPoint) tr.className = 'sel';
    // "Sebelum" = titik awal; "Sesudah" = hasil transformasi
    [pointLabel(i), fmtPt(p), after ? fmtPt(after[i]) : '—'].forEach((t) => {
      const td = document.createElement('td');
      td.textContent = t;
      tr.appendChild(td);
    });
    const toggle = () => { selPoint = selPoint === i ? -1 : i; renderTable(); };
    tr.addEventListener('click', toggle);
    tr.addEventListener('keydown', (e) => {
      if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); toggle(); }
    });
    tb.appendChild(tr);
  });
  renderCalc();
}
// Pilih langkah riwayat yang ingin dilihat (langkah terakhir = tampilan normal)
function selectStep(i) {
  stopAnim();
  selStep = i >= log.length ? null : i;
  update();
}
function renderHistory() {
  elHist.innerHTML = '';
  if (!log.length) {
    const li = document.createElement('li');
    li.className = 'empty';
    li.textContent = 'Belum ada transformasi';
    elHist.appendChild(li);
    if (elDetail) { elDetail.hidden = true; elDetail.innerHTML = ''; }
    return;
  }
  const n = effCount();
  log.forEach((s, i) => {
    const li = document.createElement('li');
    li.className = 'step' + (i + 1 === n ? ' active' : '');
    li.textContent = s.text;
    li.tabIndex = 0;
    li.title = 'Klik untuk melihat objek pada langkah ' + (i + 1);
    li.addEventListener('click', () => selectStep(i + 1));
    li.addEventListener('keydown', (e) => {
      if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); selectStep(i + 1); }
    });
    elHist.appendChild(li);
  });
  renderDetail();
}
// Rincian langkah yang dipilih: aturan, matriks, dan gabungan semua langkah sampai di situ
function renderDetail() {
  if (!elDetail) return;
  elDetail.innerHTML = '';
  if (!log.length) { elDetail.hidden = true; return; }
  elDetail.hidden = false;
  const n = effCount();
  const s = log[n - 1];
  const af = affineOf(s);
  elDetail.appendChild(mk('h3', '', 'Langkah ' + n + ': ' + s.text));
  elDetail.appendChild(mk('div', 'rule', ruleText(af)));
  elDetail.appendChild(matEl(af));
  if (n > 1) {
    const all = affineUpTo(n);
    elDetail.appendChild(mk('h3', '', 'Gabungan langkah 1–' + n));
    elDetail.appendChild(mk('div', 'rule', ruleText(all)));
    elDetail.appendChild(matEl(all));
    elDetail.appendChild(mk('p', 'note', 'Urutan penting: hasil gabungan = ' + (n === 2 ? 'M2 · M1' : 'M' + n + ' · … · M2 · M1') + '.'));
  }
  if (selStep != null) {
    const b = mk('button', 'link-btn', 'Kembali ke langkah terakhir');
    b.type = 'button';
    b.addEventListener('click', () => selectStep(log.length));
    elDetail.appendChild(b);
  }
}
function update() {
  renderTable();
  renderHistory();
  render();
}
/* ================= Animasi ================= */
function stopAnim() {
  if (rafId) cancelAnimationFrame(rafId);
  rafId = 0;
  animPts = null;
}
// Animasikan hanya langkah terakhir, mulai dari hasil langkah-langkah sebelumnya (easing smoothstep)
function startAnim() {
  if (!log.length) return;
  const step = log[log.length - 1];
  const startPts = stateAt(log.length - 1);
  const t0 = performance.now();
  const tick = (now) => {
    const p = clamp((now - t0) / ANIM_MS, 0, 1);
    const e = p * p * (3 - 2 * p); // smoothstep
    animPts = partialStep(startPts, step, e);
    if (p < 1) rafId = requestAnimationFrame(tick);
    else { animPts = null; rafId = 0; }
    render();
  };
  rafId = requestAnimationFrame(tick);
}
/* ================= Aksi tombol ================= */
const centerTxt = (x, y) => (x || y ? ' pusat (' + fmt(x) + ', ' + fmt(y) + ')' : '');
function applyTransform() {
  if (drawMode) { setMsg('Selesaikan dulu penggambaran objek.'); return; }
  const checked = { t: elUseT.checked, r: elUseR.checked, f: elUseF.checked, d: elUseD.checked };
  const only = ORDER.find((x) => checked[x]);
  if (!only) { setMsg('Pilih minimal satu transformasi.'); return; }
  const k = only === 'd' ? num(elScale, 1) : 1;
  if (only === 'd' && k === 0) { setMsg('Faktor skala tidak boleh 0.'); return; }
  stopAnim();

  const make = {
    t: () => {
      const tx = num(elTx, 0), ty = num(elTy, 0);
      return { type: 't', tx, ty, text: 'Translasi (' + fmt(tx) + ', ' + fmt(ty) + ')' };
    },
    r: () => {
      const deg = num(elAngle, 0), cx = num(elCxR, 0), cy = num(elCyR, 0);
      return { type: 'r', deg, cx, cy, text: 'Rotasi ' + fmt(deg) + '°' + centerTxt(cx, cy) };
    },
    f: () => {
      const axis = elAxis.value;
      let a = 0, b = 0, text;
      if (axis === 'vline') { a = num(elRefH, 0); text = 'Refleksi garis x = ' + fmt(a); }
      else if (axis === 'hline') { a = num(elRefK, 0); text = 'Refleksi garis y = ' + fmt(a); }
      else if (axis === 'point') { a = num(elRefA, 0); b = num(elRefB, 0); text = 'Refleksi titik (' + fmt(a) + ', ' + fmt(b) + ')'; }
      else text = 'Refleksi ' + elAxis.options[elAxis.selectedIndex].text;
      return { type: 'f', axis, a, b, text };
    },
    d: () => {
      const cx = num(elCxD, 0), cy = num(elCyD, 0);
      return { type: 'd', k, cx, cy, text: 'Dilatasi k = ' + fmt(k) + centerTxt(cx, cy) };
    }
  };
  // Tambahkan satu langkah baru di akhir log (kumulatif), lalu tampilkan langkah terakhir
  log.push(make[only]());
  selStep = null;

  setMsg('');
  update();
  if (elUseAnim.checked) startAnim();
}
// Undo: batalkan satu langkah transformasi terakhir
function undoLast() {
  if (drawMode) { setMsg('Selesaikan dulu penggambaran objek.'); return; }
  stopAnim();
  if (!log.length) { setMsg('Tidak ada transformasi untuk dibatalkan.'); render(); return; }
  log.pop();
  selStep = null;
  setMsg('');
  update();
}
// Muat objek sesuai pilihan
function loadObject() {
  stopAnim();
  basePts = curShape === 'custom' && customPts ? clonePts(customPts) : toPts(PRESETS[curShape]);
  log = [];
  selStep = null;
  selPoint = -1;
  hoverIdx = -1;
  dragIdx = -1;
  setMsg('');
  update();
}
// Reset: objek kembali ke posisi awal
function resetAll() {
  const snap = { log: log.slice(), basePts: clonePts(basePts) };
  cancelDraw();
  loadObject();
  showResetToast(snap);
}
// Umpan balik halus setelah Reset, dengan tautan "Batalkan" selama beberapa detik
function showResetToast(snap) {
  setMsg('');
  elMsg.classList.add('info');
  elMsg.appendChild(document.createTextNode('Objek dikembalikan ke posisi awal.'));
  const b = document.createElement('button');
  b.type = 'button';
  b.className = 'msg-link';
  b.textContent = 'Batalkan';
  b.addEventListener('click', () => {
    stopAnim();
    basePts = snap.basePts;
    log = snap.log;
    selStep = null;
    setMsg('');
    update();
  });
  elMsg.appendChild(b);
  toastTimer = setTimeout(() => setMsg(''), 6000);
}
/* ================= Mode gambar objek kustom ================= */
function updateCursor() {
  cv.style.cursor = drawMode ? 'crosshair' : dragIdx >= 0 ? 'grabbing' : hoverIdx >= 0 ? 'grab' : 'default';
}
function startDraw() {
  stopAnim();
  drawMode = true;
  drawPts = [];
  drawCursor = null;
  elDraw.textContent = 'Selesai Menggambar';
  elShape.value = 'custom'; // pilihan objek menampilkan "Objek Kustom" selama menggambar
  setMsg('');
  updateCursor();
  render();
}
function cancelDraw() {
  if (!drawMode) return;
  drawMode = false;
  drawPts = [];
  drawCursor = null;
  elDraw.textContent = 'Gambar Objek';
  elShape.value = curShape; // dibatalkan: pilihan kembali ke objek yang aktif
  updateCursor();
}
function finishDraw() {
  if (drawPts.length < 3) { setMsg('Minimal 3 titik untuk membentuk objek.'); return; }
  customPts = clonePts(drawPts);
  drawMode = false;
  drawPts = [];
  drawCursor = null;
  elDraw.textContent = 'Gambar Objek';
  curShape = 'custom';
  elShape.value = 'custom';
  loadObject(); // hasil dikosongkan
  updateCursor();
}
function handleDrawClick(pos) {
  const [wx, wy] = toWorld(pos.x, pos.y);
  const p = { x: snapVal(wx), y: snapVal(wy) };
  // Klik titik A menutup bentuk (jika sudah >= 3 titik)
  if (drawPts.length >= 3) {
    const [ax, ay] = toScreen(drawPts[0].x, drawPts[0].y);
    if (Math.hypot(pos.x - ax, pos.y - ay) <= HIT_R) { finishDraw(); return; }
  }
  // Abaikan titik yang menimpa titik lain
  if (drawPts.some((q) => q.x === p.x && q.y === p.y)) return;
  drawPts.push(p);
  setMsg('');
  render();
}
/* ================= Interaksi pointer ================= */
function hitBase(pos, r = HIT_R) {
  let best = -1, bd = r;
  basePts.forEach((p, i) => {
    const [x, y] = toScreen(p.x, p.y);
    const d = Math.hypot(pos.x - x, pos.y - y);
    if (d <= bd) { bd = d; best = i; }
  });
  return best;
}
cv.addEventListener('pointerdown', (e) => {
  if (e.pointerType === 'mouse' && e.button !== 0) return;
  const pos = getPos(e);
  try { cv.setPointerCapture(e.pointerId); } catch (_) { /* abaikan */ }
  if (e.pointerType === 'mouse') ptrs.clear();
  ptrs.set(e.pointerId, pos);

  if (ptrs.size === 2) {
    dragIdx = -1;
    pan = null;
    pinch = pinchMetrics();
    updateCursor();
    return;
  }
  if (ptrs.size > 2) return;
  if (!drawMode) {
    const hit = hitBase(pos, e.pointerType === 'touch' ? HIT_TOUCH : HIT_R);
    if (hit >= 0) {
      stopAnim();
      setMsg('');
      dragIdx = hit;
      hoverIdx = hit;
      updateCursor();
      render();
      return;
    }
  }
  pan = { sx: pos.x, sy: pos.y, ox: view.ox, oy: view.oy, moved: false };
});

cv.addEventListener('pointermove', (e) => {
  const pos = getPos(e);
  if (ptrs.has(e.pointerId)) ptrs.set(e.pointerId, pos);

  // Pinch zoom
  if (pinch && ptrs.size >= 2) {
    const m = pinchMetrics();
    if (pinch.d > 0 && m.d > 0) {
      const nk = clamp(view.k * (m.d / pinch.d), MIN_SCALE, MAX_SCALE);
      const real = nk / view.k;
      view.ox = m.mx - (pinch.mx - view.ox) * real;
      view.oy = m.my - (pinch.my - view.oy) * real;
      view.k = nk;
    }
    pinch = m;
    render();
    return;
  }
  const [wx, wy] = toWorld(pos.x, pos.y);
  elCursor.textContent = 'x = ' + fmt(wx) + ', y = ' + fmt(wy);

  if (dragIdx >= 0) {
    // Drag titik objek awal
    basePts[dragIdx] = { x: snapVal(wx), y: snapVal(wy) };
    renderTable();
    render();
    return;
  }
  if (pan) {
    const dx = pos.x - pan.sx, dy = pos.y - pan.sy;
    if (!pan.moved && Math.hypot(dx, dy) > 4) pan.moved = true;
    if (pan.moved) {
      view.ox = pan.ox + dx;
      view.oy = pan.oy + dy;
      render();
    }
    return;
  }
  if (drawMode) {
    drawCursor = { x: snapVal(wx), y: snapVal(wy) };
    render();
    return;
  }
  const h = hitBase(pos, e.pointerType === 'touch' ? HIT_TOUCH : HIT_R);
  if (h !== hoverIdx) { hoverIdx = h; updateCursor(); render(); }
});

function onPointerEnd(e) {
  ptrs.delete(e.pointerId);

  if (pinch) {
    pinch = ptrs.size >= 2 ? pinchMetrics() : null;
    pan = null;
    dragIdx = -1;
    updateCursor();
    render();
    return;
  }

  dragIdx = -1;
  if (pan) {
    const wasClick = drawMode && !pan.moved && e.type === 'pointerup';
    pan = null;
    if (wasClick) handleDrawClick(getPos(e));
  }
  updateCursor();
  render();
}
cv.addEventListener('pointerup', onPointerEnd);
cv.addEventListener('pointercancel', onPointerEnd);

cv.addEventListener('pointerleave', () => {
  if (dragIdx >= 0 || pan || pinch) return;
  hoverIdx = -1;
  drawCursor = null;
  elCursor.textContent = 'x = –, y = –';
  updateCursor();
  render();
});
// Zoom dengan scroll di canvas
cv.addEventListener('wheel', (e) => {
  e.preventDefault();
  const r = cv.getBoundingClientRect();
  let dy = e.deltaY;
  if (e.deltaMode === 1) dy *= 16;        // baris
  else if (e.deltaMode === 2) dy *= H;    // halaman
  dy = clamp(dy, -300, 300);
  // Trackpad pinch
  const speed = e.ctrlKey ? 0.01 : 0.0015;
  zoomAt(e.clientX - r.left, e.clientY - r.top, Math.exp(-dy * speed));
}, { passive: false });

// Mencegah pinch di kanvas men-zoom halaman
['gesturestart', 'gesturechange', 'gestureend'].forEach((n) => {
  cv.addEventListener(n, (e) => e.preventDefault());
});

window.addEventListener('wheel', (e) => { if (e.ctrlKey) e.preventDefault(); }, { passive: false });
['gesturestart', 'gesturechange', 'gestureend'].forEach((n) => {
  document.addEventListener(n, (e) => e.preventDefault());
});

window.addEventListener('keydown', (e) => {
  if (!(e.ctrlKey || e.metaKey)) return;
  if ((e.key === 'z' || e.key === 'Z') && !e.shiftKey) {
    const tag = (e.target && e.target.tagName) || '';
    if (tag === 'INPUT' || tag === 'SELECT' || tag === 'TEXTAREA') return;
    e.preventDefault();
    if (!elUndo.disabled) undoLast();
    return;
  }
  if (e.key === '+' || e.key === '=') { e.preventDefault(); zoomAt(W / 2, H / 2, 1.25); }
  else if (e.key === '-' || e.key === '_') { e.preventDefault(); zoomAt(W / 2, H / 2, 0.8); }
  else if (e.key === '0') { e.preventDefault(); goHome(); }
});

/* ================= Event kontrol ================= */
on(elZoomIn, 'click', () => zoomAt(W / 2, H / 2, 1.25));
on(elZoomOut, 'click', () => zoomAt(W / 2, H / 2, 0.8));
on(elHome, 'click', goHome);
on(elApply, 'click', applyTransform);
on(elUndo, 'click', undoLast);
on(elReset, 'click', resetAll);

// Pilihan transformasi
// Berpindah jenis TIDAK menghapus riwayat
const TOGGLES = [elUseT, elUseR, elUseF, elUseD];
const PANES = [[elUseT, $('paneT')], [elUseR, $('paneR')], [elUseF, $('paneF')], [elUseD, $('paneD')]];

// Tampilkan hanya panel input
function showPane() {
  PANES.forEach(([box, pane]) => { if (pane) pane.hidden = !(box && box.checked); });
}

// Kolom tambahan refleksi
function showReflParams() {
  const v = elAxis.value;
  if (elReflH) elReflH.hidden = v !== 'vline';
  if (elReflK) elReflK.hidden = v !== 'hline';
  if (elReflP) elReflP.hidden = v !== 'point';
}

TOGGLES.forEach((box) => {
  on(box, 'change', () => {
    if (!box.checked) return;
    setMsg('');
    showPane();
    render();
  });
});

on(elAxis, 'change', () => { showReflParams(); render(); });
// Pratinjau pusat
[elCxR, elCyR, elCxD, elCyD, elRefH, elRefK, elRefA, elRefB].forEach((el) => on(el, 'input', render));

on(elDraw, 'click', () => {
  if (drawMode) finishDraw(); else startDraw();
});

on(elShape, 'change', () => {
  const v = elShape.value;
  if (v === 'custom' && !customPts) {
    // Objek kustom
    startDraw();
    return;
  }
  cancelDraw();
  elShape.value = v; // cancelDraw mengembalikan pilihan lama.
  curShape = v;
  loadObject();
});

window.addEventListener('resize', resize);

/* ================= Inisialisasi ================= */
if (!TOGGLES.some((x) => x && x.checked) && elUseT) elUseT.checked = true;
showPane();
showReflParams();
renderTable();
renderHistory();
resize();