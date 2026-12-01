/* ==========================================================================
   DRONE SHOW PORTRAIT
   Plain JavaScript, one <canvas>, no libraries, nothing leaves your computer.
   Sections: 1 helpers | 2 reading the photo | 3 layout + drone building |
             4 skyline | 5 fireworks | 6 sound | 7 the show (drawing) | 8 UI
   ========================================================================== */
(function () {
'use strict';

const DEFAULT_NAME = 'SORRY BACCHA';
const TOP_LINE = '';            // optional small line of drones above the name (empty = none). Also ?top=<text>   // name written in drones (change with the N button)
const LOOP = 27;                // length of the show loop in seconds

/* ---------- 1. small helpers ---------- */
const clamp = (v, a, b) => (v < a ? a : v > b ? b : v);
const lerp = (a, b, t) => a + (b - a) * t;
const smooth = x => { x = clamp(x, 0, 1); return x * x * (3 - 2 * x); };      // smoothstep
const s5 = x => { x = clamp(x, 0, 1); return x * x * x * (x * (6 * x - 15) + 10); }; // smootherstep
const rnd = (a, b) => a + Math.random() * (b - a);

// seeded random numbers so the skyline stays the same between redraws
function mulberry(seed) {
  return function () {
    seed |= 0; seed = (seed + 0x6D2B79F5) | 0;
    let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
// percentile of a list of numbers (p from 0 to 1)
function pct(list, p) {
  if (!list.length) return 0;
  const a = Float32Array.from(list).sort();
  return a[clamp(Math.floor(p * (a.length - 1)), 0, a.length - 1)];
}
// is point (x,y) inside an oval {cx,cy,rx,ry} (optionally enlarged by k)
function inOval(o, x, y, k) {
  k = k || 1;
  const dx = (x - o.cx) / (o.rx * k), dy = (y - o.cy) / (o.ry * k);
  return dx * dx + dy * dy < 1;
}
// summed-area table so we can average any box of pixels instantly
function integral(arr, w, h) {
  const I = new Float64Array((w + 1) * (h + 1));
  for (let y = 0; y < h; y++) {
    let row = 0;
    for (let x = 0; x < w; x++) {
      row += arr[y * w + x];
      I[(y + 1) * (w + 1) + x + 1] = I[y * (w + 1) + x + 1] + row;
    }
  }
  return I;
}
// sum and pixel count of box [x0..x1] x [y0..y1] (inclusive, clamped)
function boxSum(I, w, h, x0, y0, x1, y1) {
  x0 = clamp(Math.floor(x0), 0, w - 1); x1 = clamp(Math.floor(x1), 0, w - 1);
  y0 = clamp(Math.floor(y0), 0, h - 1); y1 = clamp(Math.floor(y1), 0, h - 1);
  const W1 = w + 1;
  const s = I[(y1 + 1) * W1 + x1 + 1] - I[y0 * W1 + x1 + 1] - I[(y1 + 1) * W1 + x0] + I[y0 * W1 + x0];
  return { s, n: (x1 - x0 + 1) * (y1 - y0 + 1) };
}

// connected pieces of a mask (4-neighbours): returns labels + list of pieces
function components(mask, w, h) {
  const lab = new Int32Array(w * h), list = [], st = new Int32Array(w * h);
  for (let i = 0; i < w * h; i++) {
    if (!mask[i] || lab[i]) continue;
    const id = list.length + 1; let sp = 0; st[sp++] = i; lab[i] = id;
    let area = 0, minx = w, maxx = 0, miny = h, maxy = 0;
    while (sp) {
      const p = st[--sp], x = p % w, y = (p / w) | 0;
      area++;
      if (x < minx) minx = x; if (x > maxx) maxx = x; if (y < miny) miny = y; if (y > maxy) maxy = y;
      if (x > 0 && mask[p - 1] && !lab[p - 1]) { lab[p - 1] = id; st[sp++] = p - 1; }
      if (x < w - 1 && mask[p + 1] && !lab[p + 1]) { lab[p + 1] = id; st[sp++] = p + 1; }
      if (y > 0 && mask[p - w] && !lab[p - w]) { lab[p - w] = id; st[sp++] = p - w; }
      if (y < h - 1 && mask[p + w] && !lab[p + w]) { lab[p + w] = id; st[sp++] = p + w; }
    }
    list.push({ id, area, minx, maxx, miny, maxy });
  }
  return { lab, list };
}

/* ---------- 2. READING ANY PHOTO ---------- */

// 2a. Background removal. Returns a mask (1 = subject) or null when it can't separate.
function segment(g, oval) {
  const data = g.data, w = g.w, h = g.h, n = w * h;
  // collect background samples: top 3 rows + outer 3 columns of the upper 62%
  const idx = [];
  for (let y = 0; y < Math.min(3, h); y++) for (let x = 0; x < w; x++) idx.push(y * w + x);
  const yMax = Math.floor(h * 0.62);
  for (let y = 3; y < yMax; y++) for (let x = 0; x < 3; x++) { idx.push(y * w + x); idx.push(y * w + w - 1 - x); }
  const S = idx.filter(i => data[i * 4 + 3] >= 128);
  if (S.length < 10) return null;
  const px = i => [data[i * 4], data[i * 4 + 1], data[i * 4 + 2]];
  const d2 = (a, b) => (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 + (a[2] - b[2]) ** 2;
  // k-means (k=4, 10 rounds) on the samples, starting from far-apart colours
  const K = 4; const cs = [px(S[0])];
  while (cs.length < K) {
    let best = -1, bd = -1;
    for (const i of S) { const p = px(i); let m = 1e9; for (const c of cs) m = Math.min(m, d2(p, c)); if (m > bd) { bd = m; best = i; } }
    cs.push(px(best));
  }
  const assign = new Int32Array(S.length);
  for (let it = 0; it < 10; it++) {
    const sum = cs.map(() => [0, 0, 0, 0]);
    S.forEach((i, k) => {
      const p = px(i); let b = 0, bd = 1e9;
      cs.forEach((c, ci) => { const d = d2(p, c); if (d < bd) { bd = d; b = ci; } });
      assign[k] = b; const s = sum[b]; s[0] += p[0]; s[1] += p[1]; s[2] += p[2]; s[3]++;
    });
    sum.forEach((s, ci) => { if (s[3]) cs[ci] = [s[0] / s[3], s[1] / s[3], s[2] / s[3]]; });
  }
  const cnt = [0, 0, 0, 0]; for (let k = 0; k < S.length; k++) cnt[assign[k]]++;
  let kept = cs.filter((c, ci) => cnt[ci] >= 0.1 * S.length);   // drop clusters under 10%
  if (!kept.length) kept = [cs[cnt.indexOf(Math.max(...cnt))]];
  // distance of every pixel to the nearest background colour
  const bgd = new Float32Array(n);
  for (let i = 0; i < n; i++) {
    const r = data[i * 4], gg = data[i * 4 + 1], b = data[i * 4 + 2]; let m = 1e9;
    for (const c of kept) { const d = (r - c[0]) ** 2 + (gg - c[1]) ** 2 + (b - c[2]) ** 2; if (d < m) m = d; }
    bgd[i] = Math.sqrt(m);
  }
  const spread = pct(S.map(i => bgd[i]), 0.85);
  const tol = clamp(spread * 1.6 + 16, 24, 72);
  // flood fill from the four borders through background-coloured pixels
  const bg = new Uint8Array(n), stack = new Int32Array(n); let sp = 0;
  const canGo = i => {
    if (bg[i]) return false;
    if (data[i * 4 + 3] < 128) return true;
    if (oval) { const x = i % w, y = (i / w) | 0; if (inOval(oval, x, y)) return false; }  // protected oval
    return bgd[i] < tol;
  };
  const tryPush = i => { if (canGo(i)) { bg[i] = 1; stack[sp++] = i; } };
  for (let x = 0; x < w; x++) { tryPush(x); tryPush((h - 1) * w + x); }
  for (let y = 0; y < h; y++) { tryPush(y * w); tryPush(y * w + w - 1); }
  while (sp) {
    const p = stack[--sp], x = p % w, y = (p / w) | 0;
    if (x > 0) tryPush(p - 1); if (x < w - 1) tryPush(p + 1);
    if (y > 0) tryPush(p - w); if (y < h - 1) tryPush(p + w);
  }
  const subj = new Uint8Array(n);
  for (let i = 0; i < n; i++) subj[i] = (!bg[i] && data[i * 4 + 3] >= 128) ? 1 : 0;
  // keep only the largest connected piece
  const cc = components(subj, w, h);
  if (!cc.list.length) return null;
  let big = cc.list[0]; for (const c of cc.list) if (c.area > big.area) big = c;
  let total = 0;
  for (let i = 0; i < n; i++) { subj[i] = cc.lab[i] === big.id ? 1 : 0; total += subj[i]; }
  const frac = total / n;
  if (frac < 0.05 || frac > 0.92) return null;   // "can't separate"
  return subj;
}

// 2b. Face finding with a colour-based skin test (works for light and dark skin)
function findFace(g, subj) {
  const data = g.data, w = g.w, h = g.h, n = w * h;
  let sy0 = h, sy1 = 0, sc = 0, mc = 0;
  for (let i = 0; i < n; i++) if (subj[i]) {
    const y = (i / w) | 0; if (y < sy0) sy0 = y; if (y > sy1) sy1 = y; sc++;
    const r = data[i * 4], gg = data[i * 4 + 1], b = data[i * 4 + 2];
    mc += Math.max(r, gg, b) - Math.min(r, gg, b);
  }
  if (!sc) return defaultFace(w, h);
  const bw = mc / sc < 16;                      // black-and-white photo?
  const keep = new Uint8Array(n);
  if (!bw) {
    const ys = [], skin = new Uint8Array(n), Yv = new Float32Array(n);
    for (let i = 0; i < n; i++) if (subj[i]) {
      const r = data[i * 4], gg = data[i * 4 + 1], b = data[i * 4 + 2];
      const Y = 0.299 * r + 0.587 * gg + 0.114 * b;
      const Cb = 128 - 0.1687 * r - 0.3313 * gg + 0.5 * b;
      const Cr = 128 + 0.5 * r - 0.4187 * gg - 0.0813 * b;
      if (Y > 30 && Cr > 136 && Cr < 178 && Cb > 80 && Cb < 132 && r > b) { skin[i] = 1; Yv[i] = Y; ys.push(Y); }
    }
    const thr = 0.55 * pct(ys, 0.9);            // drops brown hair
    for (let i = 0; i < n; i++) keep[i] = skin[i] && Yv[i] > thr ? 1 : 0;
  } else {
    const lim = sy0 + 0.7 * (sy1 - sy0), ys = [];
    for (let i = 0; i < n; i++) if (subj[i] && ((i / w) | 0) <= lim) ys.push(0.299 * data[i * 4] + 0.587 * data[i * 4 + 1] + 0.114 * data[i * 4 + 2]);
    const thr = pct(ys, 0.62);
    for (let i = 0; i < n; i++) if (subj[i] && ((i / w) | 0) <= lim && 0.299 * data[i * 4] + 0.587 * data[i * 4 + 1] + 0.114 * data[i * 4 + 2] > thr) keep[i] = 1;
  }
  const cc = components(keep, w, h);
  const minSize = Math.max(30, 0.0004 * n);
  let best = null, bs = 0;
  for (const c of cc.list) {
    if (c.area < minSize) continue;
    const bwid = c.maxx - c.minx + 1, bhei = c.maxy - c.miny + 1;
    const asp = bhei / bwid, fill = c.area / (bwid * bhei);
    let sc2 = Math.sqrt(c.area);
    sc2 *= (asp >= 0.7 && asp <= 3) ? 1 : 0.35;
    sc2 *= fill > 0.4 ? 1 : fill > 0.25 ? 0.6 : 0.3;
    // touching the bottom or two edges usually means a hand/arm/chest; a face in a selfie may touch one side
    const edges = (c.minx === 0) + (c.miny === 0) + (c.maxx === w - 1) + (c.maxy === h - 1);
    if (c.maxy === h - 1 || edges >= 2) sc2 *= 0.12; else if (edges === 1) sc2 *= 0.6;
    if (c.area > 0.45 * n) sc2 *= 0.1;
    const cx = (c.minx + c.maxx) / 2;
    sc2 *= Math.max(0.2, 1 - Math.abs(cx / w - 0.5) * 1.6);                       // centrality
    sc2 *= 1 - 0.6 * clamp((c.miny - sy0) / Math.max(1, sy1 - sy0), 0, 1);       // near top of subject
    if (sc2 > bs) { bs = sc2; best = c; }
  }
  if (!best) return defaultFace(w, h);
  // size the face from the TOP 45% of the blob's rows (before neck / shoulders / hands)
  const rows = Math.max(3, Math.floor(0.45 * (best.maxy - best.miny + 1)));
  const widths = []; let sx = 0, scount = 0;
  for (let y = best.miny; y < best.miny + rows && y < h; y++) {
    let a = w, b = -1;
    for (let x = best.minx; x <= best.maxx; x++) if (cc.lab[y * w + x] === best.id) { if (x < a) a = x; if (x > b) b = x; sx += x; scount++; }
    if (b >= 0) widths.push(b - a + 1);
  }
  let fw = Math.max(6, pct(widths, 0.7));
  // dark / shadowed foreheads make the top rows too narrow: also look at the cheeks (one pass, capped growth)
  const widths2 = [];
  for (let y = best.miny; y < best.miny + Math.floor(1.1 * 1.32 * fw) && y < h; y++) {
    let a = w, b = -1;
    for (let x = best.minx; x <= best.maxx; x++) if (cc.lab[y * w + x] === best.id) { if (x < a) a = x; if (x > b) b = x; }
    if (b >= 0) widths2.push(b - a + 1);
  }
  fw = Math.max(fw, Math.min(fw * 1.35, pct(widths2, 0.85) * 0.95));
  const fh = fw * 1.32;
  const top = best.miny - 0.08 * fw;
  return makeFace(sx / Math.max(1, scount), top + fh / 2, fw, fh);
}
function makeFace(cx, cy, fw, fh) { return { cx, cy, w: fw, h: fh, rx: fw / 2 * 1.06, ry: fh / 2 * 1.06 }; }
function defaultFace(w, h) { const fw = w * 0.22; return makeFace(w / 2, h * 0.3, fw, fw * 1.32); }

// fallback subject: a soft head-and-shoulders shape around the face
function bustOval(g, f) {
  const w = g.w, h = g.h, m = new Uint8Array(w * h);
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
    const hx = (x - f.cx) / (f.w * 0.72), hy = (y - (f.cy - f.h * 0.05)) / (f.h * 0.68);       // head + hair
    const sx = (x - f.cx) / (f.w * 1.65), sy = (y - (f.cy + f.h * 1.9)) / (f.h * 1.0);          // shoulders
    const nk = Math.abs(x - f.cx) < f.w * 0.28 && y > f.cy && y < f.cy + f.h * 1.2;             // neck
    if (hx * hx + hy * hy < 1 || sx * sx + sy * sy < 1 || nk) m[y * w + x] = 1;
  }
  return m;
}

// soft version of the head-and-shoulders shape: returns an alpha map that fades smoothly to 0
function bustSoft(g, f) {
  const w = g.w, h = g.h, a = new Float32Array(w * h);
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
    const hx = (x - f.cx) / (f.w * 0.78), hy = (y - (f.cy - f.h * 0.06)) / (f.h * 0.72);        // head + hair
    const sx = (x - f.cx) / (f.w * 1.7), sy = (y - (f.cy + f.h * 1.9)) / (f.h * 1.15);          // shoulders
    const nx = Math.abs(x - f.cx) / (f.w * 0.34), nk = (y > f.cy && y < f.cy + f.h * 1.3) ? 1 - smooth((nx - 0.8) / 0.4) : 0;
    const v = Math.max(1 - smooth((Math.sqrt(hx * hx + hy * hy) - 0.7) / 0.45), 1 - smooth((Math.sqrt(sx * sx + sy * sy) - 0.7) / 0.45), nk);
    a[y * w + x] = v;
  }
  return a;
}

// average colour of the middle of the face (used to spot a cut-out that is only skin)
function faceColour(g, f) {
  let r = 0, gg = 0, b = 0, n = 0;
  for (let y = Math.max(0, Math.floor(f.cy - f.ry / 2)); y <= Math.min(g.h - 1, f.cy + f.ry / 2); y++)
    for (let x = Math.max(0, Math.floor(f.cx - f.rx / 2)); x <= Math.min(g.w - 1, f.cx + f.rx / 2); x++) { const i = (y * g.w + x) * 4; r += g.data[i]; gg += g.data[i + 1]; b += g.data[i + 2]; n++; }
  return n ? [r / n, gg / n, b / n] : [128, 128, 128];
}

// one full reading pass (segment, find face, segment again with the face protected)
function readPass(g, hint) {
  const w = g.w, h = g.h;
  let face, subj = null, fake = false, alpha = null;
  if (hint) {                                  // a face position was given: trust it
    const fw = hint.w * w; face = makeFace(hint.cx * w, hint.cy * h, fw, fw * 1.32);
    if (!hint.soft) subj = segment(g, { cx: face.cx, cy: face.cy, rx: face.rx * 1.2, ry: face.ry * 1.2 });
  } else {
    const first = segment(g, { cx: 0.5 * w, cy: 0.42 * h, rx: 0.13 * w, ry: 0.18 * h });
    face = findFace(g, first || new Uint8Array(w * h).fill(1));
    subj = segment(g, { cx: face.cx, cy: face.cy, rx: face.rx * 1.2, ry: face.ry * 1.2 });
    if (subj) face = findFace(g, subj);        // the cut-out also helps the face finder ignore the backdrop
  }
  if (subj) {
    // sanity: a real person (hair, shoulders...) is much bigger than just the face; if not, the cut-out leaked
    let cnt = 0, skinish = 0; const fc = faceColour(g, face), d = g.data;
    for (let i = 0; i < subj.length; i++) if (subj[i]) { cnt++; if ((d[i * 4] - fc[0]) ** 2 + (d[i * 4 + 1] - fc[1]) ** 2 + (d[i * 4 + 2] - fc[2]) ** 2 < 4900) skinish++; }
    if (cnt < 3.2 * Math.PI / 4 * face.w * face.h || skinish > 0.5 * cnt) subj = null;
  }
  if (!subj) {                                  // soft head-and-shoulders instead of a hard cut-out
    alpha = bustSoft(g, face); subj = new Uint8Array(w * h); fake = true;
    for (let i = 0; i < subj.length; i++) subj[i] = alpha[i] > 0.04 ? 1 : 0;
  }
  return { g, subj, face, fake, alpha };
}

// 2c. read the photo; for small people (full body / group) crop around the face and read again.
// grab(sx,sy,sw,sh,outW) must return {data,w,h} (RGBA of that part of the original photo)
function analyze(grab, ow, oh, hint) {
  let g = grab(0, 0, ow, oh, 360);
  let res = readPass(g, hint);
  const f = res.face;
  if ((f.h / g.h < 0.24 && f.w / g.w < 0.26) || (hint && f.w / g.w < 0.32)) {   // small person: crop around the face
    const k = ow / g.w;
    let cw = Math.min(ow, 3.6 * f.w * k), ch = Math.min(oh, 3.3 * f.h * k);
    let x0 = clamp(f.cx * k - cw / 2, 0, ow - cw);
    let y0 = clamp((f.cy - f.h / 2) * k - 0.75 * f.h * k, 0, oh - ch);
    g = grab(x0, y0, cw, ch, 360);
    let h2 = null;                             // move the face hint into the crop
    if (hint) h2 = { cx: (hint.cx * ow - x0) / cw, cy: (hint.cy * oh - y0) / ch, w: hint.w * ow / cw, soft: hint.soft };
    res = readPass(g, h2);
  }
  return finalize(res);
}

// 2d-2f. exposure, skin map, bust shape, and lookup tables used when placing drones
function finalize(res) {
  const g = res.g, data = g.data, AW = g.w, AH = g.h, n = AW * AH, subj = res.subj, face = res.face;
  const L0 = new Float32Array(n), vals = [];
  for (let i = 0; i < n; i++) { L0[i] = (0.299 * data[i * 4] + 0.587 * data[i * 4 + 1] + 0.114 * data[i * 4 + 2]) / 255; if (subj[i]) vals.push(L0[i]); }
  const lo = pct(vals, 0.02), hi = pct(vals, 0.985), span = Math.max(hi - lo, 0.05);
  const fv = [];
  for (let i = 0; i < n; i++) if (subj[i] && inOval(face, i % AW, (i / AW) | 0)) fv.push(clamp((L0[i] - lo) / span, 0, 1));
  const f60 = clamp(fv.length ? pct(fv, 0.6) : 0.5, 0.02, 0.98);
  const gamma = Math.log(0.66) / Math.log(f60);          // puts the face's 60th percentile at 0.66
  const R = new Float32Array(n), G = new Float32Array(n), B = new Float32Array(n), L = new Float32Array(n);
  for (let i = 0; i < n; i++) {
    let r = data[i * 4], gg = data[i * 4 + 1], b = data[i * 4 + 2];
    if (subj[i]) {
      const nl = Math.pow(clamp((L0[i] - lo) / span, 0, 1), gamma), k = nl / Math.max(L0[i], 0.01);
      r = Math.min(255, r * k); gg = Math.min(255, gg * k); b = Math.min(255, b * k);   // scale RGB, keeps hue
    }
    R[i] = r; G[i] = gg; B[i] = b; L[i] = (0.299 * r + 0.587 * gg + 0.114 * b) / 255;
  }
  // face average colour (centre half of the face oval)
  let fr = 0, fg = 0, fb = 0, fl = 0, fn = 0;
  for (let y = Math.floor(face.cy - face.ry / 2); y <= face.cy + face.ry / 2; y++)
    for (let x = Math.floor(face.cx - face.rx / 2); x <= face.cx + face.rx / 2; x++) {
      if (x < 0 || y < 0 || x >= AW || y >= AH) continue; const i = y * AW + x;
      if (!subj[i]) continue; fr += R[i]; fg += G[i]; fb += B[i]; fl += L[i]; fn++;
    }
  if (!fn) { fr = 200; fg = 150; fb = 130; fl = 0.6; fn = 1; }
  const faceCol = [fr / fn, fg / fn, fb / fn], FACE_L = Math.max(0.3, fl / fn);
  // skin map + bust shape (straight bottom becomes a gentle curve with rounded shoulders)
  const skin = new Uint8Array(n), bust = new Uint8Array(n), dark = new Uint8Array(n), white = new Uint8Array(n);
  for (let y = 0; y < AH; y++) for (let x = 0; x < AW; x++) {
    const i = y * AW + x; if (!subj[i]) continue;
    const dx = (x - face.cx) / (AW / 2);
    if (y < AH * 0.985 - AH * 0.06 * dx * dx) bust[i] = 1;
    const dist = Math.sqrt((R[i] - faceCol[0]) ** 2 + (G[i] - faceCol[1]) ** 2 + (B[i] - faceCol[2]) ** 2);
    if (dist < 62 && L[i] > 0.6 * FACE_L) skin[i] = 1;
    if (L[i] < FACE_L * 0.38) dark[i] = 1;
    const mx = Math.max(R[i], G[i], B[i]), mn = Math.min(R[i], G[i], B[i]);
    if (L[i] > FACE_L * 1.12 && (mx - mn) / Math.max(mx, 1) < 0.3) white[i] = 1;   // eye-white
  }
  // blurred brightness (3x3) for the hair/clothes line detector
  const Lb = new Float32Array(n);
  for (let y = 0; y < AH; y++) for (let x = 0; x < AW; x++) {
    let s = 0, c = 0;
    for (let yy = Math.max(0, y - 1); yy <= Math.min(AH - 1, y + 1); yy++) for (let xx = Math.max(0, x - 1); xx <= Math.min(AW - 1, x + 1); xx++) { s += L[yy * AW + xx]; c++; }
    Lb[y * AW + x] = s / c;
  }
  return { fake: !!res.fake, alpha: res.alpha, AW, AH, R, G, B, L, Lb, subj, bust, skin, dark, white, face, faceCol, FACE_L,
    IR: integral(R, AW, AH), IG: integral(G, AW, AH), IB: integral(B, AW, AH), IL: integral(L, AW, AH),
    ISkin: integral(skin, AW, AH), IDark: integral(dark, AW, AH), IWhite: integral(white, AW, AH) };
}

/* ---------- 3. LAYOUT + BUILDING THE DRONES ---------- */

// single-stroke drone font: each letter is a list of polylines in a 4x6 box (y down)
const O_ = [[1, 0], [3, 0], [4, 1], [4, 5], [3, 6], [1, 6], [0, 5], [0, 1], [1, 0]];
const P_ = [[0, 6], [0, 0], [3, 0], [4, 1], [4, 2], [3, 3], [0, 3]];
const GLYPHS = {
  A: [[[0, 6], [2, 0], [4, 6]], [[0.7, 4], [3.3, 4]]],
  B: [[[0, 6], [0, 0], [3, 0], [4, 1], [4, 2], [3, 3], [0, 3]], [[3, 3], [4, 4], [4, 5], [3, 6], [0, 6]]],
  C: [[[4, 1], [3, 0], [1, 0], [0, 1], [0, 5], [1, 6], [3, 6], [4, 5]]],
  D: [[[0, 0], [0, 6], [2.5, 6], [4, 4.5], [4, 1.5], [2.5, 0], [0, 0]]],
  E: [[[4, 0], [0, 0], [0, 6], [4, 6]], [[0, 3], [3, 3]]],
  F: [[[4, 0], [0, 0], [0, 6]], [[0, 3], [3, 3]]],
  G: [[[4, 1], [3, 0], [1, 0], [0, 1], [0, 5], [1, 6], [3, 6], [4, 5], [4, 3.5], [2.5, 3.5]]],
  H: [[[0, 0], [0, 6]], [[4, 0], [4, 6]], [[0, 3], [4, 3]]],
  I: [[[1, 0], [3, 0]], [[2, 0], [2, 6]], [[1, 6], [3, 6]]],
  J: [[[4, 0], [4, 5], [3, 6], [1, 6], [0, 5]]],
  K: [[[0, 0], [0, 6]], [[4, 0], [0, 3.5]], [[1.3, 2.6], [4, 6]]],
  L: [[[0, 0], [0, 6], [4, 6]]],
  M: [[[0, 6], [0, 0], [2, 3], [4, 0], [4, 6]]],
  N: [[[0, 6], [0, 0], [4, 6], [4, 0]]],
  O: [O_], P: [P_], Q: [O_, [[2.5, 4.5], [4, 6]]], R: [P_, [[2, 3], [4, 6]]],
  S: [[[4, 1], [3, 0], [1, 0], [0, 1], [0, 2], [1, 3], [3, 3], [4, 4], [4, 5], [3, 6], [1, 6], [0, 5]]],
  T: [[[0, 0], [4, 0]], [[2, 0], [2, 6]]],
  U: [[[0, 0], [0, 5], [1, 6], [3, 6], [4, 5], [4, 0]]],
  V: [[[0, 0], [2, 6], [4, 0]]],
  W: [[[0, 0], [1, 6], [2, 3], [3, 6], [4, 0]]],
  X: [[[0, 0], [4, 6]], [[4, 0], [0, 6]]],
  Y: [[[0, 0], [2, 3], [4, 0]], [[2, 3], [2, 6]]],
  Z: [[[0, 0], [4, 0], [0, 6], [4, 6]]],
  '0': [O_],
  '1': [[[1, 1], [2, 0], [2, 6]], [[1, 6], [3, 6]]],
  '2': [[[0, 1], [1, 0], [3, 0], [4, 1], [4, 2], [0, 6], [4, 6]]],
  '3': [[[0, 1], [1, 0], [3, 0], [4, 1], [4, 2], [3, 3], [1.5, 3]], [[3, 3], [4, 4], [4, 5], [3, 6], [1, 6], [0, 5]]],
  '4': [[[3, 6], [3, 0], [0, 4], [4, 4]]],
  '5': [[[4, 0], [0, 0], [0, 3], [3, 3], [4, 4], [4, 5], [3, 6], [0, 6]]],
  '6': [[[4, 0.5], [3, 0], [1, 0], [0, 1], [0, 5], [1, 6], [3, 6], [4, 5], [4, 4], [3, 3], [0, 3]]],
  '7': [[[0, 0], [4, 0], [1.5, 6]]],
  '8': [[[1, 3], [0, 2], [0, 1], [1, 0], [3, 0], [4, 1], [4, 2], [3, 3], [1, 3], [0, 4], [0, 5], [1, 6], [3, 6], [4, 5], [4, 4], [3, 3]]],
  '9': [[[4, 3], [1, 3], [0, 2], [0, 1], [1, 0], [3, 0], [4, 1], [4, 5], [3, 6], [1, 6]]],
  '-': [[[1, 3], [3, 3]]],
  '!': [[[2, 0], [2, 4.2]], [[2, 6], [2, 6]]],
  '.': [[[2, 6], [2, 6]]],
  '\u2665': [[[2, 6], [0, 3], [0, 1], [1, 0], [2, 1], [3, 0], [4, 1], [4, 3], [2, 6]]]
};

// spatial hash: quickly ask "is there a drone closer than d to this spot?"
class Hash {
  constructor(c) { this.c = c; this.m = new Map(); }
  add(x, y) { const k = Math.floor(x / this.c) * 100003 + Math.floor(y / this.c); let a = this.m.get(k); if (!a) this.m.set(k, a = []); a.push(x, y); }
  near(x, y, d) {
    const c = this.c, d2 = d * d;
    for (let i = Math.floor((x - d) / c); i <= Math.floor((x + d) / c); i++)
      for (let j = Math.floor((y - d) / c); j <= Math.floor((y + d) / c); j++) {
        const a = this.m.get(i * 100003 + j); if (!a) continue;
        for (let k = 0; k < a.length; k += 2) { const dx = a[k] - x, dy = a[k + 1] - y; if (dx * dx + dy * dy < d2) return true; }
      }
    return false;
  }
}

// where the portrait and name sit on screen
const TOPTEXT = (new URLSearchParams(typeof location !== 'undefined' ? location.search : '').get('top') ?? TOP_LINE).toUpperCase().slice(0, 24);
function computeLayout(model, W, H, name) {
  const baseH = Math.min(H * 0.06, W * 0.1), textH = name ? baseH * (TOPTEXT ? 1.9 : 1) : 0, gap = name ? H * 0.02 : 0;
  const horizon = H * 0.965;
  const room = horizon - H * (W > H ? 0.14 : 0.11);
  const scale = Math.min(W * 0.9 / model.AW, (room - textH - gap) / model.AH);
  const pw = model.AW * scale, ph = model.AH * scale;
  const spare = room - ph - gap - textH;
  let top = W > H ? spare - H * 0.04 : spare * 0.45;
  top = Math.max(top, H * 0.025);
  return { textH, baseH, gap, horizon, scale, pw, ph, top, x0: (W - pw) / 2 };
}

// colour recipe: bright "ASCII-art portrait" colours from a photo colour
function tint(r, g, b) {
  let c = [r * 1.35 + 30, g * 1.35 + 20, b * 1.35 + 25];
  const m = (c[0] + c[1] + c[2]) / 3;
  c = c.map(v => Math.max(0, m + (v - m) * 1.45));
  const mx = Math.max(c[0], c[1], c[2]) || 1;
  return c.map(v => v * 255 / mx);
}
function skinColour(r, g, b, L) { const c = tint(r, g, b), v = Math.min(1, 0.5 + 0.7 * Math.pow(L, 0.9)); return c.map(x => x * v); }
function lineColour(r, g, b) { return tint(r, g, b).map(x => x * 0.7 + 255 * 0.3); }
function rgbOf(c) { return 'rgb(' + (c[0] | 0) + ',' + (c[1] | 0) + ',' + (c[2] | 0) + ')'; }
function toWhite(c) { return [c[0] + (255 - c[0]) * 0.7, c[1] + (255 - c[1]) * 0.7, c[2] + (255 - c[2]) * 0.7]; }

// build every drone for the current window size
function buildShow(model, W, H, name) {
  const lay = computeLayout(model, W, H, name);
  const { scale, x0, top, pw, ph } = lay;
  const { AW, AH, face, FACE_L } = model;
  const sx = ax => x0 + ax * scale, sy = ay => top + ay * scale;

  // spacing between drones from the amount of skin
  let skinArea = 0;
  for (let y = 0; y < AH; y++) for (let x = 0; x < AW; x++) { const i = y * AW + x; if (model.bust[i] && (model.skin[i] || inOval(face, x, y))) skinArea++; }
  // clearer portrait: more drones (3400 instead of 2400) and a slightly smaller minimum spacing
  const sp = Math.max(4.4, Math.sqrt(skinArea * scale * scale / (3400 * 0.62 * clamp(pw / 900, 0.6, 1))));
  const rad = Math.max(1, Math.round(sp / scale * 0.4));
  const hash = new Hash(sp), drones = [];

  const patch = (ax, ay, r) => {
    const x0p = ax - r, x1p = ax + r, y0p = ay - r, y1p = ay + r;
    const a = boxSum(model.IR, AW, AH, x0p, y0p, x1p, y1p), n = a.n;
    return { r: a.s / n, g: boxSum(model.IG, AW, AH, x0p, y0p, x1p, y1p).s / n, b: boxSum(model.IB, AW, AH, x0p, y0p, x1p, y1p).s / n,
      L: boxSum(model.IL, AW, AH, x0p, y0p, x1p, y1p).s / n,
      skin: boxSum(model.ISkin, AW, AH, x0p, y0p, x1p, y1p).s / n,
      dark: boxSum(model.IDark, AW, AH, x0p, y0p, x1p, y1p).s / n };
  };
  const fade = ay => 0.3 + 0.7 * smooth((AH * 0.985 - ay) / (AH * 0.2));   // bottom dissolves
  const faceTop = face.cy - face.h / 2;
  const headTop = (() => { for (let y = 0; y < AH; y++) for (let x = 0; x < AW; x++) if (model.bust[y * AW + x]) return y; return 0; })();

  const addDrone = (ax, ay, col, extra) => {
    const soft = model.alpha ? model.alpha[clamp(Math.floor(ay), 0, AH - 1) * AW + clamp(Math.floor(ax), 0, AW - 1)] : 1;
    const d = { tx: sx(ax), ty: sy(ay), r: col[0], g: col[1], b: col[2], fa: fade(ay) * soft, d: Math.random() * 0.22, sway: 0, blink: false, hidden: false, ay };
    Object.assign(d, extra || {});
    d.c1 = rgbOf(col); d.c2 = rgbOf(toWhite(col));
    hash.add(d.tx, d.ty); drones.push(d);
    return d;
  };
  // hair sway weight for dark, non-face drones
  const swayWeight = (ax, ay) => {
    const down = clamp((ay - headTop) / Math.max(1, AH - headTop), 0, 1);
    const dd = Math.sqrt(((ax - face.cx) / face.rx) ** 2 + ((ay - face.cy) / face.ry) ** 2) - 1;
    return down * smooth(dd / 0.6);
  };
  const colourFor = (p, isSkin) => isSkin ? skinColour(p.r, p.g, p.b, p.L) : lineColour(p.r, p.g, p.b);

  // 1) SILHOUETTE: drones spaced along the real edge against the background
  const edge = [];
  for (let y = 0; y < AH; y++) for (let x = 0; x < AW; x++) {
    const i = y * AW + x; if (!model.bust[i]) continue;
    if ((x > 0 && !model.subj[i - 1]) || (x < AW - 1 && !model.subj[i + 1]) || (y > 0 && !model.subj[i - AW]) || (y < AH - 1 && !model.subj[i + AW])) edge.push([x, y]);
  }
  const cxm = face.cx, cym = AH * 0.55;
  edge.sort((a, b) => Math.atan2(a[1] - cym, a[0] - cxm) - Math.atan2(b[1] - cym, b[0] - cxm));
  for (const e of (model.fake ? [] : edge)) {    // no outline along a made-up oval
    const px = sx(e[0] + 0.5), py = sy(e[1] + 0.5);
    if (hash.near(px, py, 0.92 * sp)) continue;
    // colour from a point 2.2*rad inside the edge (no bright rim)
    let vx = 0, vy = 0;
    for (let k = 0; k < 8; k++) {
      const a = k * Math.PI / 4, qx = Math.round(e[0] + Math.cos(a) * 2.2 * rad), qy = Math.round(e[1] + Math.sin(a) * 2.2 * rad);
      if (qx >= 0 && qy >= 0 && qx < AW && qy < AH && model.bust[qy * AW + qx]) { vx += Math.cos(a); vy += Math.sin(a); }
    }
    const vl = Math.hypot(vx, vy) || 1;
    const ix = clamp(e[0] + vx / vl * 2.2 * rad, 0, AW - 1), iy = clamp(e[1] + vy / vl * 2.2 * rad, 0, AH - 1);
    const p = patch(ix, iy, rad);
    const isSkin = model.skin[e[1] * AW + e[0]] || inOval(face, e[0], e[1]);
    const col = colourFor(p, isSkin);
    const dr = addDrone(e[0], e[1], col);
    if (!isSkin && p.L < FACE_L * 0.62) dr.sway = swayWeight(e[0], e[1]);
  }

  // 2) SKIN FILL: clean even hex grid, only on the face or skin
  const rowStep = sp * 0.866, eyeTop = faceTop + 0.12 * face.h, eyeBot = faceTop + 0.5 * face.h;
  for (let row = 0, yy = top; yy < top + ph; row++, yy += rowStep) {
    for (let xx = x0 + (row % 2 ? sp / 2 : 0); xx < x0 + pw; xx += sp) {
      const ax = (xx - x0) / scale, ay = (yy - top) / scale;
      const ix = Math.floor(ax), iy = Math.floor(ay);
      if (ix < 0 || iy < 0 || ix >= AW || iy >= AH || !model.bust[iy * AW + ix]) continue;
      if (hash.near(xx, yy, 0.62 * sp)) continue;
      const p = patch(ax, ay, rad);
      const onFace = inOval(face, ax, ay);
      if (!onFace && p.skin <= 0.5) continue;
      let gap = false, eyeish = false;
      if (onFace) {
        const loc = boxSum(model.IL, AW, AH, ax - 8, ay - 8, ax + 8, ay + 8); const locAvg = loc.s / loc.n;
        // lips keep their drones (reddish and saturated)
        const mx = Math.max(p.r, p.g, p.b), mn = Math.min(p.r, p.g, p.b), sat = mx ? (mx - mn) / mx : 0;
        let hue = 0;
        if (mx > mn) { const dd = mx - mn; hue = mx === p.r ? ((p.g - p.b) / dd) % 6 : mx === p.g ? (p.b - p.r) / dd + 2 : (p.r - p.g) / dd + 4; hue *= 60; if (hue < 0) hue += 360; }
        const lips = (hue < 15 || hue > 335) && sat > 0.3;
        if (p.dark > 0.42) gap = true;
        if (!lips && p.L < 0.7 * locAvg) gap = true;
        if (p.L < FACE_L * 0.5) gap = true;
        // eye region: both dark and eye-white pixels nearby
        if (ay > eyeTop && ay < eyeBot) {
          const R3 = rad * 3;
          eyeish = boxSum(model.IDark, AW, AH, ax - R3, ay - R3, ax + R3, ay + R3).s >= 2 && boxSum(model.IWhite, AW, AH, ax - R3, ay - R3, ax + R3, ay + R3).s >= 2;
        }
      }
      const skinCol = skinColour(model.faceCol[0], model.faceCol[1], model.faceCol[2], FACE_L);
      if (gap) {
        if (eyeish) addDrone(ax, ay, skinCol, { hidden: true, blink: true });   // hidden eyelid drone
        continue;
      }
      addDrone(ax, ay, skinColour(p.r, p.g, p.b, p.L), { blink: eyeish });
    }
  }

  // 3) HAIR + CLOTHES as LINES: follow the strongest brightness gradients
  const cand = [];
  for (let y = 1; y < AH - 1; y++) for (let x = 1; x < AW - 1; x++) {
    const i = y * AW + x;
    if (!model.bust[i] || model.skin[i] || inOval(face, x, y)) continue;
    const gx = model.Lb[i + 1] - model.Lb[i - 1], gy = model.Lb[i + AW] - model.Lb[i - AW];
    cand.push([Math.abs(gx) + Math.abs(gy), x, y]);
  }
  const cut = pct(cand.map(c => c[0]), 0.45);     // more hair/clothes lines
  const strong = cand.filter(c => c[0] > cut).sort((a, b) => b[0] - a[0]);
  for (const c of strong) {
    const px = sx(c[1] + 0.5), py = sy(c[2] + 0.5);
    if (hash.near(px, py, 0.9 * sp)) continue;
    const p = patch(c[1], c[2], rad);
    const dr = addDrone(c[1], c[2], lineColour(p.r, p.g, p.b));
    if (p.L < FACE_L * 0.62) dr.sway = swayWeight(c[1], c[2]);
  }

  // THE TEXT: single-stroke drone letters, evenly spaced along each stroke (top line "SORRY" above the name)
  const nameStr = (name || '').toUpperCase().slice(0, 24);
  const textDrones = [];
  const writeLine = (str, u, yTop) => {
    const chars = Array.from(str), units = chars.length * 4 + (chars.length - 1) * 1.6;
    if (units * u > W * 0.82) u = W * 0.82 / units;
    const startX = (W - units * u) / 2, baseY = yTop, step = 0.78 * u, pts = [];
    chars.forEach((ch, ci) => {
      const strokes = GLYPHS[ch]; if (!strokes) return;
      const ox = startX + ci * 5.6 * u;
      for (const stroke of strokes) {
        const P = stroke.map(q => [ox + q[0] * u, baseY + q[1] * u]);
        const put = (x, y) => { for (const q of pts) if (Math.hypot(q[0] - x, q[1] - y) < 0.7 * step) return; pts.push([x, y]); };
        put(P[0][0], P[0][1]);
        let carry = 0;
        for (let k = 1; k < P.length; k++) {
          const ax = P[k - 1][0], ay = P[k - 1][1], bx = P[k][0], by = P[k][1], len = Math.hypot(bx - ax, by - ay);
          let pos = step - carry;
          while (pos <= len) { put(ax + (bx - ax) * pos / len, ay + (by - ay) * pos / len); pos += step; }
          carry = len - (pos - step);
        }
        put(P[P.length - 1][0], P[P.length - 1][1]);
      }
    });
    for (const q of pts) textDrones.push(q);
  };
  if (nameStr) {
    const blockTop = top + ph + lay.gap, u = lay.baseH / 6;
    writeLine(nameStr, u, blockTop + lay.textH - lay.baseH);               // the name sits at the bottom of the block
    if (TOPTEXT) writeLine(TOPTEXT, u * 0.55, blockTop);                   // small line above it
    for (const q of textDrones) {
      const col = [255, 196, 140];
      drones.push({ tx: q[0], ty: q[1], r: 255, g: 196, b: 140, fa: 1, d: Math.random() * 0.22, sway: 0, blink: false, hidden: false, ay: 0, c1: rgbOf(col), c2: rgbOf(toWhite(col)) });
    }
  }

  // LAUNCH SPOTS: behind the skyline, sorted left to right by target x, 10 rows
  const N = drones.length, cols = Math.max(1, Math.ceil(N / 10));
  const byX = drones.slice().sort((a, b) => a.tx - b.tx);
  byX.forEach((d, k) => { const col = Math.floor(k / 10), row = k % 10; d.lx = W * 0.06 + col / cols * W * 0.88; d.ly = H * 0.975 + row * H * 0.0016; });

  // GLOBE: Fibonacci sphere; each drone gets the sphere point at the same place in the picture
  const sphere = [], ga = Math.PI * (3 - Math.sqrt(5));
  for (let i = 0; i < N; i++) { const y = 1 - 2 * (i + 0.5) / N, r = Math.sqrt(Math.max(0, 1 - y * y)), th = i * ga; sphere.push([r * Math.cos(th), y, r * Math.sin(th)]); }
  const dByY = drones.slice().sort((a, b) => a.ty - b.ty);
  const bands = Math.max(1, Math.round(Math.sqrt(N) / 1.4));
  for (let b = 0; b < bands; b++) {
    const a0 = Math.floor(b * N / bands), a1 = Math.floor((b + 1) * N / bands);
    const ds = dByY.slice(a0, a1).sort((p, q) => p.tx - q.tx), ss = sphere.slice(a0, a1).sort((p, q) => p[0] - q[0]);
    ds.forEach((d, k) => { d.gx = ss[k][0]; d.gy = ss[k][1]; d.gz = ss[k][2]; });
  }
  const blockH = ph + lay.gap + lay.textH;
  const faceBottom = { x: sx(face.cx), y: sy(face.cy + face.h / 2) };
  return { drones, lay, sp, R: Math.max(1.9, sp * 0.3), gcx: x0 + pw / 2, gcy: top + 0.47 * blockH,
    gR: 0.4 * Math.min(pw, blockH), faceBottom, ph, W, H,
    skinCol: skinColour(model.faceCol[0], model.faceCol[1], model.faceCol[2], FACE_L),
    // screen box of the portrait (+ padding) and of the face, used to keep fireworks away
    box: { x0: x0 - Math.min(W, H) * 0.1, x1: x0 + pw + Math.min(W, H) * 0.1, y0: top - Math.min(W, H) * 0.1, y1: top + blockH + Math.min(W, H) * 0.1 },
    faceBox: { cx: sx(face.cx), cy: sy(face.cy), rx: face.rx * scale * 2.2, ry: face.ry * scale * 2.2 } };
}

/* ---------- 4. THE CITY SKYLINE (pre-rendered once) ---------- */
function makeSkyline(W, H, dpr) {
  const c = document.createElement('canvas'); c.width = Math.round(W * dpr); c.height = Math.round(H * dpr);
  const x = c.getContext('2d'); x.scale(dpr, dpr);
  const rand = mulberry(20260101), base = H * 0.965;
  // faint city glow behind the buildings
  const gr = x.createLinearGradient(0, H * 0.8, 0, base);
  gr.addColorStop(0, 'rgba(70,35,90,0)'); gr.addColorStop(1, 'rgba(90,45,80,0.45)');
  x.fillStyle = gr; x.fillRect(0, H * 0.8, W, base - H * 0.8);
  const wk = clamp(W / 1100, 0.45, 1);
  let cx = 0;
  while (cx < W) {
    const bw = (18 + rand() * 55) * wk, bh = H * (0.03 + rand() * rand() * (W > H ? 0.10 : 0.07));
    x.fillStyle = '#030306'; x.fillRect(cx, base - bh, bw + 1, bh);
    if (rand() < 0.12) x.fillRect(cx + bw / 2 - 1, base - bh - H * 0.025, 2, H * 0.025);   // antenna
    for (let wy = base - bh + 4; wy < base - 4; wy += 7)       // windows on a 6x7 grid
      for (let wx = cx + 3; wx < cx + bw - 3; wx += 6)
        if (rand() < 0.06) { x.fillStyle = 'rgba(255,' + Math.round(190 + rand() * 50) + ',120,' + (0.25 + rand() * 0.35).toFixed(2) + ')'; x.fillRect(wx, wy, 2, 2); }
    cx += bw;
  }
  x.fillStyle = '#000'; x.fillRect(0, base, W, H - base);   // solid black below the base
  return c;
}

/* ---------- 5. FIREWORKS ---------- */
const PALETTE = [[0, 30], [45, 55], [120, 160], [190, 210], [280, 320], [330, 350]];
function newFW() { return { rockets: [], bursts: [], flashes: [], timer: 0.6 }; }

function spawnRocket(S, fw, silent) {
  const m = Math.min(S.W, S.H), B = S.built;
  let tx = 0, ty = 0, ok = false;
  for (let k = 0; k < 30 && !ok; k++) {                       // re-pick to avoid the portrait box
    tx = rnd(0.04, 0.96) * S.W; ty = rnd(0.08, 0.8) * S.H * 0.965;
    ok = !B || !(tx > B.box.x0 && tx < B.box.x1 && ty > B.box.y0 && ty < B.box.y1);
  }
  if (!ok && B) ok = !inOval(B.faceBox, tx, ty);              // narrow phones: at least keep off the face
  if (!ok) return;
  const dur = rnd(0.9, 1.5);
  fw.rockets.push({ sx: clamp(tx + rnd(-0.06, 0.06) * S.W, 0, S.W), sy: S.H * 0.965, tx, ty, dur, age: 0, silent });
  if (!silent) Sound.launch(tx, dur);
}

function makeBurst(S, fw, x, y, silent) {
  const m = Math.min(S.W, S.H), count = Math.floor(rnd(110, 190)), v0 = m * rnd(0.2, 0.32);
  const pal = PALETTE[Math.floor(Math.random() * PALETTE.length)];
  const ringN = Math.round(count * 0.3), spin = Math.random() * 6.283, sparks = [];
  let willows = 0;
  for (let i = 0; i < count; i++) {
    const roll = i / count;
    let sparkSpeed, ang, life, drag, gold = false;
    if (roll < 0.3) { ang = spin + i / ringN * 6.283; sparkSpeed = v0; life = rnd(1.3, 2.2); drag = 1.1; }          // ring
    else if (roll < 0.48) { ang = Math.random() * 6.283; sparkSpeed = v0 * (0.3 + 0.7 * Math.sqrt(Math.random())); life = rnd(2.6, 3.6); drag = 1.6; gold = true; willows++; }  // gold willow
    else { ang = Math.random() * 6.283; sparkSpeed = v0 * (0.25 + 0.75 * Math.sqrt(Math.random())); life = rnd(1.3, 2.2); drag = 1.1; }
    sparks.push({ x, y, vx: Math.cos(ang) * sparkSpeed, vy: Math.sin(ang) * sparkSpeed, age: 0, max: life, drag, gold, h: lerp(pal[0], pal[1], Math.random()) });
  }
  fw.bursts.push({ sparks });
  fw.flashes.push({ x, y, age: 0 });
  if (!silent) Sound.burst(x, willows > 0 && Math.random() < 0.2, Math.random() < 0.35);
}

function updateFW(S, fw, dt, t, silent) {
  fw.timer -= dt;
  if (fw.timer <= 0) {
    spawnRocket(S, fw, silent);
    const busy = t >= 6 && t <= 20;
    if (busy && Math.random() < 0.25) spawnRocket(S, fw, silent);
    fw.timer = busy ? rnd(0.3, 0.8) : rnd(0.9, 2.2);
  }
  for (let i = fw.rockets.length - 1; i >= 0; i--) {
    const r = fw.rockets[i]; r.age += dt;
    if (r.age >= r.dur) { makeBurst(S, fw, r.tx, r.ty, r.silent); fw.rockets.splice(i, 1); }
  }
  const g = S.H * 0.09;
  for (let i = fw.bursts.length - 1; i >= 0; i--) {
    const b = fw.bursts[i];
    for (let k = b.sparks.length - 1; k >= 0; k--) {
      const s = b.sparks[k]; s.age += dt;
      if (s.age >= s.max) { b.sparks.splice(k, 1); continue; }
      const f = Math.exp(-s.drag * dt); s.vx *= f; s.vy = s.vy * f + g * dt; s.x += s.vx * dt; s.y += s.vy * dt;
    }
    if (!b.sparks.length) fw.bursts.splice(i, 1);
  }
  for (let i = fw.flashes.length - 1; i >= 0; i--) { fw.flashes[i].age += dt; if (fw.flashes[i].age > 0.6) fw.flashes.splice(i, 1); }
}

function drawFW(S, c, fw) {
  c.save(); c.globalCompositeOperation = 'lighter'; c.lineCap = 'round'; c.lineWidth = 1.8;
  const m = Math.min(S.W, S.H);
  for (const f of fw.flashes) {                                    // soft flash at each burst
    const a = 0.22 * (1 - f.age / 0.6), rr = 0.32 * m, gr = c.createRadialGradient(f.x, f.y, 0, f.x, f.y, rr);
    gr.addColorStop(0, 'rgba(255,230,200,' + a.toFixed(3) + ')'); gr.addColorStop(1, 'rgba(255,230,200,0)');
    c.fillStyle = gr; c.fillRect(f.x - rr, f.y - rr, rr * 2, rr * 2);
  }
  c.strokeStyle = 'rgba(255,220,180,0.8)';
  for (const r of fw.rockets) {                                    // rising streak (ease-out)
    const u = clamp(r.age / r.dur, 0, 1), e = 1 - (1 - u) * (1 - u), e0 = 1 - (1 - Math.max(0, u - 0.05)) * (1 - Math.max(0, u - 0.05));
    c.beginPath(); c.moveTo(lerp(r.sx, r.tx, e0), lerp(r.sy, r.ty, e0)); c.lineTo(lerp(r.sx, r.tx, e), lerp(r.sy, r.ty, e)); c.stroke();
  }
  for (const b of fw.bursts) for (const s of b.sparks) {
    const k = s.age / s.max; let a = Math.pow(1 - k, 1.5);
    if (k > 0.6) a *= 0.6 + 0.4 * Math.sin(40 * s.age);            // crackling
    c.strokeStyle = s.gold ? 'rgba(255,200,120,' + a.toFixed(3) + ')' : 'hsla(' + s.h.toFixed(0) + ',100%,64%,' + a.toFixed(3) + ')';
    c.beginPath(); c.moveTo(s.x - s.vx * 0.07, s.y - s.vy * 0.07); c.lineTo(s.x, s.y); c.stroke();
  }
  c.restore();
}

/* ---------- 6. FIRECRACKER SOUND (Web Audio, synthesized live) ---------- */
const Sound = (function () {
  let ac = null, master = null, noiseBuf = null, on = false;
  function init() {
    if (ac) return true;
    const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return false;
    ac = new AC();
    const comp = ac.createDynamicsCompressor(); comp.threshold.value = -16; comp.ratio.value = 6;
    master = ac.createGain(); master.gain.value = 0.7; master.connect(comp); comp.connect(ac.destination);
    noiseBuf = ac.createBuffer(1, ac.sampleRate * 2, ac.sampleRate);          // 2 s of white noise
    const d = noiseBuf.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
    return true;
  }
  // output node panned left/right by screen position
  function out(x) {
    if (!ac.createStereoPanner) return master;
    const p = ac.createStereoPanner(); p.pan.value = clamp((x / Math.max(1, window.innerWidth)) * 2 - 1, -1, 1) * 0.85; p.connect(master); return p;
  }
  function env(g, when, peak, dur, attack) {
    g.gain.setValueAtTime(0.0001, when); g.gain.linearRampToValueAtTime(peak, when + attack);
    g.gain.exponentialRampToValueAtTime(0.0001, when + dur);
  }
  function tone(f0, f1, dur, peak, when, o, attack) {
    const os = ac.createOscillator(), g = ac.createGain(); os.type = 'sine';
    os.frequency.setValueAtTime(f0, when); os.frequency.exponentialRampToValueAtTime(f1, when + dur);
    env(g, when, peak, dur, attack || 0.004); os.connect(g); g.connect(o); os.start(when); os.stop(when + dur + 0.05);
  }
  function noise(type, f0, f1, dur, peak, when, o, q, attack) {
    const s = ac.createBufferSource(); s.buffer = noiseBuf; s.loop = true;
    const f = ac.createBiquadFilter(); f.type = type; f.frequency.setValueAtTime(f0, when); f.frequency.exponentialRampToValueAtTime(f1, when + dur);
    if (q) f.Q.value = q;
    const g = ac.createGain(); env(g, when, peak, dur, attack || 0.003);
    s.connect(f); f.connect(g); g.connect(o); s.start(when, Math.random() * 1.5); s.stop(when + dur + 0.05);
  }
  return {
    get on() { return on; },
    set(v) { if (v && !init()) return false; on = v; if (on && ac.state === 'suspended') ac.resume(); return on; },
    launch(x, dur) {
      if (!on || Math.random() > 0.55) return;
      const o = out(x), t0 = ac.currentTime;
      tone(rnd(700, 1000), rnd(1800, 2700), dur, 0.035, t0, o, 0.15);          // whistle
      noise('bandpass', 2500, 5000, dur, 0.05, t0, o, 1.2, 0.15);              // hiss
    },
    burst(x, willow, crackle) {
      if (!on) return;
      const far = Math.random(), delay = 0.04 + far * 0.18, gs = 1 - 0.55 * far, o = out(x), t0 = ac.currentTime + delay;
      tone(95, 38, 0.45, 0.55 * gs, t0, o);                                    // thump
      noise('lowpass', 1200, 160, rnd(1.2, 2), 0.4 * gs, t0, o, 0.7, 0.01);    // rumble
      noise('highpass', 1800, 1800, 0.12, 0.35 * gs, t0, o, 0.7, 0.002);       // crack
      if (willow || crackle) {                                                 // crackling pops
        const n = Math.floor(rnd(26, 56)), start = t0 + (willow ? 1.4 : 0.8);
        for (let i = 0; i < n; i++) noise('highpass', rnd(2500, 6000), rnd(2500, 6000), rnd(0.012, 0.032), rnd(0.05, 0.14) * gs, start + Math.random() * 1.1, o, 0.7, 0.001);
      }
    }
  };
})();

/* ---------- 7. THE SHOW: timing, drawing ---------- */
const S = { W: 0, H: 0, dpr: 1, models: [], idx: 0, model: null, built: null, sky: null, name: DEFAULT_NAME, clock: 0 };

// where is drone d at time t? returns x, y, alpha in out[]
function droneAt(d, t, F, out) {
  const q = (t0, t1) => s5(((t - t0) / (t1 - t0) - d.d) / (1 - d.d));
  let x, y, a;
  const globe = () => {
    const gx = d.gx * F.c + d.gz * F.s, gz = -d.gx * F.s + d.gz * F.c, p = 1 / (1.6 - gz * 0.5);
    return [F.B.gcx + gx * F.B.gR * p * 1.25, F.B.gcy + d.gy * F.B.gR * p * 1.25, 0.35 + 0.65 * (gz + 1) / 2];
  };
  const target = () => {                                           // portrait spot, breathing + hair sway
    let tx = F.pivx + (d.tx - F.pivx) * F.k, ty = F.pivy + (d.ty - F.pivy) * F.k + F.lift;
    if (d.sway) { const w = d.sway; tx += w * (3.4 * Math.sin(1.1 * t - d.ty * 0.011) + Math.sin(2.3 * t + d.ty * 0.03)) + w * (d.tx < F.pivx ? -1 : 1) * 1.1 * Math.sin(0.55 * t - d.ty * 0.0055); ty += w * 0.6 * Math.sin(1.1 * t - d.ty * 0.011 + 1.3); }
    return [tx, ty];
  };
  let pa = d.fa;                                                    // portrait brightness (with blink)
  let bl = 0;
  if (d.blink && F.blink > 0) bl = F.blink;
  if (d.hidden) pa = d.fa * bl;
  if (t < 1.2) { x = d.lx; y = d.ly; a = 0.5 * s5((t - d.d * 2.5) / 0.5); }
  else if (t < 4) { const G = globe(), k = q(1.2, 4); x = lerp(d.lx, G[0], k); y = lerp(d.ly, G[1], k); a = lerp(0.5, G[2], k); }
  else if (t < 4.8) { const G = globe(); x = G[0]; y = G[1]; a = G[2]; }
  else if (t < 8.3) { const G = globe(), T = target(), k = q(4.8, 8.3); x = lerp(G[0], T[0], k); y = lerp(G[1], T[1], k); a = lerp(G[2], pa, k); }
  else if (t < 19.3) { const T = target(); x = T[0]; y = T[1]; a = pa; }
  else if (t < 22.8) { const G = globe(), T = target(), k = q(19.3, 22.8); x = lerp(T[0], G[0], k); y = lerp(T[1], G[1], k); a = lerp(pa, G[2], k); }
  else if (t < 26.2) { const G = globe(), k = q(22.8, 26.2); x = lerp(G[0], d.lx, k); y = lerp(G[1], d.ly, k); a = lerp(G[2], 0.5, k); }
  else { x = d.lx; y = d.ly; a = 0.5; }
  if (t > 26) a *= 1 - s5(t - 26);                                  // lights fade out 26-27 s
  out[0] = x; out[1] = y; out[2] = a; out[3] = bl;
}

function drawDrones(c, t, noBlink) {
  const B = S.built; if (!B) return;
  // globe rotation: exactly one turn each time it forms
  const phi = 2 * Math.PI * (s5((t - 1.5) / 6.5) + s5((t - 19.6) / 6.5));
  const br = Math.sin(2 * Math.PI * t / 4.8);
  // blinking (only while the portrait is held)
  let blink = 0;
  if (!noBlink && t >= 8.3 && t <= 19.3) {
    const T = t % 15.5;
    for (const st of [1.2, 5.1, 5.45, 9.6, 13.4]) { const u = (T - st) / 0.26; if (u >= 0 && u <= 1) blink = Math.max(blink, Math.pow(Math.sin(Math.PI * u), 0.7)); }
  }
  const F = { c: Math.cos(phi), s: Math.sin(phi), B, k: 1 + 0.007 * br, lift: -0.003 * B.ph * (0.5 + 0.5 * br), pivx: B.faceBottom.x, pivy: B.faceBottom.y, blink };
  const out = [0, 0, 0, 0], R = B.R, R2 = R * 0.58, TAU = Math.PI * 2;
  for (const d of B.drones) {
    droneAt(d, t, F, out);
    const a = out[2]; if (a < 0.015) continue;
    c.globalAlpha = Math.min(1, a);
    let c1 = d.c1, c2 = d.c2;
    if (d.blink && !d.hidden && out[3] > 0) {                       // eye drones fade to skin colour
      const b = out[3], sc = B.skinCol, col = [lerp(d.r, sc[0], b), lerp(d.g, sc[1], b), lerp(d.b, sc[2], b)];
      c1 = rgbOf(col); c2 = rgbOf(toWhite(col));
    }
    c.fillStyle = c1; c.beginPath(); c.arc(out[0], out[1], R, 0, TAU); c.fill();      // solid dot
    c.fillStyle = c2; c.beginPath(); c.arc(out[0], out[1], R2, 0, TAU); c.fill();     // bright centre
  }
  c.globalAlpha = 1;
}

// paint one complete frame onto a 2D context (already scaled to CSS pixels)
function renderScene(c, t, fw, noBlink) {
  const W = S.W, H = S.H, hor = H * 0.965;
  const sky = c.createLinearGradient(0, 0, 0, hor);               // night sky, repainted every frame
  sky.addColorStop(0, '#010207'); sky.addColorStop(1, '#0a0b1a');
  c.fillStyle = sky; c.fillRect(0, 0, W, H);
  drawFW(S, c, fw);                                                 // fireworks behind the drones
  drawDrones(c, t, noBlink);
  if (S.sky) c.drawImage(S.sky, 0, 0, W, H);                       // skyline on top of everything
}

/* ---------- 8. UI + main loop ---------- */
if (typeof document === 'undefined') { module.exports = { segment, findFace, analyze, readPass, finalize, buildShow }; return; }

const cv = document.getElementById('c'), ctx = cv.getContext('2d');
const welcome = document.getElementById('welcome'), bar = document.getElementById('bar'), fileIn = document.getElementById('file');
const params = new URLSearchParams(location.search);
const store = { get(k) { try { return localStorage.getItem(k); } catch (e) { return null; } }, set(k, v) { try { localStorage.setItem(k, v); } catch (e) { } } };
let fw = newFW();
// the playlist: ?photo=<url>, or window.PHOTOS (list of {src}) from photo.js, or the single window.PHOTO_SRC
const startList = params.get('photo') ? [{ src: params.get('photo') }] : (window.PHOTOS || (window.PHOTO_SRC ? [{ src: window.PHOTO_SRC }] : []));
if (params.has('name')) S.name = params.get('name'); else if (store.get('droneName') !== null) S.name = store.get('droneName');

function fit() {                                                    // size the canvas (devicePixelRatio, max 2)
  S.W = window.innerWidth; S.H = window.innerHeight; S.dpr = Math.min(window.devicePixelRatio || 1, 2);
  cv.width = Math.round(S.W * S.dpr); cv.height = Math.round(S.H * S.dpr);
  cv.style.width = S.W + 'px'; cv.style.height = S.H + 'px';
  ctx.setTransform(S.dpr, 0, 0, S.dpr, 0, 0);
  S.sky = makeSkyline(S.W, S.H, S.dpr);
  rebuild();
}
function rebuild() { S.built = S.model ? buildShow(S.model, S.W, S.H, S.name) : null; }

// read one photo into a model (promise)
function readPhoto(src, hint) {
  return new Promise((resolve, reject) => {
    const img = new Image();
    if (/^https?:/i.test(src)) img.crossOrigin = 'anonymous';
    img.onload = function () {
      try {
        const grab = (sx, sy, sw, sh, outW) => {
          const w = Math.round(outW), h = Math.max(1, Math.round(outW * sh / sw));
          const c = document.createElement('canvas'); c.width = w; c.height = h;
          const x = c.getContext('2d', { willReadFrequently: true }); x.imageSmoothingQuality = 'high';
          x.drawImage(img, sx, sy, sw, sh, 0, 0, w, h);
          return { data: x.getImageData(0, 0, w, h).data, w, h };
        };
        resolve(analyze(grab, img.naturalWidth, img.naturalHeight, hint));
      } catch (e) { reject(e); }
    };
    img.onerror = () => reject(new Error('load'));
    img.src = src;
  });
}
// load a playlist of photos; the show starts as soon as the first one is ready
let loadToken = 0;
async function loadPhotos(list) {
  const token = ++loadToken; let first = true;
  S.models = [];
  for (const it of list) {
    let m; try { m = await readPhoto(it.src, it.face); } catch (e) { console.warn('Could not read a photo:', e); continue; }
    if (token !== loadToken) return;
    S.models.push(m);
    if (first) { first = false; S.idx = 0; S.model = m; welcome.hidden = true; rebuild(); S.clock = 0; }
    paintNav();
    await new Promise(r => setTimeout(r, 0));
  }
  if (first) showWelcome('Sorry, that photo could not be read. Try another one.');
}
// jump to photo number i (wraps around)
function gotoPhoto(i, keepClock) {
  const n = S.models.length; if (!n) return;
  S.idx = (i + n) % n; S.model = S.models[S.idx]; rebuild();
  if (!keepClock) S.clock = 0;
}
function paintNav() { const v = S.models.length > 1; document.getElementById('b-prev').style.display = v ? '' : 'none'; document.getElementById('b-next').style.display = v ? '' : 'none'; }
function showWelcome(msg) { S.model = null; S.built = null; welcome.hidden = false; document.getElementById('wmsg').textContent = msg || ''; }
function loadFiles(files) {
  const imgs = Array.from(files || []).filter(f => /^image\//.test(f.type)); if (!imgs.length) return;
  Promise.all(imgs.map(f => new Promise(res => { const r = new FileReader(); r.onload = () => res({ src: r.result }); r.readAsDataURL(f); }))).then(loadPhotos);
}

/* actions */
function pickPhoto() { fileIn.click(); }
function askName() {
  const v = window.prompt('Name to write in drones (leave empty for none):', S.name);
  if (v === null) return;
  S.name = v.trim().slice(0, 24); store.set('droneName', S.name); rebuild();
}
function replay() { S.clock = 0; }
function savePNG() {                                                // always saves the full held-portrait view
  if (!S.built) return;
  const c = document.createElement('canvas'); c.width = cv.width; c.height = cv.height;
  const x = c.getContext('2d'); x.setTransform(S.dpr, 0, 0, S.dpr, 0, 0);
  const f = newFW(), B = S.built, cx = B.lay.x0 + B.lay.pw / 2, cy = B.lay.top + B.ph / 2, m = Math.min(S.W, S.H);
  for (let i = 0; i < 6; i++) {                                     // ring of 6 silent bursts around the portrait
    const a = -Math.PI / 2 + (i + 0.5) / 6 * Math.PI * 2 + 0.3;
    const bx = clamp(cx + Math.cos(a) * (B.lay.pw / 2 + m * 0.2), S.W * 0.08, S.W * 0.92);
    const by = clamp(cy + Math.sin(a) * (B.ph / 2 + m * 0.1), S.H * 0.1, S.H * 0.965 * 0.85);
    makeBurst(S, f, bx, by, true);
  }
  for (let k = 0; k < 33; k++) updateFW(S, { rockets: [], bursts: f.bursts, flashes: f.flashes, timer: 99 }, 1 / 60, 14, true);   // ~0.55 s
  renderScene(x, 14, f, true);
  const fn = ((S.name || 'portrait').replace(/[^\w\u00C0-\uFFFF-]+/g, '_') || 'portrait') + '-drone-show.png';
  const done = url => { const a = document.createElement('a'); a.href = url; a.download = fn; document.body.appendChild(a); a.click(); a.remove(); };
  if (c.toBlob) c.toBlob(b => { const u = URL.createObjectURL(b); done(u); setTimeout(() => URL.revokeObjectURL(u), 4000); }, 'image/png'); else done(c.toDataURL('image/png'));
}
const snd = document.getElementById('b-sound');
function paintSound() {
  document.getElementById('i-on').style.display = Sound.on ? '' : 'none';
  document.getElementById('i-off').style.display = Sound.on ? 'none' : '';
}
function toggleSound() { Sound.set(!Sound.on); store.set('droneSound', Sound.on ? '1' : '0'); paintSound(); }

document.getElementById('b-photo').onclick = pickPhoto;
document.getElementById('b-prev').onclick = () => gotoPhoto(S.idx - 1);
document.getElementById('b-next').onclick = () => gotoPhoto(S.idx + 1);
document.getElementById('b-name').onclick = askName;
document.getElementById('b-replay').onclick = replay;
document.getElementById('b-save').onclick = savePNG;
snd.onclick = toggleSound;
fileIn.onchange = () => { loadFiles(fileIn.files); fileIn.value = ''; };
document.getElementById('w-choose').onclick = pickPhoto;
document.getElementById('w-name').value = S.name;
document.getElementById('w-name').oninput = e => { S.name = e.target.value.slice(0, 24); store.set('droneName', S.name); };
window.addEventListener('keydown', e => {
  if (e.target && /input|textarea/i.test(e.target.tagName) || e.ctrlKey || e.metaKey || e.altKey) return;
  const k = e.key.toLowerCase();
  if (k === 'u') pickPhoto(); else if (k === 'n') askName(); else if (k === 'r') replay(); else if (k === 's') savePNG(); else if (k === 'm') toggleSound(); else if (e.key === 'ArrowLeft') gotoPhoto(S.idx - 1); else if (e.key === 'ArrowRight') gotoPhoto(S.idx + 1);
});
window.addEventListener('dragover', e => e.preventDefault());
window.addEventListener('drop', e => { e.preventDefault(); loadFiles(e.dataTransfer.files); });
cv.addEventListener('pointerdown', () => { if (S.built) S.clock = 4.8; });   // click the sky: jump to the reveal

// sound starts OFF; if it was on last time, the first click/tap resumes it
let resumeArmed = true;
document.addEventListener('pointerdown', e => {
  if (!resumeArmed) return; resumeArmed = false;
  if (store.get('droneSound') === '1' && !(e.target.closest && e.target.closest('#b-sound'))) { Sound.set(true); paintSound(); }
}, true);

// control bar fades out 2.8 s after the last mouse move / tap
let hideTimer = 0;
function wake() { bar.classList.remove('hide'); clearTimeout(hideTimer); hideTimer = setTimeout(() => bar.classList.add('hide'), 2800); }
['mousemove', 'pointerdown', 'touchstart', 'keydown'].forEach(ev => window.addEventListener(ev, wake, { passive: true }));
wake();

let resizeQueued = false;
window.addEventListener('resize', () => { if (resizeQueued) return; resizeQueued = true; requestAnimationFrame(() => { resizeQueued = false; fit(); }); });

// main loop
let last = performance.now();
function frame(now) {
  const dt = Math.min(0.05, (now - last) / 1000); last = now;
  const prev = S.clock; S.clock = (S.clock + dt) % LOOP;
  if (S.clock < prev && S.models.length > 1) gotoPhoto(S.idx + 1, true);   // each loop shows the next photo
  updateFW(S, fw, dt, S.clock, false);
  renderScene(ctx, S.clock, fw, false);
  requestAnimationFrame(frame);
}

paintSound();
fit();
paintNav();
if (startList.length) loadPhotos(startList); else showWelcome('');
requestAnimationFrame(frame);

})();
