import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const MAXN = 72, MAXS = 512;
const F = new Uint8Array((MAXN + 1) * MAXS), Bw = new Uint8Array((MAXN + 1) * MAXS);
const fl = new Int32Array((MAXN + 1) * MAXS), bl = new Int32Array((MAXN + 1) * MAXS);
const flC = new Int16Array(MAXN + 1), blC = new Int16Array(MAXN + 1);
const fc = new Float64Array((MAXN + 1) * MAXS);
const stamp = new Int32Array(MAXS);
const actA = new Int32Array(MAXS), actB = new Int32Array(MAXS);
const outBuf = new Int8Array(MAXN);
let work = 0, lim = 0, stampId = 0;
let W = 0, H = 0, RC = [], CC = [], g = new Int8Array(0);
let RA = [], CA = [];
function auto(c) {
  const m = c.length; let B = 0;
  for (const b of c) if (b > B) B = b;
  const Wd = B + 1, S = (m + 1) * Wd, tr = new Int16Array(S * 2).fill(-1);
  for (let j = 0; j <= m; j++) for (let r = 0; r <= B; r++) {
    const s = j * Wd + r;
    if (r === 0) { tr[s * 2] = j < m ? j * Wd + 1 : -1; tr[s * 2 + 1] = s; }
    else { tr[s * 2] = r < c[j] ? j * Wd + r + 1 : -1; tr[s * 2 + 1] = r === c[j] ? (j + 1) * Wd : -1; }
  }
  const acc = m === 0 ? [0] : [m * Wd, (m - 1) * Wd + c[m - 1]];
  return { m, B, Wd, S, tr, acc, clue: c };
}
function lineSolve(A, v, n) {
  work++;
  const { S, tr, acc } = A, SZ = (n + 1) * S;
  F.fill(0, 0, SZ); Bw.fill(0, 0, SZ);
  flC[0] = 1; fl[0] = 0; F[0] = 1;
  for (let i = 0; i < n; i++) {
    const k = v[i]; let cnt = 0; const base = i * S, nb = base + S, lb = (i + 1) * S;
    for (let t = 0; t < flC[i]; t++) {
      const s = fl[base + t];
      if (!k || k === 1) { const s2 = tr[s * 2]; if (s2 >= 0 && !F[nb + s2]) { F[nb + s2] = 1; fl[lb + cnt++] = s2; } }
      if (!k || k === 2) { const s2 = tr[s * 2 + 1]; if (s2 >= 0 && !F[nb + s2]) { F[nb + s2] = 1; fl[lb + cnt++] = s2; } }
    }
    flC[i + 1] = cnt; if (!cnt) return null;
  }
  let ok = false;
  for (let a = 0; a < acc.length; a++) if (F[n * S + acc[a]]) { ok = true; break; }
  if (!ok) return null;
  let cnt = 0;
  for (let a = 0; a < acc.length; a++) { const x = acc[a]; if (F[n * S + x]) { Bw[n * S + x] = 1; bl[n * S + cnt++] = x; } }
  blC[n] = cnt;
  for (let i = n - 1; i >= 0; i--) {
    const k = v[i]; cnt = 0; const base = i * S;
    for (let t = 0; t < blC[i + 1]; t++) {
      const s2 = bl[(i + 1) * S + t], j = (s2 / A.Wd) | 0, r = s2 % A.Wd;
      if (k !== 2 && r > 0) { const p = j * A.Wd + r - 1; if (!Bw[base + p]) { Bw[base + p] = 1; bl[base + cnt++] = p; } if (r === 1) { const p2 = j * A.Wd; if (!Bw[base + p2]) { Bw[base + p2] = 1; bl[base + cnt++] = p2; } } }
      if (k !== 1 && r === 0) { if (!Bw[base + s2]) { Bw[base + s2] = 1; bl[base + cnt++] = s2; } if (j > 0) { const p2 = (j - 1) * A.Wd + A.clue[j - 1]; if (!Bw[base + p2]) { Bw[base + p2] = 1; bl[base + cnt++] = p2; } } }
    }
    blC[i] = cnt; if (!cnt) return null;
  }
  for (let i = 0; i < n; i++) {
    if (v[i]) { outBuf[i] = 0; continue; }
    let f1 = 0, f2 = 0; const nb = (i + 1) * S;
    for (let t = 0; t < flC[i]; t++) {
      const s = fl[i * S + t], s1 = tr[s * 2], s2 = tr[s * 2 + 1];
      if (s1 >= 0 && Bw[nb + s1]) f1 = 1;
      if (s2 >= 0 && Bw[nb + s2]) f2 = 1;
      if (f1 && f2) break;
    }
    if (!f1 && !f2) return null;
    outBuf[i] = f1 && !f2 ? 1 : !f1 && f2 ? 2 : 0;
  }
  return outBuf;
}
function countComp(A, v, n, cap) {
  work++;
  const { S, tr, acc } = A;
  fc.fill(0, 0, (n + 1) * S);
  let act = actA, nact = actB, acnt = 1, ncnt = 0;
  act[0] = 0; fc[0] = 1;
  for (let i = 0; i < n; i++) {
    const k = v[i]; ncnt = 0; const base = i * S, nb = base + S;
    stampId++;
    for (let t = 0; t < acnt; t++) {
      const s = act[t], d = fc[base + s]; if (!d) continue;
      if (!k || k === 1) { const s2 = tr[s * 2]; if (s2 >= 0) { if (stamp[s2] !== stampId) { stamp[s2] = stampId; nact[ncnt++] = s2; } fc[nb + s2] = Math.min(cap, fc[nb + s2] + d); } }
      if (!k || k === 2) { const s2 = tr[s * 2 + 1]; if (s2 >= 0) { if (stamp[s2] !== stampId) { stamp[s2] = stampId; nact[ncnt++] = s2; } fc[nb + s2] = Math.min(cap, fc[nb + s2] + d); } }
    }
    const tmp = act; act = nact; nact = tmp; acnt = ncnt;
    if (!acnt) return 0;
  }
  let tot = 0;
  for (let a = 0; a < acc.length; a++) tot = Math.min(cap, tot + fc[n * S + acc[a]]);
  return tot;
}
function enumComp(A, v, n, cb) {
  const { tr, acc } = A, p = new Int8Array(n);
  const rec = (i, s) => {
    if (i === n) return s === acc[0] || s === acc[1] ? cb(p) : false;
    for (let x = 1; x <= 2; x++) {
      if (v[i] && v[i] !== x) continue;
      const s2 = tr[s * 2 + x - 1]; if (s2 < 0) continue;
      p[i] = x; if (rec(i + 1, s2)) return true;
    }
    return false;
  };
  rec(0, 0);
}
function prop(seed) {
  const q = seed.slice(), inq = new Uint8Array(H + W);
  for (const id of q) inq[id] = 1;
  let unk = 0;
  for (let i = 0; i < g.length; i++) if (!g[i]) unk++;
  while (q.length) {
    const id = q.pop(); inq[id] = 0;
    const isRow = id < H, idx = isRow ? id : id - H, n = isRow ? W : H, A = isRow ? RA[idx] : CA[idx];
    const v = new Int8Array(n);
    if (isRow) for (let i = 0; i < n; i++) v[i] = g[idx * W + i];
    else for (let i = 0; i < n; i++) v[i] = g[i * W + idx];
    const f = lineSolve(A, v, n);
    if (!f) return -1;
    for (let i = 0; i < n; i++) if (f[i]) {
      if (isRow) { g[idx * W + i] = f[i]; const cid = H + i; if (!inq[cid]) { q.push(cid); inq[cid] = 1; } }
      else { g[i * W + idx] = f[i]; if (!inq[i]) { q.push(i); inq[i] = 1; } }
      unk--;
    }
    if (work > lim) return 0;
  }
  return unk === 0 ? 1 : 0;
}
function search(seed) {
  if (work > lim) return false;
  const r = prop(seed === null ? Array.from({ length: H + W }, (_, i) => i) : seed);
  if (r === 1) return true;
  if (r === -1 || work > lim) return false;
  let bi = -1, bc = 1e18, bA = null, bv = null, bn = 0, bu = 1e9;
  const consider = (isRow, idx) => {
    const n = isRow ? W : H, A = isRow ? RA[idx] : CA[idx];
    const v = new Int8Array(n);
    if (isRow) for (let i = 0; i < n; i++) v[i] = g[idx * W + i];
    else for (let i = 0; i < n; i++) v[i] = g[i * W + idx];
    let u = 0;
    for (let i = 0; i < n; i++) if (!v[i]) u++;
    if (!u) return 0;
    if (u < bu) { bu = u; if (bi < 0) { bi = isRow ? idx : H + idx; bA = A; bv = v; bn = n; } }
    if (u <= 28) {
      const c = countComp(A, v, n, 513);
      if (c === 0) return -1;
      if (c < bc) { bc = c; bi = isRow ? idx : H + idx; bA = A; bv = v; bn = n; }
    }
    return 0;
  };
  for (let y = 0; y < H; y++) if (consider(true, y) === -1) return false;
  for (let x = 0; x < W; x++) if (consider(false, x) === -1) return false;
  if (bi < 0) return true;
  const isRow = bi < H, idx = isRow ? bi : bi - H;
  const save = g.slice();
  const perp = isRow ? Array.from({ length: W }, (_, i) => H + i) : Array.from({ length: H }, (_, i) => i);
  if (bc <= 512) {
    let done = false;
    enumComp(bA, bv, bn, p => {
      g.set(save);
      if (isRow) for (let i = 0; i < bn; i++) g[idx * W + i] = p[i];
      else for (let i = 0; i < bn; i++) g[i * W + idx] = p[i];
      if (search(perp)) { done = true; return true; }
      return false;
    });
    if (done) return true;
    g.set(save);
    return false;
  }
  let ci = -1;
  for (let i = 0; i < bn; i++) if (!bv[i]) { ci = i; break; }
  for (const val of [1, 2]) {
    g.set(save);
    if (isRow) g[idx * W + ci] = val; else g[ci * W + idx] = val;
    if (search(isRow ? [idx, H + ci] : [ci, H + idx])) return true;
  }
  g.set(save);
  return false;
}
const ids = readdirSync(I).sort();
const GLOB = 800000;
for (const id of ids) {
  const t = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
  const wh = t[0].split(' ').map(Number);
  W = wh[0]; H = wh[1];
  const cl = s => (s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
  RC = t.slice(1, 1 + H).map(cl);
  CC = t.slice(1 + H, 1 + H + W).map(cl);
  RA = RC.map(auto); CA = CC.map(auto);
  g = new Int8Array(W * H);
  const mx = Math.max(W, H);
  const budget = work >= GLOB ? 0 : mx < 30 ? 5000 : mx < 55 ? 250000 : 30000;
  lim = work + budget;
  if (budget > 0) {
    const r0 = prop(Array.from({ length: H + W }, (_, i) => i));
    if (r0 !== 1 && r0 !== -1) search([]);
  }
  const rows = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += g[y * W + x] === 1 ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
