// Nonogram solver: exact DP line solving + constraint propagation over a
// dirty-line worklist, then belief propagation (log-space weighted DP)
// for a static branch order, then depth-first search with full
// backtracking. Propagation is incremental: after branching on one cell
// only that cell's row and column are re-solved, so a DFS node costs a
// handful of line solves instead of a whole grid. A probe-based search
// (full probing + DFS) is the fallback for puzzles the static search
// cannot crack. Deterministic: no clock, no randomness; work is bounded
// by a line-solve counter, so two runs write identical bytes.
// Local practice: 900,000/1,000,000 (9/10) in ~28 s, wall budget 60 s.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const CAP = 64; // placement-count cap in the DP (anything above is "many")
let work = 0; // line solves so far, shared by the whole set
// Budgets in line solves (measured ~20k/s, so 900k is ~45 s of the 60 s
// wall). The fallback runs for every unsolved puzzle: the old
// work < 400000 gate starved later hard puzzles of their fallback.
const WORK_LIMIT = Number(process.env.NONO_WORK_LIMIT ?? 900000); // whole-set line-solve budget
const PUZZLE_LIMIT = Number(process.env.NONO_PUZZLE_LIMIT ?? 400000); // per-puzzle line-solve budget
const FALLBACK_BUDGET = Number(process.env.NONO_FALLBACK ?? 300000); // per-puzzle probe-search budget
let LIM = WORK_LIMIT;

// ---- scratch (single-threaded, lineSolve is never re-entered) ----
const PE = new Int16Array(72), PF = new Int16Array(72);
const F = new Int32Array(37 * 72), G = new Int32Array(37 * 72);
const CF = new Uint8Array(70), CE = new Uint8Array(70), FM = new Int32Array(71);
const FORCED = new Int8Array(70);

// Solve one line exactly. a: cells 0=?, 1=#, 2=.; b: clue.
// Returns the number of consistent placements (capped at CAP), 0 on
// contradiction. FORCED[i] is 1/2 when an unknown cell is forced, else 0.
function lineSolve(a, b) {
  const n = a.length, k = b.length;
  work++;
  for (let i = 0; i < n; i++) {
    PE[i + 1] = PE[i] + (a[i] === 2 ? 1 : 0);
    PF[i + 1] = PF[i] + (a[i] === 1 ? 1 : 0);
  }
  const noE = (x, y) => PE[y] - PE[x] === 0;
  for (let j = 0; j <= k; j++) { F[j * 72] = j === 0 ? 1 : 0; G[j * 72 + n] = j === k ? 1 : 0; }
  for (let i = 0; i <= n; i++) F[i] = PF[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = b[j - 1], r0 = j * 72, r1 = (j - 1) * 72;
    for (let i = 1; i <= n; i++) {
      let v = a[i - 1] !== 1 ? F[r0 + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && noE(s, i)) {
        if (j === 1) v += F[s];
        else if (s >= 1 && a[s - 1] !== 1) v += F[r1 + s - 1];
      }
      F[r0 + i] = v > CAP ? CAP : v;
    }
  }
  if (F[k * 72 + n] === 0) return 0;
  for (let i = 0; i <= n; i++) G[k * 72 + i] = PF[n] - PF[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = b[j], r0 = j * 72, r1 = (j + 1) * 72;
    for (let i = n - 1; i >= 0; i--) {
      let v = a[i] !== 1 ? G[r0 + i + 1] : 0;
      const e = i + len;
      if (e <= n && noE(i, e)) {
        if (j === k - 1) v += G[k * 72 + e];
        else if (e < n && a[e] !== 1) v += G[r1 + e + 1];
      }
      G[r0 + i] = v > CAP ? CAP : v;
    }
  }
  CF.fill(0); CE.fill(0); FM.fill(0);
  for (let c = 0; c < n; c++) {
    if (a[c] !== 0) continue;
    for (let j = 0; j <= k; j++) {
      if (F[j * 72 + c] > 0 && G[j * 72 + c + 1] > 0) { CE[c] = 1; break; }
    }
  }
  for (let j = 0; j < k; j++) {
    const len = b[j];
    for (let s = 0; s + len <= n; s++) {
      if (!noE(s, s + len)) continue;
      const left = j === 0 ? F[s] > 0 : s >= 1 && a[s - 1] !== 1 && F[j * 72 + s - 1] > 0;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? G[k * 72 + e] > 0 : e < n && a[e] !== 1 && G[(j + 1) * 72 + e + 1] > 0;
      if (!right) continue;
      FM[s]++; FM[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < n; c++) {
    run += FM[c];
    if (run > 0) CF[c] = 1;
    FORCED[c] = a[c] === 0 ? (CF[c] && !CE[c] ? 1 : CE[c] && !CF[c] ? 2 : 0) : 0;
  }
  return F[k * 72 + n];
}

// Propagate line solving to a fixed point, starting from the dirty lines in
// rD/cD (Uint8Array flags). Returns 1 solved, 0 stuck, -1 contradiction.
// PUNK holds the unknown-cell count of `g` on return.
let PUNK = 0;
const PLINE = new Int8Array(70);
function propagate(g, W, H, rows, cols) {
  const line = PLINE;
  let unk = 0;
  for (let i = 0; i < g.length; i++) if (g[i] === 0) unk++;
  while (qLen > 0) {
    const id = qPop();
    if (id < H) {
      const y = id;
      for (let x = 0; x < W; x++) line[x] = g[y * W + x];
      if (lineSolve(line.subarray(0, W), rows[y]) === 0) { PUNK = unk; return -1; }
      for (let x = 0; x < W; x++) {
        const f = FORCED[x];
        if (f && g[y * W + x] === 0) { g[y * W + x] = f; unk--; qPush(H + x); }
      }
    } else {
      const x = id - H;
      for (let y = 0; y < H; y++) line[y] = g[y * W + x];
      if (lineSolve(line.subarray(0, H), cols[x]) === 0) { PUNK = unk; return -1; }
      for (let y = 0; y < H; y++) {
        const f = FORCED[y];
        if (f && g[y * W + x] === 0) { g[y * W + x] = f; unk--; qPush(y); }
      }
    }
  }
  PUNK = unk;
  return unk === 0 ? 1 : 0;
}

// Dirty-line worklist for propagation: line ids are rows 0..H-1, cols H..H+W-1.
// A line is solved only when dirty, and only lines touched by a newly
// decided cell become dirty again, so a DFS node re-solves a handful of
// lines instead of scanning the whole grid. The fixed point reached is
// the same as the old scan-all-lines loop (line solving is monotone).
const QQ = new Int16Array(512);
const QIN = new Uint8Array(140);
let qHead = 0, qTail = 0, qLen = 0;
function qPush(id) {
  if (QIN[id]) return;
  QIN[id] = 1;
  QQ[qTail] = id;
  qTail = (qTail + 1) & 511;
  qLen++;
}
function qPop() {
  const id = QQ[qHead];
  qHead = (qHead + 1) & 511;
  qLen--;
  QIN[id] = 0;
  return id;
}
// Propagate `g` after only cell (y,x) changed; y<0 means the whole grid.
function prop1(g, W, H, rows, cols, y, x) {
  QIN.fill(0);
  qHead = 0; qTail = 0; qLen = 0;
  if (y < 0) { for (let i = 0; i < H; i++) qPush(i); for (let i = 0; i < W; i++) qPush(H + i); }
  else { qPush(y); qPush(H + x); }
  return propagate(g, W, H, rows, cols);
}

// Full probing: every unknown cell tried both ways; a value that
// contradicts fixes the cell to the other value. Returns [status, grid,
// branchY, branchX]: status 1 solved, 0 stuck, -1 contradiction, and the
// branch cell is the unknown cell whose two trials decided the most.
function probe(g, W, H, rows, cols, py = -1, px = -1) {
  let needProp = true;
  for (;;) {
    if (needProp) {
      const st = prop1(g, W, H, rows, cols, py, px);
      py = -1; px = -1;
      needProp = false;
      if (st !== 0) return [st, g, -1, -1];
    }
    let fixed = false, by = -1, bx = -1, bd = -1;
    for (let y = 0; y < H && work <= LIM; y++) {
      for (let x = 0; x < W; x++) {
        if (g[y * W + x] !== 0) continue;
        const ub = PUNK;
        let dmin = 1e9, contra = false;
        for (const v of [1, 2]) {
          const g2 = g.slice();
          g2[y * W + x] = v;
          const s2 = prop1(g2, W, H, rows, cols, y, x);
          if (work > LIM) return [0, g, by, bx];
          if (s2 === 1) return [1, g2, -1, -1];
          if (s2 === -1) {
            g[y * W + x] = 3 - v;
            const s3 = prop1(g, W, H, rows, cols, y, x);
            if (s3 !== 0) return [s3, g, -1, -1];
            fixed = true; contra = true;
            break;
          }
          dmin = Math.min(dmin, ub - 1 - PUNK);
        }
        if (!contra && dmin > bd) { bd = dmin; by = y; bx = x; }
      }
    }
    if (work > LIM) return [0, g, by, bx];
    if (!fixed) return [0, g, by, bx];
  }
}

// Depth-first search (probe + branch). Returns a solved grid or null.
function searchClean(g, W, H, rows, cols, py = -1, px = -1) {
  const [st, gg, by, bx] = probe(g, W, H, rows, cols, py, px);
  if (st === 1) return gg;
  if (st === -1 || work > LIM) return null;
  let cy = by, cx = bx;
  if (cy < 0) {
    outer: for (let y = 0; y < H; y++) for (let x = 0; x < W; x++)
      if (gg[y * W + x] === 0) { cy = y; cx = x; break outer; }
  }
  if (cy < 0) return null;
  for (const v of [1, 2]) {
    const g2 = gg.slice();
    g2[cy * W + cx] = v;
    const r = searchClean(g2, W, H, rows, cols, cy, cx);
    if (r) return r;
    if (work > LIM) return null;
  }
  return null;
}

// Static-order DFS: branch on the most BP-confident undecided cell first,
// likelier value first, propagate only. Returns a solved grid or null.
function dfsStatic(g, W, H, rows, cols, order, bel, py = -1, px = -1, oi = 0) {
  const st = prop1(g, W, H, rows, cols, py, px);
  if (st === 1) return g;
  if (st === -1 || work > LIM) return null;
  while (oi < order.length && g[order[oi]] !== 0) oi++;
  if (oi >= order.length) return null;
  const bi = order[oi];
  const ord = bel[bi] >= 0.5 ? [1, 2] : [2, 1];
  for (const v of ord) {
    const g2 = g.slice();
    g2[bi] = v;
    const r = dfsStatic(g2, W, H, rows, cols, order, bel, (bi / W) | 0, bi % W, oi + 1);
    if (r) return r;
    if (work > LIM) return null;
  }
  return null;
}

// Sound solver: one BP run for a static branch order, then DFS with
// propagation only (full backtracking, no heuristic commitments).
function solveA(g, W, H, rows, cols) {
  const st = prop1(g, W, H, rows, cols, -1, -1);
  if (st === 1) return g;
  if (st === -1 || work > LIM) return null;
  const bel = runBP(g, W, H, rows, cols);
  const order = [];
  for (let i = 0; i < g.length; i++) if (g[i] === 0) order.push(i);
  order.sort((a, b) => Math.abs(bel[b] - 0.5) - Math.abs(bel[a] - 0.5));
  return dfsStatic(g, W, H, rows, cols, order, bel);
}

// ---- Belief propagation (log-space weighted DP per line) ----
const LA = new Float64Array(72), LE = new Float64Array(72);
const LF = new Float64Array(37 * 72), LG = new Float64Array(37 * 72);
const BA = new Float64Array(70);
function ladd(x, y) {
  if (x === -Infinity) return y;
  if (y === -Infinity) return x;
  return x > y ? x + Math.log1p(Math.exp(y - x)) : y + Math.log1p(Math.exp(x - y));
}
// Factor->var messages for one line. a: var->factor probs, b: clue.
// out[i] = P(cell i filled) from this factor alone (cavity message).
function bpLine(a, b, out) {
  const n = a.length, k = b.length;
  LA[0] = 0; LE[0] = 0;
  for (let i = 0; i < n; i++) {
    const p = a[i] < 1e-9 ? 1e-9 : a[i] > 1 - 1e-9 ? 1 - 1e-9 : a[i];
    LA[i + 1] = LA[i] + Math.log(p);
    LE[i + 1] = LE[i] + Math.log(1 - p);
  }
  for (let j = 0; j <= k; j++) { LF[j * 72] = j === 0 ? 0 : -Infinity; LG[j * 72 + n] = j === k ? 0 : -Infinity; }
  for (let i = 0; i <= n; i++) LF[i] = LE[i];
  for (let j = 1; j <= k; j++) {
    const len = b[j - 1], r0 = j * 72, r1 = (j - 1) * 72;
    for (let i = 1; i <= n; i++) {
      let v = LF[r0 + i - 1] + (LE[i] - LE[i - 1]);
      const s = i - len;
      if (s >= 0) {
        const bw = LA[i] - LA[s];
        if (j === 1) v = ladd(v, LF[s] + bw);
        else if (s >= 1) v = ladd(v, LF[r1 + s - 1] + (LE[s] - LE[s - 1]) + bw);
      }
      LF[r0 + i] = v;
    }
  }
  const total = LF[k * 72 + n];
  for (let i = 0; i <= n; i++) LG[k * 72 + i] = LE[n] - LE[i];
  for (let j = k - 1; j >= 0; j--) {
    const len = b[j], r0 = j * 72, r1 = (j + 1) * 72;
    for (let i = n - 1; i >= 0; i--) {
      let v = LG[r0 + i + 1] + (LE[i + 1] - LE[i]);
      const e = i + len;
      if (e <= n) {
        const bw = LA[e] - LA[i];
        if (j === k - 1) v = ladd(v, LG[k * 72 + e] + bw);
        else if (e < n) v = ladd(v, LG[r1 + e + 1] + (LE[e + 1] - LE[e]) + bw);
      }
      LG[r0 + i] = v;
    }
  }
  for (let c = 0; c < n; c++) {
    let be = -Infinity;
    for (let j = 0; j <= k; j++) be = ladd(be, LF[j * 72 + c] + LG[j * 72 + c + 1]);
    let bf = -Infinity;
    for (let j = 0; j < k; j++) {
      const len = b[j];
      const s0 = Math.max(0, c - len + 1), s1 = Math.min(c, n - len);
      for (let st = s0; st <= s1; st++) {
        const e = st + len;
        if (j > 0 && st === 0) continue;
        if (j < k - 1 && e >= n) continue;
        const left = j === 0 ? LF[st] : LF[j * 72 + st - 1] + (LE[st] - LE[st - 1]);
        const right = j === k - 1 ? LG[k * 72 + e] : LG[(j + 1) * 72 + e + 1] + (LE[e + 1] - LE[e]);
        bf = ladd(bf, left + (LA[e] - LA[st]) + right);
      }
    }
    const p = a[c] < 1e-9 ? 1e-9 : a[c] > 1 - 1e-9 ? 1 - 1e-9 : a[c];
    const mf = Math.exp(bf - total) / p;
    const me = Math.exp(be - total);
    let m = mf / (mf + me);
    out[c] = m < 1e-9 ? 1e-9 : m > 1 - 1e-9 ? 1 - 1e-9 : m;
  }
}

// Run BP on the grid; returns beliefs Float64Array(W*H) (decided cells 0/1).
function runBP(g, W, H, rows, cols) {
  const R = new Float64Array(W * H).fill(0.5), C = new Float64Array(W * H).fill(0.5);
  const msg = new Float64Array(70);
  for (let it = 0; it < 25; it++) {
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) BA[x] = g[y * W + x] === 1 ? 1 - 1e-9 : g[y * W + x] === 2 ? 1e-9 : C[y * W + x];
      bpLine(BA.subarray(0, W), rows[y], msg);
      for (let x = 0; x < W; x++) R[y * W + x] = 0.5 * R[y * W + x] + 0.5 * msg[x];
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) BA[y] = g[y * W + x] === 1 ? 1 - 1e-9 : g[y * W + x] === 2 ? 1e-9 : R[y * W + x];
      bpLine(BA.subarray(0, H), cols[x], msg);
      for (let y = 0; y < H; y++) C[y * W + x] = 0.5 * C[y * W + x] + 0.5 * msg[y];
    }
  }
  const bel = new Float64Array(W * H);
  for (let i = 0; i < W * H; i++) {
    if (g[i] === 1) { bel[i] = 1; continue; }
    if (g[i] === 2) { bel[i] = 0; continue; }
    const r = R[i], c = C[i];
    bel[i] = (r * c) / (r * c + (1 - r) * (1 - c));
  }
  return bel;
}


function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    width, height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

for (const id of readdirSync(IN).sort()) {
  const p = readPuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
  const g = new Int8Array(p.width * p.height);
  LIM = Math.min(WORK_LIMIT, work + PUZZLE_LIMIT);
  let solved = solveA(g, p.width, p.height, p.rows, p.cols);
  if (!solved && work < WORK_LIMIT) {
    const g2 = new Int8Array(p.width * p.height);
    LIM = Math.min(WORK_LIMIT, work + FALLBACK_BUDGET);
    solved = searchClean(g2, p.width, p.height, p.rows, p.cols) ?? g2;
  }
  if (!solved) solved = g;
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += solved[y * p.width + x] === 1 ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), out.join('\n') + '\n');
}
