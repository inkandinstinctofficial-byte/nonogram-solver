// Nonogram solver — entry for make.fun "Build the best nonogram solver, 2 December 2026".
// Plain JavaScript in a .ts file (no TypeScript-only syntax, so Node runs it as-is).
// Method: exact line solving by DP intersection (strongest possible line propagation),
// single-cell probing, and deterministic depth-first search with propagation.
// Deterministic: no clock reads, no randomness, fixed iteration order — the same
// input always produces the same output, so the grader's two runs match byte for byte.
// Work is budgeted by counting line-solve calls, never by the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Cell values: 0 unknown, 1 filled, 2 empty.
let work = 0; // deterministic work counter: number of line-solve calls
const WORK_CAP = 600000;
let workExceeded = false;
let nodes = 0;
const NODE_CAP = 50000;
const DEBUG = !!process.env.MAKEFUN_DEBUG;

// Reused scratch buffers (solveLine is never re-entered, so one set is safe).
// Sized for lines up to 256 cells and 128 blocks — far above this contest's 70.
const MAXN = 257;
const MAXK = 129;
const SCRATCH_W = MAXK + 1;
const prefBuf = new Uint8Array((MAXN + 1) * SCRATCH_W);
const suffBuf = new Uint8Array((MAXN + 1) * SCRATCH_W);
const filledPrefBuf = new Int32Array(MAXN + 1);
const emptyPrefBuf = new Int32Array(MAXN + 1);
const possFilledBuf = new Uint8Array(MAXN);
const possEmptyBuf = new Uint8Array(MAXN);
const forcedBuf = new Int8Array(MAXN);

// ---------- exact line solver ----------
// known: Uint8Array of 0/1/2. clues: block lengths.
// Returns forced values as a view into a reused buffer (valid until the next
// solveLine call), or null on contradiction. The caller must consume it at once.
function solveLine(known, clues) {
  if (++work > WORK_CAP) workExceeded = true;
  const n = known.length;
  const k = clues.length;
  const b = clues;
  const N = n + 1; // padded length; cell n is a virtual empty cell (separator)
  const W = k + 1;
  const pref = prefBuf;
  const suff = suffBuf;
  const filledPref = filledPrefBuf;
  const emptyPref = emptyPrefBuf;
  filledPref[0] = 0;
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) {
    filledPref[i + 1] = filledPref[i] + (known[i] === 1 ? 1 : 0);
    emptyPref[i + 1] = emptyPref[i] + (known[i] === 2 ? 1 : 0);
  }
  filledPref[N] = filledPref[n];
  emptyPref[N] = emptyPref[n] + 1; // virtual cell counts as empty
  const isFilled = (i) => i < n && known[i] === 1;
  const noEmpty = (a, c) => emptyPref[c] - emptyPref[a] === 0; // no known-empty in [a, c)

  // pref[i][j]: first j blocks fit in cells [0, i) with cell i-1 a separator (empty).
  pref[0] = 1;
  for (let j = 1; j <= k; j++) pref[j] = 0;
  for (let i = 1; i <= N; i++) {
    const row = i * SCRATCH_W;
    const prev = (i - 1) * SCRATCH_W;
    if (!isFilled(i - 1)) {
      for (let j = 0; j <= k; j++) {
        let v = pref[prev + j] ? 1 : 0; // cell i-1 empty, extend the empty run
        if (!v && j >= 1) {
          const s = i - 1 - b[j - 1]; // block j-1 occupies [s, i-1)
          if (s >= 0 && noEmpty(s, i - 1) && pref[s * SCRATCH_W + (j - 1)]) v = 1;
        }
        pref[row + j] = v;
      }
    } else {
      for (let j = 0; j <= k; j++) pref[row + j] = 0;
    }
  }
  if (!pref[N * SCRATCH_W + k]) return null; // no valid placement at all

  // suff[i][j]: blocks j..k-1 fit in cells [i, N) with cell i-1 a separator (empty).
  for (let j = 0; j <= k; j++) suffBuf[N * SCRATCH_W + j] = j === k ? 1 : 0;
  for (let i = N - 1; i >= 0; i--) {
    const row = i * SCRATCH_W;
    const next = (i + 1) * SCRATCH_W;
    for (let j = k; j >= 0; j--) {
      let v = 0;
      if (!isFilled(i) && suff[next + j]) v = 1; // cell i empty, extend
      else if (j < k && i + b[j] <= n && noEmpty(i, i + b[j]) && !isFilled(i + b[j]) && suff[(i + b[j] + 1) * SCRATCH_W + (j + 1)]) {
        v = 1; // block j starts at i, gap cell i+b[j] is empty
      }
      suff[row + j] = v;
    }
  }

  // A single block placement (block j at [s, s+b[j])) is consistent when the
  // blocks before it fit (pref), its cells are not known-empty, the gap cell
  // after it is empty, and the blocks after it fit (suff).
  possFilledBuf.fill(0, 0, n);
  possEmptyBuf.fill(0, 0, n);
  for (let j = 0; j < k; j++) {
    for (let s = 0; s + b[j] <= n; s++) {
      if (pref[s * SCRATCH_W + j] && noEmpty(s, s + b[j]) && !isFilled(s + b[j]) && suff[(s + b[j] + 1) * SCRATCH_W + (j + 1)]) {
        for (let x = s; x < s + b[j]; x++) possFilledBuf[x] = 1;
        if (s + b[j] < n) possEmptyBuf[s + b[j]] = 1; // the gap cell after the block
      }
    }
  }
  // A cell x can be empty when the blocks split around it (x-1 empty too).
  for (let j = 0; j <= k; j++) {
    for (let x = 0; x < n; x++) {
      if (pref[x * SCRATCH_W + j] && suff[(x + 1) * SCRATCH_W + j]) possEmptyBuf[x] = 1;
    }
  }
  for (let x = 0; x < n; x++) {
    const f = possFilledBuf[x];
    const e = possEmptyBuf[x];
    if (!f && !e) return null; // cell can be neither: contradiction
    forcedBuf[x] = f && !e ? 1 : e && !f ? 2 : 0;
  }
  return forcedBuf;
}

// ---------- grid helpers ----------
function copyGrid(g) { return g.map((r) => r.slice()); }
function countUnknown(g) {
  let c = 0;
  for (const r of g) for (let i = 0; i < r.length; i++) if (r[i] === 0) c++;
  return c;
}

// Propagate line solving to a fixpoint. `seeds` is null (seed every line, for
// the initial pass) or a list of [r, c] cells whose row and column need
// re-solving (after those cells changed). Returns false on contradiction.
function propagate(g, H, W, rowClues, colClues, seeds) {
  const rowQ = [];
  const colQ = [];
  const inRowQ = new Uint8Array(H);
  const inColQ = new Uint8Array(W);
  if (!seeds) {
    for (let r = 0; r < H; r++) { rowQ.push(r); inRowQ[r] = 1; }
    for (let c = 0; c < W; c++) { colQ.push(c); inColQ[c] = 1; }
  } else {
    for (const s of seeds) {
      if (!inRowQ[s[0]]) { inRowQ[s[0]] = 1; rowQ.push(s[0]); }
      if (!inColQ[s[1]]) { inColQ[s[1]] = 1; colQ.push(s[1]); }
    }
  }
  let rq = 0;
  let cq = 0;
  const colKnown = new Uint8Array(H);
  while (rq < rowQ.length || cq < colQ.length) {
    while (rq < rowQ.length) {
      const r = rowQ[rq++];
      inRowQ[r] = 0;
      const forced = solveLine(g[r], rowClues[r]);
      if (!forced) return false;
      for (let c = 0; c < W; c++) {
        const f = forced[c];
        if (f !== 0 && g[r][c] === 0) {
          g[r][c] = f;
          if (!inColQ[c]) { inColQ[c] = 1; colQ.push(c); }
        }
      }
      if (workExceeded) return true;
    }
    while (cq < colQ.length) {
      const c = colQ[cq++];
      inColQ[c] = 0;
      for (let r = 0; r < H; r++) colKnown[r] = g[r][c];
      const forced = solveLine(colKnown, colClues[c]);
      if (!forced) return false;
      for (let r = 0; r < H; r++) {
        const f = forced[r];
        if (f !== 0 && g[r][c] === 0) {
          g[r][c] = f;
          if (!inRowQ[r]) { inRowQ[r] = 1; rowQ.push(r); }
        }
      }
      if (workExceeded) return true;
    }
  }
  return true;
}

// Pick the unknown cell on the line (row or column) with the fewest unknowns.
function pickBranchCell(g, H, W) {
  const rowU = new Int32Array(H);
  const colU = new Int32Array(W);
  for (let r = 0; r < H; r++) for (let c = 0; c < W; c++) if (g[r][c] === 0) { rowU[r]++; colU[c]++; }
  let best = 1e9;
  for (let r = 0; r < H; r++) if (rowU[r] > 0 && rowU[r] < best) best = rowU[r];
  for (let c = 0; c < W; c++) if (colU[c] > 0 && colU[c] < best) best = colU[c];
  for (let r = 0; r < H; r++) {
    if (rowU[r] !== best) continue;
    for (let c = 0; c < W; c++) if (g[r][c] === 0) return { r, c };
  }
  for (let c = 0; c < W; c++) {
    if (colU[c] !== best) continue;
    for (let r = 0; r < H; r++) if (g[r][c] === 0) return { r, c };
  }
  return { r: -1, c: -1 };
}

// Try single cells (most-constrained lines first): if setting a cell to one
// value makes propagation contradict, the other value is forced. Collects ALL
// forces found in one pass (each is implied by the current grid alone, so they
// all hold simultaneously) and returns them as a list, possibly empty.
// Tries at most `limit` cells.
function probeAll(g, H, W, rowClues, colClues, limit) {
  const rowU = new Int32Array(H);
  const colU = new Int32Array(W);
  for (let r = 0; r < H; r++) for (let c = 0; c < W; c++) if (g[r][c] === 0) { rowU[r]++; colU[c]++; }
  const cands = [];
  for (let r = 0; r < H; r++) for (let c = 0; c < W; c++) {
    if (g[r][c] === 0) cands.push([rowU[r] < colU[c] ? rowU[r] : colU[c], r, c]);
  }
  cands.sort((a, b) => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]);
  const forces = [];
  let tried = 0;
  for (const entry of cands) {
    if (tried++ >= limit || workExceeded) break;
    const r = entry[1];
    const c = entry[2];
    const g1 = copyGrid(g);
    g1[r][c] = 1;
    if (!propagate(g1, H, W, rowClues, colClues, [[r, c]])) { forces.push([r, c, 2]); continue; }
    const g2 = copyGrid(g);
    g2[r][c] = 2;
    if (!propagate(g2, H, W, rowClues, colClues, [[r, c]])) forces.push([r, c, 1]);
  }
  return forces;
}

// Apply a list of forced cells to g and propagate from them.
function applyForces(g, H, W, rowClues, colClues, forces) {
  const seeds = [];
  for (const f of forces) {
    g[f[0]][f[1]] = f[2];
    seeds.push([f[0], f[1]]);
  }
  return propagate(g, H, W, rowClues, colClues, seeds);
}

// Enumerate all placements of a line's clues consistent with its known cells.
// A placement is a Uint8Array of 1 (filled) / 2 (empty) covering every
// known-filled cell and no known-empty cell. Returns at most maxOut placements.
function enumeratePlacements(known, clues, maxOut) {
  const n = known.length;
  const k = clues.length;
  const b = clues;
  // sufLen[j] = minimum span for blocks j..k-1 (blocks plus the gaps between them).
  const sufLen = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) sufLen[j] = sufLen[j + 1] + b[j] + 1;
  const out = [];
  const cur = new Uint8Array(n).fill(2);
  function rec(j, pos) {
    if (out.length >= maxOut) return;
    if (j === k) {
      for (let i = pos; i < n; i++) if (known[i] === 1) return;
      out.push(cur.slice());
      return;
    }
    const maxS = n - (sufLen[j] - 1);
    for (let s = pos; s <= maxS; s++) {
      let ok = true;
      for (let i = pos; i < s; i++) if (known[i] === 1) { ok = false; break; }
      if (!ok) break; // a larger s still covers that filled cell
      for (let i = s; i < s + b[j]; i++) if (known[i] === 2) { ok = false; break; }
      if (!ok) continue;
      if (s + b[j] < n && known[s + b[j]] === 1) continue; // gap cell must be empty
      for (let i = s; i < s + b[j]; i++) cur[i] = 1;
      rec(j + 1, s + b[j] + 1);
      for (let i = s; i < s + b[j]; i++) cur[i] = 2;
      if (out.length >= maxOut) return;
    }
  }
  rec(0, 0);
  return out;
}

// Count consistent placements of a line's clues (capped at cap). Same DP as
// the line solver's forward table, but summing placement counts instead of
// booleans. Used to pick the most constrained line to branch on.
function countPlacements(known, clues, cap) {
  const n = known.length;
  const k = clues.length;
  const b = clues;
  const N = n + 1;
  const W = k + 1;
  const f = new Float64Array((N + 1) * W);
  f[0] = 1;
  for (let i = 1; i <= N; i++) {
    const row = i * W;
    const prev = (i - 1) * W;
    if (i - 1 < n && known[i - 1] === 1) continue; // cell is filled: row stays 0
    for (let j = 0; j <= k; j++) {
      let v = f[prev + j]; // cell i-1 empty, extend the empty run
      if (j >= 1) {
        const s = i - 1 - b[j - 1]; // block j-1 occupies [s, i-1)
        if (s >= 0) {
          let ok = true;
          for (let x = s; x < i - 1; x++) if (x < n && known[x] === 2) { ok = false; break; }
          if (ok) v += f[s * W + (j - 1)];
        }
      }
      f[row + j] = v > cap ? cap : v;
    }
  }
  return f[N * W + k];
}

// The line (row or column) with the fewest consistent placements, among the
// lines with the fewest unknown cells. Returns null when the grid is complete.
function pickBranchLine(g, H, W, rowClues, colClues) {
  const rowU = new Int32Array(H);
  const colU = new Int32Array(W);
  for (let r = 0; r < H; r++) for (let c = 0; c < W; c++) if (g[r][c] === 0) { rowU[r]++; colU[c]++; }
  // candidate lines: the 12 with the fewest unknowns
  const cands = [];
  for (let r = 0; r < H; r++) if (rowU[r] > 0) cands.push([rowU[r], true, r]);
  for (let c = 0; c < W; c++) if (colU[c] > 0) cands.push([colU[c], false, c]);
  cands.sort((a, b) => a[0] - b[0]);
  const top = cands.slice(0, 12);
  let best = null;
  let bestCount = Infinity;
  for (const cand of top) {
    const isRow = cand[1];
    const idx = cand[2];
    let known;
    let clues;
    if (isRow) { known = g[idx]; clues = rowClues[idx]; }
    else {
      known = new Uint8Array(H);
      for (let r = 0; r < H; r++) known[r] = g[r][idx];
      clues = colClues[idx];
    }
    const count = countPlacements(known, clues, 100000);
    if (count < bestCount) {
      bestCount = count;
      best = { isRow, idx, known, clues, count };
      if (count <= 2) break; // cannot do better than a binary choice
    }
  }
  return best;
}

// Write a placement into the grid along a line.
function setLine(g, line, placement) {
  if (line.isRow) {
    for (let c = 0; c < placement.length; c++) g[line.idx][c] = placement[c];
  } else {
    for (let r = 0; r < placement.length; r++) g[r][line.idx] = placement[r];
  }
}

// Iterative DFS branching on whole lines: choosing one line's placement fixes
// ~n cells at once, so the tree stays small where single-cell branching explodes.
// Stack grids are already propagated to a fixpoint; children are propagated
// eagerly and only pushed when they survive. Returns the solved grid, or null
// when the node/work budget is spent.
function search(g0, H, W, rowClues, colClues) {
  const stack = [g0];
  while (stack.length > 0) {
    if (workExceeded) return null;
    const g = stack.pop();
    if (++nodes > NODE_CAP) return null;
    if (DEBUG && nodes % 1000 === 0) console.error(`  dfs nodes=${nodes} work=${work} stack=${stack.length} unknown=${countUnknown(g)}`);
    if (countUnknown(g) === 0) return g;
    const line = pickBranchLine(g, H, W, rowClues, colClues);
    if (!line) return g;
    if (line.count > 50) {
      // Too many placements for this line: fall back to a single cell on it.
      let br = -1;
      let bc = -1;
      if (line.isRow) {
        for (let c = 0; c < W; c++) if (g[line.idx][c] === 0) { br = line.idx; bc = c; break; }
      } else {
        for (let r = 0; r < H; r++) if (g[r][line.idx] === 0) { br = r; bc = line.idx; break; }
      }
      const g1 = copyGrid(g);
      g1[br][bc] = 1;
      const g2 = copyGrid(g);
      g2[br][bc] = 2;
      if (propagate(g2, H, W, rowClues, colClues, [[br, bc]])) stack.push(g2);
      if (propagate(g1, H, W, rowClues, colClues, [[br, bc]])) stack.push(g1);
      continue;
    }
    const placements = enumeratePlacements(line.known, line.clues, 51);
    if (placements.length === 0) continue; // contradiction (should not happen)
    if (placements.length === 1) {
      setLine(g, line, placements[0]);
      if (!propagate(g, H, W, rowClues, colClues, null)) continue;
      if (countUnknown(g) === 0) return g;
      stack.push(g);
      continue;
    }
    for (let i = placements.length - 1; i >= 0; i--) {
      const child = copyGrid(g);
      setLine(child, line, placements[i]);
      if (propagate(child, H, W, rowClues, colClues, null)) stack.push(child);
    }
  }
  return null;
}

function solvePuzzle(rowClues, colClues) {
  const H = rowClues.length;
  const W = colClues.length;
  nodes = 0; // node budget is per puzzle
  const g0 = Array.from({ length: H }, () => new Uint8Array(W));
  if (!propagate(g0, H, W, rowClues, colClues, null)) return { grid: g0, solved: false };
  if (DEBUG) console.error(`  propagate: ${countUnknown(g0)} unknown`);
  // Root probing loop: collect every force a pass finds, apply them all,
  // re-propagate, and repeat until a pass finds nothing.
  let rounds = 0;
  for (;;) {
    if (workExceeded) break;
    rounds++;
    const forces = probeAll(g0, H, W, rowClues, colClues, 500);
    if (forces.length === 0) break;
    if (DEBUG) console.error(`  probe round ${rounds}: ${forces.length} forced, ${countUnknown(g0)} unknown`);
    if (!applyForces(g0, H, W, rowClues, colClues, forces)) return { grid: g0, solved: false };
    if (countUnknown(g0) === 0) return { grid: g0, solved: true };
  }
  if (DEBUG) console.error(`  probing stalled after ${rounds} rounds, ${countUnknown(g0)} unknown`);
  if (countUnknown(g0) === 0) return { grid: g0, solved: true };
  const solved = search(g0, H, W, rowClues, colClues);
  if (solved) return { grid: solved, solved: true };
  // Give up on this puzzle: return the propagated partial grid (unknowns read as '.').
  const partial = Array.from({ length: H }, () => new Uint8Array(W));
  propagate(partial, H, W, rowClues, colClues, null);
  return { grid: partial, solved: false };
}

// ---------- parsing / output ----------
function parsePuzzle(text) {
  const lines = text.split('\n').map((l) => (l.endsWith('\r') ? l.slice(0, -1) : l));
  while (lines.length > 0 && lines[lines.length - 1].trim() === '') lines.pop();
  const parts = lines[0].trim().split(/\s+/);
  const W = Number(parts[0]);
  const H = Number(parts[1]);
  const clue = (l) => {
    const t = (l || '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  for (let r = 0; r < H; r++) rows.push(clue(lines[1 + r]));
  let colStart = 1 + H;
  // tolerate a blank separator line between the row clues and the column clues
  if (lines[colStart] !== undefined && lines[colStart].trim() === '' && lines.length > colStart + W) colStart++;
  const cols = [];
  for (let c = 0; c < W; c++) cols.push(clue(lines[colStart + c]));
  return { W, H, rows, cols };
}

function gridText(grid) {
  const out = [];
  for (const row of grid) {
    let s = '';
    for (let i = 0; i < row.length; i++) s += row[i] === 1 ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

// ---------- main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
// Smallest puzzles first, so the work budget is spent on the hard ones last.
const jobs = [];
for (const id of ids) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  jobs.push({ id, p, area: p.W * p.H });
}
jobs.sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : 1));
for (const job of jobs) {
  const w0 = work;
  const n0 = nodes;
  let grid;
  let solved;
  if (workExceeded) {
    grid = Array.from({ length: job.p.H }, () => new Uint8Array(job.p.W));
    solved = false;
  } else {
    const res = solvePuzzle(job.p.rows, job.p.cols);
    grid = res.grid;
    solved = res.solved;
  }
  if (DEBUG) {
    console.error(`${job.id} ${job.p.W}x${job.p.H} solved=${solved} work=${work - w0} nodes=${nodes - n0} workTotal=${work}`);
  }
  mkdirSync(join(O, job.id), { recursive: true });
  writeFileSync(join(O, job.id, 'solution.txt'), gridText(grid));
}
if (DEBUG) console.error(`total work=${work} nodes=${nodes} workExceeded=${workExceeded}`);
