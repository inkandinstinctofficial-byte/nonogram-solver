# Nonogram solver

Entry for the make.fun bounty "Build the best nonogram solver, 2 December 2026".

## What it is

`main.ts` (plain JavaScript, no TypeScript-only syntax) solves a whole set of
nonogram puzzles in one run. The grader invokes it as `node /bot/main.ts
/input /output`; it reads `/input/<id>/puzzle.txt` for every instance and
writes `/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row).

## How it works

- **Exact line solving** — each row/column is solved by a two-table DP
  (forward/backward over block placements) that finds the exact intersection
  of all placements consistent with the known cells. That is the strongest
  possible line propagation: every cell forced by the line alone is found.
- **Propagation to a fixpoint** over rows and columns with a worklist, so a
  cell fixed in one line immediately re-solves the lines crossing it.
- **Single-cell probing** — when propagation stalls, try a cell both ways;
  if one way contradicts, the other value is forced.
- **Deterministic DFS** — if probing finds nothing, branch on the unknown
  cell of the most-constrained line, filled first, with propagation at each
  node. No clock reads, no randomness, fixed iteration order, so the two
  grading runs produce byte-identical output.
- **Work budget, not wall time** — search is bounded by counting line-solve
  calls, so a harder final set cannot make the program time out by running
  longer on a slower machine; puzzles that run out of budget get a
  valid-format partial grid instead.

## Run locally (practice set)

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=../nonogram-solver-01-run-20261202-kit/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Licence

MIT — see LICENSE.
