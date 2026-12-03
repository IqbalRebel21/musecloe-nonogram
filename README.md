# Nonogram Solver

[![bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/IqbalRebel21/musecloe-nonogram/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/IqbalRebel21/musecloe-nonogram/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Exact DP line solving + propagation over a dirty-line worklist, belief
propagation for a static branch order, then depth-first search with full
backtracking (probe-based search as fallback). Deterministic (no clock, no
randomness). Local practice: **900,000/1,000,000 (9/10)** in ~28 s (wall
budget 60 s). Run: `node main.ts` (`MAKEFUN_INPUT_DIR` /
`MAKEFUN_OUTPUT_DIR` override `/input` / `/output` locally).
