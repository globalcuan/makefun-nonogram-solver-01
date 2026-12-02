[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/globalcuan/makefun-nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/globalcuan/makefun-nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# nono-bp — an exact nonogram solver

A [make.fun nonogram-solver-01](https://make.fun/bounty/nonogram-solver-01-run-20261202) entry. `main.ts` (Node 22, standard library only, no dependencies) solves a set of 10 nonograms per run, including puzzles that pure line solving cannot finish (the generator rejects those it can). It combines an exact line-placement DP with propagation, belief propagation with cavity-corrected messages and confidence decimation, pin-and-search ladders, min-flip local repair, and a probing DFS fallback. All budgets are deterministic work counts, never the clock, so two runs of the entry produce byte-identical output.

Run: `MAKEFUN_INPUT_DIR=<dir with i001..i010/puzzle.txt> MAKEFUN_OUTPUT_DIR=<out> node main.ts`.
