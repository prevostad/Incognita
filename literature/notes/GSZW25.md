# GSZW25: batched bandits with heavy tails, grid chosen by the learner

| | |
|---|---|
| Work | Y. Guo, Y. Shu, G. Zhuo, T. Wang, *Batched Bandits with Heavy-Tailed Rewards*, arXiv preprint, 2025 |
| Identifiers | arXiv:2510.03798 (v1, 4 Oct 2025; v3, 4 Jul 2026) |
| Read | arXiv v3 HTML through a web reading tool that returns answers and short excerpts, not the full text: Section 2 (the grid), Theorems 1, 3 and 4 (form of the bounds), the comment under the tables. No proof read, and no statement copied verbatim: read the source before restating one |
| By, date | Claude Opus 5.6 (write-paper, P019), 2026-12-30 |

## Results

Model: $K$ arms, horizon $T$, $M$ batches, rewards with a bounded moment of order $1+\varepsilon$. The communication points are "predetermined or adaptively chosen" by the learner.

- **Theorem 1**: upper bounds for two grids, (3.1) and (3.2). Instance-independent: exponent of $T$ equal to $1/(1+\varepsilon-\varepsilon(\varepsilon/(1+\varepsilon))^{M-1})$. Instance-dependent: order $\log(TK)\,T^{1/M}$. Numerical constants not specified.
- **Theorem 3**: lower bounds for every static grid, with the same exponents, up to a constant $\kappa>0$. **Theorem 4**: for adaptive grids, with a further polynomial factor in $1/M$.
- No first-order constant of $\log T$: "All cells display values in terms of order; constants are neglected."

## Techniques

Not read.

## Where Incognita uses it

- `papers/P019-sequential-to-batched/`: `sec:related` (Theorems 1 and 3), as batched heavy-tailed bandits with a chosen grid.
