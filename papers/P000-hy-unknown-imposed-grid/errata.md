# Errata of P000-hy-unknown-imposed-grid

## E1 (2026-12-02, owner, Adrien Prevost)
- Node: lem:distinct
- Problem: part (ii) is false as printed when $M_x<0$: if no $j\in[2,L]$ has $P(j)$ and $n_j(a)>0$, the hypothesis holds vacuously and the sum is $0>M_x$. The hypothesis $M_x\ge0$ is missing. No use is affected: the paper's only use of (ii), Step 3 of the proof of the upper bound (`\stp3`, the $P^1$ part of $\Sigma_{\mathcal G}$), has $M_x=K+\log t_L/d_a+C\varepsilon\log t_L\ge0$. Owner's decision (answer to the Ask-owner question of #154): state (ii) with the hypothesis $M_x\ge0$ in the next version; no other change.
- Evidence: the frozen statement `Incognita.Statements.P000.distinct_counts` (#154) adds $M\ge0$ for this reason (row `degenerate case | paper` of its `## Paper issues`).
- Revised in the version of 2026-12-03: `lem:distinct` (ii) now opens with "Let $M_x\ge0$"; its proof treats the case where no batch $j\in[2,L]$ has $P(j)$ and $n_j(a)>0$ (the sum is $0\le M_x$); Step 3 of the proof of `lem:decompC` notes that its $M_x$ is $\ge0$. No other statement changed.
Resolved by the version of 2026-12-03: no frozen statement changes (the frozen statement `Incognita.Statements.P000.distinct_counts` already assumes $M\ge0$ in (ii), the hypothesis $M_x\ge0$ of version 5, and matches `lem:distinct` (i), (ii) of version 5 with no other difference).
