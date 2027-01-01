# LKPMB23: value of the best policy in general linear contextual bandits

| | |
|---|---|
| Work | J. N. Lee, W. Kong, A. Pacchiano, V. Muthukumar, E. Brunskill, *Estimating optimal policy value in general linear contextual bandits*, arXiv 2023 |
| Identifiers | arXiv 2302.09451 (v1, 19 Feb 2023) |
| Read | arXiv PDF, text layer: §4 (Algorithms 2 and 3, statements of Theorems 2, 3 and 4). Not read: the proofs, §3, the experiments |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Theorem 2.** An upper bound of the value of the best policy, tight up to $\sqrt{\log K}$, is estimated at the rate $d^{1/4}/\sqrt n$; it is the value itself for Gaussian features.
- **Theorem 3.** Model selection between two nested linear models with a regret of order $T^{2/3}$, logarithmic in $K$ for the leading term.
- **Theorem 4.** A test of the improvement of a set of treatments on a control with power at $\Delta\gtrsim\sqrt{d/p}+d^{1/4}/\sqrt n$ ($p$ unlabelled contexts, $n$ observations).

## Where Incognita uses it

- P021: related work, next to `thm:covariates`. No proof uses it.
