# KVB20: value of the best policy of a contextual bandit with a sublinear number of observations

| | |
|---|---|
| Work | W. Kong, E. Brunskill, G. Valiant, *Sublinear optimal policy value estimation in contextual bandits*, AISTATS 2020, PMLR 108:4377-4387 |
| Identifiers | arXiv 1912.06111 (v2, 13 Dec 2019) |
| Read | arXiv PDF, text layer: §§1-4, statements of Theorems 1-3 and Corollaries 1-3, Algorithms 1-2, and §12 (lower bound for adaptive algorithms) up to the computation of the density. Not read: the other proofs, the experiments |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Setting.** Disjoint linear contextual bandit: reward of the arm $a$ equal to $\beta_a^Tx+b_a$ plus noise, contexts $N(0,\Sigma)$, $K$ arms, parameters and noise variance bounded.
- **Corollary 1.** $\Sigma$ known, $\epsilon\ge d^{-1/4}$ up to $\log K$: the value of the best policy is estimated up to $\epsilon$ with $O(\sqrt d\,K\log K\log(K/\delta)/\epsilon^2)$ observations, by a U-statistic for $\beta_a^T\beta_{a'}$ (Algorithm 2, from Kong and Valiant 2018).
- **Theorem 1.** Necessary up to $\log K$ for passive algorithms. **Theorem 2.** For adaptive algorithms, $C\sqrt d\,K/(\epsilon^2\log^{3/2}(dK))$ rounds are necessary. Proof: Gaussian prior, explicit density of the trajectories, concentration of all the submatrices of contexts.
- **Corollaries 2, 3.** Unknown covariance: worse exponent of $d$, or a set of $\Theta(d)$ unlabelled contexts.

## Where Incognita uses it

- P021: compared with `thm:covariates` (the least product of two regrets when arm 1 is trusted). No proof uses it: the estimates and the lower bound are proved there by other arguments.
