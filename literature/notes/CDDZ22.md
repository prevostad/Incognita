# CDDZ22: initial hints in stochastic linear bandits

| | |
|---|---|
| Work | A. Cutkosky, C. Dann, A. Das, Q. Zhang, *Leveraging Initial Hints for Free in Stochastic Linear Bandits*, ALT 2022, PMLR 167:282-318 |
| Identifiers | arXiv 2203.04274 |
| Read | arXiv PDF, text layer: abstract, beginning of §1, statements of Theorems 1, 2, 11, 13 and of Lemma 12, the paragraphs before Theorems 1 and 13. Not read: the proofs |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Setting.** Linear bandits on the unit ball, $d$ dimensions, unknown $\theta^\star$, a hint $h$ with $\|h\|=1$. The hint-based regret $R^h_T$ compares the learner with the one that always plays $h$.
- **Theorem 1 (lower bound).** For every hint and every algorithm there is a family of instances with parameters of norm $\Theta(1)$ on which $R_T=\Omega(dT/R^h)$ for one of them, where $R^h$ is the largest hint-based regret of the family.
- **Theorem 13 (upper bound).** If $G\le\sqrt T$ and $\|\theta^\star\|\ge d/G$: hint-based regret $O(G\log T)$ and regret $O(dT\log(T)/G)$.
- So the product is of order $dT$, up to logarithms, smaller than the square $d^2T$ of the minimax regret.

## Where Incognita uses it

- P021: the remark after `thm:context-insurance` and the open question `oq:least-product` (the square of the minimax regret is not always the least product). No proof uses it.
