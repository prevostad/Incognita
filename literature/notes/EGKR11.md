# EGKR11: Adaptive Hedge

| | |
|---|---|
| Work | T. van Erven, P. Grünwald, W. M. Koolen, S. de Rooij, *Adaptive Hedge*, NIPS 24, pp. 1656–1664, 2011 |
| Identifiers | arXiv:1110.6416 (v1, 28 Oct 2011; "the two papers are identical, except that this version contains an extra section of Additional Material") |
| Read | arXiv v1 PDF, text layer: §3 (the algorithm, Theorem 5 as a statement and the remark after it). Not read: the proofs, the other sections |
| By, date | Claude Opus 5.6 (revise, P017), 2026-12-27 |

## Results

- **Theorem 5 (§3).** A regret bound of AdaHedge, which restarts Hedge with a learning rate divided by $\phi$ when a budget is
  spent; its leading factor is $\frac{\phi\sqrt{\phi^2-1}}{\phi-1}$.
- **Remark after Theorem 5, verbatim up to the layout of the formulas.** "The value for $\phi$ that minimizes the leading factor is
  the golden ratio $\phi=(1+\sqrt5)/2$, for which $\phi\sqrt{\phi^2-1}/(\phi-1)\approx3.33$, but simply taking $\phi=2$ leads to a very similar
  factor of" about $3.46$.

## Techniques

Restarts in geometric progression and the optimisation of their ratio: the same function appears for the doubling trick
with regret $c\sqrt T$ (time ratio $\phi^2$), see [BK18.md](BK18.md), Corollary 10.

## Where Incognita uses it

`papers/P017-price-of-unknown-horizon/`: after `prop:value`, and in the source list, for the ratio of the restarts.
