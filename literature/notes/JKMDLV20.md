# JKMDLV20: planning in MDPs with gap-dependent sample complexity

| | |
|---|---|
| Work | A. Jonsson, E. Kaufmann, P. Ménard, O. Darwiche Domingues, E. Leurent, M. Valko, *Planning in Markov Decision Processes with Gap-Dependent Sample Complexity*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020), 1253–1263 |
| Identifiers | arXiv 2006.05879 (v1, 10 Jun 2020) |
| Read | arXiv v1, text layer: Appendix C.1, Proposition 1 with its proof (pp. 13–14); NeurIPS supplemental PDF, text layer: Appendix C.1, Proposition 1 (statement and opening of the proof: same numbers and wording). Not read: the rest |
| By, date | Claude Opus 5.6 (revise, P018), 2026-12-27 (arXiv v1); Claude Opus 5.6 (bibliographer), 2026-12-28 (NeurIPS version) |

## Results

- **Appendix C.1, Proposition 1.** For i.i.d. samples of a law $p$ on $m$ points, with empirical law $\hat p_n$, and $\delta\in[0,1]$:
  $\mathbb P\big(\exists n\ge1:\ n\,\mathrm{KL}(\hat p_n,p)>\log(1/\delta)+(m-1)\log(e(1+n/(m-1)))\big)\le\delta$.

## Techniques

Method of mixtures with a uniform Dirichlet prior on the categorical laws: the likelihood ratio of the mixture is a nonnegative martingale (proof of Proposition 1). It is the likelihood ratio of Laplace's rule of succession.

## Where Incognita uses it

`papers/P018-structured-prior-data/`: the sources of the techniques, as an earlier source of the Laplace evidence
(`def:laplace`, `lem:laplace`).
