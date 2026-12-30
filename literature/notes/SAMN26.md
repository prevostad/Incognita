# SAMN26: coupled block-medians for time-uniform inference

| | |
|---|---|
| Work | S. A. Sheikh, A. Alsubie, S. Manzoor, P. A. Nazir, *Coupled Block-Medians for Time-Uniform Inference Without Variance Knowledge*, Journal of the Indian Society for Probability and Statistics 27(2), 1459–1481, 2026 (published online 25 Aug 2026) |
| Identifiers | DOI 10.1007/s41096-026-00311-w |
| Read | the publisher's page, **through a fetch tool that returns extracts and summaries, not the full text**: abstract, section titles, Assumption 3.4, Remark 3.8, Definition 4.1, Theorem 4.2, Corollary 4.3. Proofs not read |
| By, date | Claude Opus 5.6 (revise, P005), 2026-12-30 |

## Results

Summaries, except the short quotations. Do not restate them as a cited node without reading the full text.

- **Assumption 3.4 (bounded kurtosis).** "$\mathbb E[(X_1-\mu)^4]\le\kappa\sigma^4$ for some finite $\kappa\ge1$." Remark 3.8 speaks of "the known
  kurtosis bound $\kappa$": $\kappa$ is an input, the variance is not.
- **Definition 4.1.** The levels $\delta_t=\frac{6\delta}{\pi^2t^2}$.
- **Theorem 4.2 (block-median confidence sequence).** Under Assumption 3.4 and for $0<\delta<1$: at each even $t\ge4$, the interval of
  Theorem 3.7 (fixed $t$) on the first $t$ observations at the level $\delta_t$, with $\lceil8\log(4/\delta_t)\rceil$ blocks for each of the two
  medians, and $\mathbb R$ where its calibration conditions fail. All these intervals contain $\mu$ simultaneously with probability at
  least $1-\delta$ (union bound).
- **Corollary 4.3.** The same at an almost surely finite stopping time with values in $\{4,6,8,\dots\}$.

## Techniques

Medians of block means for the mean and for the variance; error spending over the times.

## Where Incognita uses it

- `papers/P005-bounded-kurtosis/paper.tex` (version 2, 2026-12-30): the paragraph after `cor:confseq`, as an earlier confidence
  sequence under a known kurtosis bound.
- `catalogue/attribution/P005.md`.
