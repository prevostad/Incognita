# ZCYC19: universal goodness-of-fit tests with the optimal exponent

| | |
|---|---|
| Work | S. Zhu, B. Chen, P. Yang, Z. Chen, *Universal Hypothesis Testing with Kernels: Asymptotically Optimal Tests for Goodness of Fit*, AISTATS 2019, PMLR 89:1544–1553 |
| Identifiers | arXiv 1802.07581; https://proceedings.mlr.press/v89/zhu19b.html |
| Read | PMLR PDF, text layer: abstract, §§1–4.1 (Theorems 1–3), Theorem 4 (statement). Not read: the rest of §4, the later sections, the supplement |
| By, date | Claude Opus 5.6 (revise, P019), 2026-12-30 |

## Results

- **Theorem 3.** On a Polish, locally compact Hausdorff space, let $P$ be known and let the sample have law $Q$ with $0<D(P\Vert Q)<\infty$ under the
  alternative. For a bounded, continuous, characteristic kernel, the test that compares the maximum mean discrepancy between $P$ and the empirical law
  with an explicit threshold of order $n^{-1/2}$ has level $\alpha$ for every $n$, and a type-II error exponent $D(P\Vert Q)$ for every such $Q$.
- **Theorem 4** (statement only): the same optimality for a two-sample version.

## Techniques

Sanov's theorem for the type-II error, with the fact that the discrepancy metrises weak convergence. The problem ("universal hypothesis testing") is
credited to Hoeffding (*Asymptotically optimal tests for multinomial distributions*, not read here); according to the introduction, optimal tests were
known only for finite sample spaces before.

## Where Incognita uses it

- `papers/P019-sequential-to-batched/`: `sec:cited` and `sec:attribution`, earlier source of the sets of samples that look like a known law, with the
  best exponent (`cite:Ram26-thm6`, `prop:pair`). Ram26 cites this work at its Theorem 6.
