# BKM20: Sub-sampling for efficient non-parametric bandit exploration (RB-SDA, LB-SDA)

| | |
|---|---|
| Work | D. Baudry, E. Kaufmann, O.-A. Maillard, *Sub-sampling for Efficient Non-Parametric Bandit Exploration*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020), pp. 5468–5478 |
| Identifiers | arXiv 2010.14323 (v1, 27 Oct 2020, the only version on the arXiv page read) |
| Read | arXiv:2010.14323v1 PDF, text layer (`pdftotext -layout`): abstract, §1, §2 (the SDA framework, Algorithm 1, "Particular instances", "Links with existing algorithms"), the end of §4. Not read: the theorems of §3, the proofs, §5 in full, the appendices, the NeurIPS PDF |
| By, date | Claude Opus 5.6 (revise, P010), 2026-12-28 |

## Results

- **Sub-sampling Duelling Algorithms, §2, Algorithm 1.** At each round the leader (the most pulled arm) duels with every
  other arm $k$: arm $k$ wins if its empirical mean exceeds the mean of a sub-sample, of the same size $N_k$, of the history
  of the leader. The winners are pulled; if there is none, the leader is.
- **The last-block sampler, §2, "Particular instances".** For a history of size $m$ and a sub-sample of size $n$, "Last
  Block (LB) which returns {m − n + 1, ..., m}". It is one of the two deterministic samplers that the authors propose; the
  algorithm built on it is LB-SDA.
- Its analysis is left to future work (end of §4); it is done in [BRC21](BRC21.md), Theorem 1.

## Techniques

- The duels and the sub-sampling are credited to BESA (Baransi et al., 2014) and SSMC (Chan, 2020). SSMC takes the block
  of consecutive observations of smallest mean, not the last one. No earlier source is given for the last block.

## Where Incognita uses it

- `papers/P010-deterministic-vs-adaptive-sources/` (version 2, `sec:related`, `sec:attribution`): an earlier average over
  the last block of observations of one arm. The purpose differs: BC-UCB builds a confidence bound on the last block of a
  source sample.
