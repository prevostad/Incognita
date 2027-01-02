# DET26: The Brownian scanning problem over a fixed horizon

| | |
|---|---|
| Work | H. Doerks, E. Ekström, T. Tolonen-Weckström, *The Brownian scanning problem over a fixed horizon*, arXiv preprint, 2026 |
| Identifiers | arXiv 2612.07553 (v1, 4 December 2026, math.PR) |
| Read | The arXiv HTML of v1 through a summarising tool: abstract, Section 1 (problem and criteria), statement of Theorem 6.4. Not read: the proofs, Section 8 (higher dimensions), the bibliography. The statements below are paraphrases, not quotations |
| By, date | Claude Opus 5.6 (write-paper, P020), 2027-01-01 |

## Results

- **Problem.** A Brownian motion in dimension 3 has exactly one coordinate with a drift, of known size; the
  coordinate is unknown, with a prior. A fixed total observation time is divided dynamically between the coordinates.
  Criterion: the probability of naming the drifting coordinate at the end.
- **Theorem 6.4 (statement only).** Explicit value function; the strategies "follow the leader" and "follow the
  runner-up" are both optimal. The extension to higher dimensions is announced in Section 8 (not read).
- Nothing on the regret, nor on a limit when the number of coordinates tends to infinity, in the parts read.

## Techniques

Change of measure and a verification theorem for an explicit candidate; perturbed geometric Brownian motion (not checked).

## Where Incognita uses it

`papers/P020-many-arms-constant/`, Section `sec:related` only (comparison; no result is used).
