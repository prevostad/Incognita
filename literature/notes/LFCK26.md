# LFCK26: Sample-mean anchored Thompson sampling for offline-to-online learning with distribution shift

| | |
|---|---|
| Work | B. Li, Y. Fu, W. Chen, F. Kong, *Sample-Mean Anchored Thompson Sampling for Offline-to-Online Learning with Distribution Shift*, arXiv preprint, 2026 |
| Identifiers | arXiv:2605.10289 (v1 11 May 2026, v2 14 May 2026) |
| Read | arXiv:2605.10289v2 PDF: text layer of §3 (p. 3); page images of pp. 5–6 (Algorithm 1, §4 discussion, §5 with Theorem 1 and the discussion after it). Not read: §§1–2, the proof sketch (§6), the experiments, the appendices |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04 |

The assumption of §3 and Theorem 1 are copied verbatim; the rest is summarised.

## Setting (§3, p. 3)

$K$ arms with online laws $P^{(\rm on)}_i$ on $[0,1]$ of means $\mu^{(\rm on)}_i$, arm $1$ the unique optimal arm; for
each arm an offline sample of size $N_i$, i.i.d. from an offline law $P^{(\rm off)}_i$ on $[0,1]$ of mean
$\mu^{(\rm off)}_i$. Verbatim: "we assume that for each arm $i$, there exists a known upper bound $V_i\ge0$ such
that $|\mu^{(\rm off)}_i-\mu^{(\rm on)}_i|\le V_i$." The authors call this assumption "information-theoretically
necessary", citing lower bounds of other works (not read). Regret (1): $T\mu^{(\rm on)}_1$ minus the
expected sum of rewards.

## Results

- **Algorithm 1, Anchor-TS (p. 5), summary.** Each arm's score is the median of the online sample mean, a
  sample of a Gaussian online posterior, and a sample of a Gaussian "hybrid" posterior that pools the
  offline and online samples, shifted to the right by $Z_{i,t}=N_iV_i/(T_i(t)+N_i)$.
- **Theorem 1 (p. 6), verbatim.** "The cumulative regret of Algorithm 1 can be bounded by
  $$\mathrm{Reg}(T)\le O\left(\sum_{i\ne1}\Delta_i\left(\left(\frac{C_1\log T}{\Delta_i^2}-N_i\left(1-\frac{3\omega_i}{\Delta_i}\right)_+\right)_++\left(\frac{C_2\log T}{\Delta_i^2}-N_1\right)_++\frac{C_3}{\Delta_i^2}\right)\right),$$
  where $C_1,C_2,C_3$ are constants, $(\cdot)_+$ represents $\max\{\cdot,0\}$, $\omega_i:=V_i+\mu^{(\rm off)}_i-\mu^{(\rm on)}_i$
  represents the effective discrepancy by adding $V_i$ in the hybrid posterior distribution."
- No lower bound is stated in the parts read.

## Where Incognita uses it

`papers/P002-transfer-drift-between-laws/`: `sec:related` and the list "Closest related work" ("With biased
offline data, the bias is bounded through the means only [CL24, (4)], [LFCK26]"; "the bias is bounded
through the means only"). Consistent with the assumption of §3: the shift is controlled only through
$|\mu^{(\rm off)}_i-\mu^{(\rm on)}_i|\le V_i$.
