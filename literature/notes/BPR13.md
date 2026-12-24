# BPR13: Bounded regret in stochastic multi-armed bandits

| | |
|---|---|
| Work | S. Bubeck, V. Perchet, P. Rigollet, *Bounded regret in stochastic multi-armed bandits*, COLT 2013, PMLR 30:122–134 |
| Identifiers | arXiv 1302.1611; https://proceedings.mlr.press/v30/Bubeck13.html |
| Read | PDF, text layer: abstract, §4 (Lemma 4, Theorem 5 and its proof, Theorem 6 and its proof). §§1–3 not read, except the abstract |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24 |

## Results

Two arms with laws $\nu=\nu_1\otimes\nu_2$, regret $R_n(\nu)$.

- **Lemma 4, verbatim** (credited there to Tsybakov 2009, Chapter 2). "Let $\rho_0,\rho_1$ be two probability distributions supported on
  some set $\mathcal X$, with $\rho_1$ absolutely continuous with respect to $\rho_0$. Then for any measurable function
  $\psi:\mathcal X\to\{0,1\}$, one has
  $\mathbb P_{X\sim\rho_0}(\psi(X)=1)+\mathbb P_{X\sim\rho_1}(\psi(X)=0)\ge\frac12\exp(-\mathrm{KL}(\rho_0,\rho_1))$."
- **Theorem 5, verbatim.** "Let $\nu=\mathcal N(0,1)\otimes\mathcal N(-\Delta,1)$ and $\nu'=\mathcal N(-\Delta,1)\otimes\mathcal N(0,1)$. Then
  for any policy, and for every $n\ge1$, $\max(R_n(\nu),R_n(\nu'))\ge\frac1{4\Delta}$."
- **Proof of Theorem 5.** The policy is given $t$ rewards of each arm at time $t$, and Lemma 4 is applied at each round:
  $\max(R_n(\nu),R_n(\nu'))\ge\frac\Delta2\sum_{t=1}^n(\mathbb P_\nu(I_t=2)+\mathbb P_{\nu'}(I_t=1))\ge\frac\Delta4\sum_{t=1}^n\exp(-t\Delta^2)$, and the
  proof ends with "$\ge\frac1{4\Delta}$".
- **Theorem 6, verbatim.** "Let $\nu=\delta_0\otimes\mathcal N(-\Delta,1)$ and $\nu'=\delta_0\otimes\mathcal N(\Delta,1)$. Then for any policy,
  and any $n\ge1$, $\max(R_n(\nu),R_n(\nu'))\ge\frac{\log(n\Delta^2/2)}{4\Delta}$."

**Remark of the reader (not in the source).** The last inequality in the proof of Theorem 5 does not hold as printed:
$\sum_{t=1}^n e^{-t\Delta^2}<\sum_{t\ge1}e^{-t\Delta^2}=1/(e^{\Delta^2}-1)<1/\Delta^2$. The statement itself fails for small $n\Delta^2$: a regret is at
most $n\Delta$, which is below $1/(4\Delta)$ when $n\Delta^2<1/4$. The bound by the sum, $\frac\Delta4\sum_{t\le n}e^{-t\Delta^2}$, is what the proof
gives; it is of order $1/\Delta$ when $n\Delta^2\ge1$ and $\Delta$ is bounded. Use the sum.

## Techniques

A testing lower bound (Lemma 4) at every round, then the sum over the rounds of a bound that is exponential in $t$ (proofs of Theorems 5
and 6).

## Where Incognita uses it

`catalogue/attribution/P001.md`: an earlier source, for two arms, of the summation over the rounds in `thm:bounds`. The paper P001 does
not cite it (version 7).
