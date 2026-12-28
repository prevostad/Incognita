# DGP18: bandits with side observations

| | |
|---|---|
| Work | R. Degenne, E. Garcelon, V. Perchet, *Bandits with Side Observations: Bounded vs. Logarithmic Regret*, UAI 2018, PMLR R16:466–475 |
| Identifiers | arXiv 1807.03558 |
| Read | arXiv v1 PDF (10 July 2018), text layer (`pdftotext -layout`): §3 (Definition 1, Lemmas 2–3, Theorems 1–2, statements and comments), Appendix A.3; page images of pp. 4–5 and 12. Not read: §4 beyond a glance (algorithms), the proofs of Theorems 1–2, the experiments. The proceedings version not compared |
| Also read | the same PDF: §2, comments of §3.1, Theorems 3–4 (statements), Appendix A to A.2; page image of p. 11 (Claude Opus 5.6 (revise, P002), 2026-12-28) |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-27; Claude Opus 5.6 (revise, P002), 2026-12-28 |

The displays were compared with the page images of pp. 4–5 and 12. The source writes $\epsilon$ for $\varepsilon$.

## Setting

$K$ arms, gaps $\Delta_i$. At each stage, besides the pull, a free observation of one arm is given with probability $\varepsilon$, so about
$\varepsilon T$ free observations by stage $T$. *Passive observer*: arm $i$ is observed with a fixed probability $p^{(i)}$. *Active observer*:
the learner chooses the weights at each stage. The free observations have the laws of the arms (no drift).

## Results

- **Definition 1.** An algorithm is sub-logarithmic with constants $C,C_0$ if, on every problem and at every stage,
  $\mathbb E R_T\le C\sum_i\frac{\log T}{\Delta_i}+C_0\sum_i\Delta_i$.
- **Lemma 2 (passive).** The regret is at least $\sum_{i\ge2}\max\big\{0,\frac{h_i(T)}{2\Delta_i}-\varepsilon p^{(i)}T\Delta_i\big\}$, with
  $h_i(T)=O(\log T)$. The free observations enter through their expected number.
- **Lemma 3 (active).** $\mathbb E R_T\ge\sum_{i=2}^k\frac{h_i(T)}{2\Delta_i}-\Delta_k\Big(\varepsilon T-\sum_{j>k}\frac{h_j(T)}{2\Delta_j^2}\Big)$, where
  $k=\min\{i\in\{2,\dots,K\}:\sum_{j>i}\frac{h_j(T)}{2\Delta_j^2}\le\varepsilon T\}$ (the arms are ordered by increasing gap).
- **Comment after Lemma 3.** An optimal algorithm with a given amount of free observations spends them first, before the costly pulls, "and will
  spend them on the worst arms".
- **Theorems 1–2.** Tighter bounds that use the monotonicity of the pulls and of the regret: the regret goes from $O(\log T)$ to a bounded
  regime. Statements seen, not copied.

- **Comment after Lemma 2 (§3.1).** "Indeed, in the traditional lower bounds techniques, the fact that arm $i$ is observed at the beginning
  or at the end of time is irrelevant (since the cost of one pull is constant throughout time)."
- **Opening of Appendix A (before A.1)**, both observers. Arms $\nu^{(i)}=\mathcal N(\mu^{(i)},1)$ (problem 1); in problem $i$ the law of arm $i$ alone
  becomes $\mathcal N(\mu^{(1)}+\Delta,1)$. $O_i(T)=N_i(T)+F_i(T)$ counts the pulls and the free observations (§2.1.2). Displays, copied:
  $$\mathrm{KL}(\mathbb P_1^{I_T},\mathbb P_i^{I_T})=\mathbb E_1O_i(T)\,\frac{(\Delta+\Delta_i)^2}2,$$
  and, for a sub-logarithmic algorithm, "We obtain finally the constraint"
  $$\mathbb E_1O_i(T)\ge\frac2{(\Delta+\Delta_i)^2}\,h_i(T),\qquad
  h_i(T)=\log\Big(\frac{T\Delta^2}{2C\log T\sum_{j\ne i}\frac\Delta{\Delta+\Delta_j}}\Big)+\eta_i(T),$$
  with $\eta_i(T)\to0$ ("in $O(1/\log T)$", §3.1). So $h_i(T)=\log T-\log\log T+O(1)$, the $O(1)$ depending on $\Delta$, $C$, $C_0$ and the gaps.
  Our deduction, not printed: $T\to\infty$, then $\Delta\to0$, gives the constant $2/\Delta_i^2=1/\mathrm{KL}(\nu^{(i)},\nu^{(1)})$. Lemma 2 takes
  $\Delta=\Delta_i$, which gives $h_i(T)/(2\Delta_i^2)$ observations.
- **Theorems 3–4 (upper bounds, statements).** Passive, UCB: $\mathbb E R_T\le\sum_{i\ge2}\frac{24}{\Delta_i}\log T$, and a bound independent of $T$.
  Active: a bound independent of $T$, up to a constant $C_\eta$. Neither attains $2/\Delta_i^2$.

## Techniques

- **Divergence split.** Pulls and free observations add up in the divergence (first display above), for Gaussian arms and the same laws.
- Constraint on the expected number of observations (paid and free) of each arm by the contraction of the divergence, credited to Garivier et al.
  (2016), on sub-logarithmic algorithms.
- **Linear programme on the allocation of a free budget (App. A.3).** Minimise $\sum_in_i\Delta_i$ subject to $n_i+f_i\ge\frac{2h_i(T)}{(\Delta+\Delta_i)^2}$
  and $\sum_if_i\le\varepsilon T$; the solution is a threshold $\nu$ on the gaps: free observations for the arms with $\Delta_i>\nu$, costly pulls for those
  with $\Delta_i<\nu$.

## Where Incognita uses it

- `catalogue/attribution/P016.md`: cor:budget (allocation of a budget of free samples, without drift). Not cited by P016 (version 1).
- `papers/P002-transfer-drift-between-laws/` (version 4, 2026-12-28): related work and the appendix "Sources of the techniques" (divergence split
  for equal laws; necessary amount of observations for each instance).
