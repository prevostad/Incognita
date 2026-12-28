# BSX22: online pricing with offline data

| | |
|---|---|
| Work | J. Bu, D. Simchi-Levi, Y. Xu, *Online Pricing with Offline Data: Phase Transition and Inverse Square Law*, Management Science 68(12), 8568–8588, 2022 |
| Identifiers | DOI 10.1287/mnsc.2022.4322, arXiv 1910.08693 |
| Read | arXiv v7 PDF (17 November 2021), text layer: in §2, the paragraphs on Shivaswamy and Joachims (2012) and on Gur and Momeni (2019); Appendix G to the paragraph after Proposition EC.4. Not read: the pricing results. Earlier arXiv versions and the journal version not compared |
| By, date | Claude Opus 5.6 (revise, P002), 2026-12-28 |

## Results (Appendix G, multi-armed bandits with offline data)

$K$ sub-Gaussian arms, $H_i$ offline observations of arm $i$ from its reward law, $\Delta$ a lower bound on the gaps, $R^*(T,H_1,\dots,H_K)$ the
smallest worst-case regret over the class.

- **Proposition EC.4.** "There exist positive constants $C_1,C_2,C_3,C_4$ such that the optimal regret" satisfies
  $$R^*\le\sum_{i=1}^K\Delta_i\Big(\frac{8\log(T+H_i)}{\Delta_i^2}-H_i\Big)^++C_1\quad\text{(EC.44)},\qquad
  R^*\ge C_2\sum_{i=1}^K\Delta\Big(\frac{\log T}{\Delta^2}-C_3H_i+\frac1{\Delta^2}\log\frac{C_4\Delta^2}K\Big)^+\quad\text{(EC.45)}.$$
  The upper bound "is provided in Theorem 2 of Shivaswamy and Joachims (2012), and the regret lower bound is implied from Theorem 1 of Gur and
  Momeni (2019)" (GM22, arXiv version).
- The text after it: for $\Delta=\Omega(T^{-1/2})$, the optimal rate decreases from $\Theta(\log T/\Delta)$ to a constant "when the number of
  offline observations for each arm exceeds $\Theta(\log T/\Delta^2)$". Orders only, in the worst case.

## Where Incognita uses it

`papers/P002-transfer-drift-between-laws/` (version 4, 2026-12-28): related work and the appendix "Sources of the techniques" (the amount of
history without drift that is sufficient and necessary, in order).
