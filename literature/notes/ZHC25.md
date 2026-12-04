# ZHC25: Linear bandits on ellipsoids: minimax optimal algorithms

| | |
|---|---|
| Work | R. Zhang, H. Hadiji, R. Combes, *Linear Bandits on Ellipsoids: Minimax Optimal Algorithms*, COLT 2025, PMLR 291 (see `bibliography.json`) |
| Identifiers | arXiv:2502.17175 (v2, 6 Nov 2026, read here) |
| Read | arXiv v2 PDF: page images of pp. 4, 5 and 8 (§2: Theorem 2.1, the start of its proof and footnote 1; §3.2: Lemmas 3.2–3.3, Theorem 3.1, Corollary 3.1 and its proof); text layer of p. 9 (§3.3, Theorem 3.2). Not read: §1, the rest of the proof of Theorem 2.1, §4–§5, the appendices |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03 |

## Results

Rewards $\sigma^2$-sub-Gaussian (Gaussian of variance $\sigma^2$ in the lower-bound construction), action set an ellipsoid
$\{x:\|x-c\|_{A^{-1}}\le1\}$, $\|\theta\|_A=\sqrt{\theta^\top A\theta}$.

- **Theorem 2.1 (p. 4, page image), verbatim.** "For any algorithm, any $B>0$, any $T\ge1$ and any
  $\theta\in\mathcal E_A(B)=\{\theta\in\mathbb R^{d+2},\|\theta\|_A=B\}$ there exists a bandit problem with mean-rewards vector $\theta'\in\mathcal E_A(B)$
  in a neighbourhood of $\theta$ such that $\|\theta-\theta'\|^2_A\le\min(\sigma dB/\sqrt T,4B^2)$ and:
  $$R_T(\theta')\ge\min\Bigl(\frac{\sigma d\sqrt T}{16},\frac{BT}4\Bigr)."$$
  The ambient dimension is $d+2$: the Assouad-type construction perturbs $d$ coordinates orthogonal to
  $\mathrm{Span}(A^{1/2}\theta,A^{-1/2}c)$. Footnote 1: the COLT 2025 version and the previous arXiv version "contain a typo
  where we used the inverse of $A$"; "The lower bound remains the same."
- **Theorem 3.1 (p. 8, page image), verbatim.** "Consider $\mathcal X=\{x\in\mathbb R^d:\|x\|_{A^{-1}}\le1\}$ a centered ellipsoid. The
  regret of E2TC tuned with $\alpha=3$ admits the upper bound for any $\theta\in\mathbb R^d$ and any $T\ge0$:
  $$R_T(\theta)\le6d\sigma\sqrt T+\frac{984\,\sigma^2d^2}{\|\theta\|_A}\overline{\log}\Bigl(\frac{T\|\theta\|_A^2}{\sigma^2d^2}\Bigr)+290\,d\|\theta\|_A+2T\|\theta\|_Ae^{(2d/3-(2/9)\sqrt T\|\theta\|_A/\sigma)^-}."$$
  (The logarithm is printed with an overline and the exponent with a superscript "$-$"; their definitions are
  not on the pages read.)
- **Corollary 3.1 (p. 8), verbatim.** "E2TC is locally asymptotically minimax optimal: for any $\theta\in\mathbb R^d$,
  $R_T(\theta)=\mathcal O\bigl(\min(\sigma d\sqrt T+d\|\theta\|_A,T\|\theta\|_A)\bigr)$."
- **Theorem 3.2 (p. 9), text layer.** Arbitrary ellipsoid $\{x:\|x-c\|_{A^{-1}}\le1\}$, $\alpha=3$, E2TC with Reduction 2:
  $R_T(\theta)\le7d\sigma\sqrt T+\frac{2622\sigma^2d^2}{\|\theta\|_A}\log(\cdots)+2T\|\theta\|_Ae^{(\cdots)}+392\,d\|\theta\|_A$ (arguments garbled in the extraction).

## Techniques

Lower bound: $2^d$ alternatives $\theta(\xi)=A^{-1/2}\phi(\xi)$, $\phi(\xi)=B[e_{d+1}\sqrt{1-\varepsilon^2}+\frac\varepsilon{\sqrt d}\sum_i\xi_ie_i]$, all of norm $B$, with
stopping times $\tau_i(T)$, Pinsker and the divergence of [LS, Exercises 14.7 and 15.8] (pp. 4–5). Upper bound:
explore–explore–then–commit, a warm-up phase estimating $\|\theta\|_A$ with a least-squares concentration bound
(Lemma 3.3, after Hsu et al. 2011).

## Where Incognita uses it

`roadmaps/StochasticBandits/KNOWN.md`, K74 (checked 2026-12-03): the constants $\frac1{16}$, $\frac14$ of Theorem 2.1 and the
leading term $6d\sigma\sqrt T$ of Theorem 3.1, both left "to be checked" there, are as K74 reads them. K74 does not say
that the lower bound of Theorem 2.1 is stated for $\theta\in\mathbb R^{d+2}$ (so in dimension $d$ it gives the factor $d-2$).
