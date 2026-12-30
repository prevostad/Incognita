# AJG20: Optimal δ-correct best-arm selection for heavy-tailed distributions

| | |
|---|---|
| Work | S. Agrawal, S. Juneja, P. Glynn, *Optimal δ-Correct Best-Arm Selection for Heavy-Tailed Distributions*, Proceedings of the 31st International Conference on Algorithmic Learning Theory (ALT), PMLR 117:61–110, 2020 |
| Identifiers | proceedings.mlr.press/v117/agrawal20a.html; arXiv:1908.09094 |
| Read | PMLR PDF, text layer: the class (1); the set $R_2$, Theorems 11 and 12 (statements); App. C.3 (Lagrangian, Lemmas 25–26, statements; start of C.3.1); App. C.4, Lemma 27. By earlier sessions (see `index.md`): the proof of Lemma 27, the start of the proof of Theorem 11, Lemma 1 with the opening of its proof |
| By, date | Claude Opus 5.6 (revise, P005), 2026-12-30; Claude Opus 5.5 (bibliographer), 2026-12-18 and 2026-12-19 |

## Results

Statements copied from the text layer; formulas rebuilt in LaTeX.

- **The class $\mathcal L$, (1).** The laws $\eta$ with $\mathbb E_\eta f(|X|)\le B$, for a known $B$ and a known $f$, continuous, non-negative
  and convex with $f(y)/y\to\infty$. The text before Theorem 12 uses the strict convexity of $f$. (Summary, not verbatim.)
- **The dual set (p. 9).** "$R_2=\{(\lambda_1,\lambda_2):\lambda_1\ge0,\lambda_2\ge0,$ and $\forall y\in\Re,\ 1-(y-x)\lambda_1-(B-f(|y|))\lambda_2\ge0\}$.
  Note that for $(\lambda_1,\lambda_2)\in R_2$, due to strict convexity of $f$, there can be at most one $y_0$ such that
  $1-(y_0-x)\lambda_1-(B-f(|y_0|))\lambda_2=0$."
- **Theorem 12.** "For $\eta\in\mathcal P(\Re)$ and $x$ such that $x\ge m(\eta)$ and $f(|x|)<B$,
  $\mathrm{KL}_{\inf}(\eta,x)=\max_{(\lambda_1,\lambda_2)\in R_2}\mathbb E_\eta(\log(1-(X-x)\lambda_1-(B-f(|X|))\lambda_2))$. (14)
  Maximum in RHS above is attained at a unique $(\lambda_1^*,\lambda_2^*)$ in $R_2$. For $x>m(\eta)$, or $x=m(\eta)$ and $\eta\notin\mathcal L$ any
  probability measure $\kappa^*\in\mathcal L$ achieving infimum in the primal problem $\mathcal O_1$, satisfies $m(\kappa^*)=x$,
  $\mathbb E_{\kappa^*}(f(|X|))=B$, and $\frac{d\kappa^*}{d\eta}(y)=\frac1{1-(y-x)\lambda_1^*-(B-f(|y|))\lambda_2^*}$, for $y\in\mathrm{Supp}(\eta)$.
  Furthermore, if $\int_{y\in\mathrm{Supp}(\eta)}d\kappa^*(y)<1$, then $\mathrm{Supp}(\kappa^*)\setminus\mathrm{Supp}(\eta)=\{y_0\}$, where
  $1-(y_0-x)\lambda_1^*-(B-f(|y_0|))\lambda_2^*=0$."
- **Theorem 11.** For $\kappa\in\mathcal L$ and $u\ge0$, $\mathbb P(\mathrm{KL}_{\inf}(\hat\kappa(n),m(\kappa))\ge u)\le(n+1)^2e^{\tilde B_1}e^{-nu}$, with a
  constant $\tilde B_1$ that depends on $\kappa$, $f$ and $B$ (fixed $n$).

## Techniques

- Lagrangian duality with two multipliers for $\mathrm{KL}_{\inf}$ on a moment class (App. C.3), and the form of the optimal law read off
  the dual function. [AJK21, Lemma 7] restates it for $f(y)=y^{1+\varepsilon}$.
- Concentration of $\mathrm{KL}_{\inf}$ by a union over a grid of the two dual variables (App. C.4).
- Lemma 1: the far tail is reweighted; no Dirac atom is added (App. A.2).

## Where Incognita uses it

- `papers/P005-bounded-kurtosis/paper.tex` (version 2, 2026-12-30): Theorem 12, in Related work, after `prop:dual`,
  `lem:weak` and `lem:finite`, and in the appendix "Sources of the techniques".
- `catalogue/attribution/P004.md` (Theorem 11) and `catalogue/attribution/P005.md` (Theorem 12, Lemma 1).
