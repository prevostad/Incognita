# She11: On the absolute constants in the Berry–Esseen type inequalities for identically distributed summands

| | |
|---|---|
| Work | I. Shevtsova, *On the absolute constants in the Berry–Esseen type inequalities for identically distributed summands*, arXiv preprint, 2011 |
| Identifiers | arXiv 1111.6554 (v1, 28 Nov 2011, the only version; 7 pages; math.PR, MSC 60F05; no journal-ref) |
| Read | arXiv v1 PDF: pp. 1–3 as page images (abstract, setting, (1), Theorems 1–2, Remarks 1–3, Corollary 1); the proofs through the text layer only |
| By, date | Claude Opus 5.5 (owner's revision of P009), 2026-11-30; second reading by Claude Opus 5.5 (bibliographer), 2026-12-07: arXiv v1 PDF, page images of pp. 1–3 (abstract, §1 with (1)–(2), Theorems 1–2, Remarks 1–3, Corollary 1): the quotations below agree word for word |

The setting, (1), Theorems 1–2 and Corollary 1 are copied verbatim from the page images of pp. 1 and 3.

## Results

- **Setting (§1, p. 1), verbatim.** "By $\mathcal F_3$ we will denote the set of distribution functions with zero
  mean, unit variance and finite third absolute moment $\beta_3$. Let $X_1,X_2,\dots$ be independent random
  variables with common distribution function $F\in\mathcal F_3$ defined on a probability space
  $(\Omega,\mathcal A,\mathsf P)$. Throughout the paper by a distribution function we will mean its left-continuous
  version. Denote $F_n(x)=F^{*n}(x\sqrt n)=\mathsf P\big(X_1+\ldots+X_n<x\sqrt n\big)$,
  $\Phi(x)=\frac1{\sqrt{2\pi}}\int_{-\infty}^xe^{-t^2/2}\,dt$, $x\in\mathbb R$."
- **(1) (pp. 1–2), verbatim.** "The classical Berry–Esseen theorem states that there exists a finite positive
  absolute constant $C_0$ which guarantees the validity of the inequality
  $\Delta_n\equiv\sup_x|F_n(x)-\Phi(x)|\leqslant C_0\beta_3/\sqrt n$ (1) for all $n\geqslant1$ and any
  $F\in\mathcal F_3$ (Berry, 1941), (Esseen, 1942)."
- **Theorem 1 (p. 3), verbatim.** "For all $n\geqslant1$ and all $F\in\mathcal F_3$ we have
  $\Delta_n\leqslant0.3328\cdot\frac{\beta_3+0.429}{\sqrt n}$. (3)"
- **Theorem 2 (p. 3), verbatim.** "For all $n\geqslant1$ and all $F\in\mathcal F_3$ we have
  $\Delta_n\leqslant0.33554\cdot\frac{\beta_3+0.415}{\sqrt n}$. (4)"
- **Corollary 1 (p. 3), verbatim, with the sentence before it.** "Since
  $0.33554(\beta_3+0.415)\leqslant0.33554\cdot1.415\beta_3<0.4748\beta_3$, we obtain COROLLARY 1. The classical
  Berry–Esseen inequality (1) holds with $C_0=0.4748$."

A later bound $0.4690$ (Shevtsova, Inform. Primen. 7 (2013)) is reported by secondary sources; not read, not used.

## Techniques

Not studied (only the statements are used). The proofs follow Zolotarev's approach as modified by Korolev and
Shevtsova (2010) (§2, p. 3).

## Where Incognita uses it

`papers/P009-regret-beyond-log/`: the cited node `cite:She11-be`, which states Corollary 1 for i.i.d. variables of
mean $m$, variance $\sigma^2>0$ and third absolute central moment $\rho$, by applying it to $(Y_i-m)/\sigma$
($\beta_3=\rho/\sigma^3$); the left- and right-continuous versions have the same supremum since $\Phi$ is continuous.
Used in `lem:mills` (failure probabilities of the restricted KL index).
Checked 2026-12-07 (bibliographer): the node is equivalent to Corollary 1 (with $\le$ in place of the source's
strict $<$, the supremum is unchanged because $\Phi$ is continuous); its use in the proof of `lem:mills`, the
probability of an interval of length $1/\gamma$ bounded by the normal probability plus twice the error term,
follows from it.
