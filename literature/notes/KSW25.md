# KSW25: distributionally robust optimization (survey)

| | |
|---|---|
| Work | D. Kuhn, S. Shafiee, W. Wiesemann, *Distributionally robust optimization*, Acta Numerica 34, 579–804, 2025 |
| Identifiers | DOI 10.1017/S0962492924000084, arXiv 2411.02549 |
| Read | arXiv PDF, text layer (222 pages; page numbers below are those of this PDF): Definition 2.10, Proposition 2.11, §2.2.3 (total variation ambiguity sets), Proposition 6.13 with its proof and the paragraphs around it (pp. 105–106); then page images of p. 25 (Proposition 2.11, the total variation ambiguity set) and pp. 105–107 of v3 (Proposition 6.13, its proof, the restricted ball). The Acta Numerica version not compared. Everything else not read |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-25; Claude Opus 5.6 (fix-pr), 2026-12-25 (page images) |

The words are the source's; Proposition 6.13 and its proof were compared with the page images.

## Results

- **Definition 2.10.** The total variation distance, with the normalisation of Incognita (values in $[0,1]$).
- **Proposition 6.13 (Worst-Case Expectations over Total Variation Balls).** "Suppose that $\mathcal Z\subseteq\mathbb R^d$ is compact,
  $\hat{\mathbb P}\in\mathcal P(\mathcal Z)$ and $r\in(0,1)$, and define $\beta_r=1-r$. In addition, assume that
  $\mathbb E_{\hat{\mathbb P}}[\ell(Z)]>-\infty$ and $\ell$ is upper semicontinuous. Then, the optimal values of (6.12a) and (6.12b) are both
  equal to
  $$(1-\beta_r)\cdot\sup_{z\in\mathcal Z}\ell(z)+\beta_r\cdot\beta_r\text{-CVaR}_{\hat{\mathbb P}}[\ell(Z)].\qquad(6.13)"$$
  Here (6.12a) is the supremum of $\mathbb E_{\mathbb P}[\ell(Z)]$ over the laws $\mathbb P$ on $\mathcal Z$ with
  $\mathrm{TV}(\mathbb P,\hat{\mathbb P})\le r$, and (6.12b) its dual.
- **Proof.** With $\bar\ell=\sup\ell$, the dual value is
  $r\bar\ell+(1-r)\inf_{\tau\le\bar\ell}\{\tau+(1-r)^{-1}\mathbb E_{\hat{\mathbb P}}[\max\{\ell(Z)-\tau,0\}]\}$; a maximiser of the primal problem is
  constructed: the mass $r$ of the lowest losses is moved to the points of highest loss.

*Reader's remark (not in the source).* For $\mathcal Z=[0,1]$, $\ell(z)=z$ and $r=L$, the braces are
$L+(1-L)\tau+\mathbb E[\max(Z-\tau,0)]=(1-\tau)L+\mathbb E[\max(Z,\tau)]$, which is the formula of lem:tv-max-mean of P013. The infimum over
$\tau\le1$ is an infimum over $[0,1]$, since the function is nonincreasing on $\tau\le0$. The cases $L\in\{0,1\}$ are immediate.

## Techniques

The worst case over a total variation ball as a mixture of the supremum of the loss over $\mathcal Z$ and the conditional value at
risk, (6.13). For the ball restricted to laws absolutely continuous with respect to $\hat{\mathbb P}$, the essential supremum of the
loss under $\hat{\mathbb P}$ replaces the supremum over $\mathcal Z$, and the value "may be strictly smaller than (6.13)" (p. 107). The
survey credits Jiang and Guan (2018, Theorem 1) and Shapiro (2017, Example 3.7) for the restricted ball, and Rahimian et al.
(2019) for the unrestricted ball with a finite $\mathcal Z$ (p. 25); none of the three was read.

## Where Incognita uses it

`catalogue/attribution/P013.md`: lem:tv-max-mean.
`catalogue/attribution/P016.md`: lem:ceiling, total variation case ($1-\int_0^1(F-L)_+$ is another form of the same value).
