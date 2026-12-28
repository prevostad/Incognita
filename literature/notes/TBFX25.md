# TBFX25: Change, dependence, and discovery: celebrating the work of T. L. Lai

| | |
|---|---|
| Work | A. G. Tartakovsky, J. Bartroff, C.-D. Fuh, H. Xing, *Change, dependence, and discovery: Celebrating the work of T.L. Lai*, arXiv preprint, 2025 |
| Identifiers | arXiv:2510.20023 (v1 22 Oct 2025, v2 26 Oct 2025) |
| Read | arXiv v2 PDF, text layer: abstract, §6.1 (Theorems 17–18, (94)–(96)), §6.2 in part. The rest not read |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-27 (attribution audit of P015) |

A survey. It is used here for what it reports of T. L. Lai and M.-C. Shih, *Power, sample size and adaptation considerations in the design of group
sequential clinical trials*, Biometrika 91(3), 507–528, 2004 (title and pages from search results, original not read).

## Results

Setting (§6.1, summary): tests of $\theta_0$ against $\theta_1$ in a one-parameter exponential family, with error probabilities $\alpha$, $\beta$;
$I(\theta,\lambda)$ is the Kullback–Leibler information. $T$ is the sample size of a group sequential test, whose possible values are fixed.

- **Theorem 17 (p. 36), verbatim, first claim.** "Suppose the possible values of $T$ are $n_1<\cdots<n_k$, such that
  $\liminf(n_i-n_{i-1})/|\log(\alpha+\beta)|>0$ (95) as $\alpha+\beta\to0$, where $\alpha$ and $\beta$ are the type I and type II error
  probabilities of the test at $\theta_0$ and $\theta_1$, respectively. Let
  $m_{\alpha,\beta}(\theta)=\min\{|\log\alpha|/I(\theta,\theta_0),|\log\beta|/I(\theta,\theta_1)\}$. Let $\epsilon_{\alpha,\beta}$ be positive
  numbers such that $\epsilon_{\alpha,\beta}\to0$ as $\alpha+\beta\to0$, and let $\nu$ be the smallest $j(\le k)$ such that
  $n_j\ge(1-\epsilon_{\alpha,\beta})m_{\alpha,\beta}(\theta)$, defining $\nu$ to be $k$ if no such $j$ exists. Then for fixed $\theta$, $\theta_0$ and
  $\theta_1>\theta_0$, as $\alpha+\beta\to0$, $P_\theta(T\ge n_\nu)\to1$." A second claim, on $P_\theta(T\ge n_{\nu+1})$, is not copied.
- **Theorem 18, summary.** With prespecified group sizes as in (95), $\log\alpha\sim\log\beta$ and the largest size equal to that of the
  Neyman–Pearson test at $\theta^*$ plus a constant, the smallest expected size at $\theta$ is asymptotically
  $n_\nu+\rho(\theta)(n_{\nu+1}-n_\nu)$, $0\le\rho(\theta)\le1$ (96), and an explicit test attains it.

So imposed analysis times have a first-order cost, a rounding to the next analysis time. The errors are fixed
beforehand; there is no regret and no uniformity in a vanishing separation.

## Where Incognita uses it

`catalogue/attribution/P015.md`: a precursor of a first-order cost of imposed ends, in testing.

`papers/P015-optimality-vs-gap-uniformity/paper.tex` (version 3, 2026-12-28): `sec:related` and `sec:attribution`, Theorems 17–18.
