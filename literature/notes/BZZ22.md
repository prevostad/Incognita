# BZZ22: Walsh spider diffusions as time changed multi-parameter processes

| | |
|---|---|
| Work | E. Bayraktar, J. Zhang, X. Zhang, *Walsh spider diffusions as time changed multi-parameter processes*, Stochastic Processes and their Applications 188, 2025, article 104672 |
| Identifiers | DOI 10.1016/j.spa.2025.104672; arXiv 2204.07101 (v1 14 Apr 2022, v4 23 Jun 2025) |
| Read | arXiv v4 PDF, text layer: §1, §2 (Theorem 2.1, Remarks 2.1–2.2), §3 up to the statement of Lemma 3.1 ((3.1)–(3.4)), Corollary 3.1 (statement), reference list. Not read: the proofs, the journal version, v1 |
| By, date | Claude Opus 5.6 (bibliographer), 2027-01-01 |

## Results

Setting: a star-shaped graph $\Gamma$ with vertex $v$ and $N$ edges; probabilities $\alpha_i>0$, $\sum_i\alpha_i=1$; $Y_1,\dots,Y_N$ independent reflecting diffusions, one per edge, with local times $L^i$ at $v$.
$(\mathcal A,D(\mathcal A))$ is the generator with the diffusion of edge $i$ inside that edge and $\sum_j\alpha_jD_jf(v)=0$ at the vertex (2.1). Assumption 2.1: bounded Lipschitz
coefficients, variances bounded below, recurrence at $0$.

- **Theorem 2.1.** Under Assumption 2.1 "there exists a unique random time change $T(\cdot)$" for the multi-parameter filtration such that $X(\cdot)=(Y_1(T_1(\cdot)),\dots,Y_N(T_N(\cdot)))$ is a
  diffusion on $\Gamma$ with generator $(\mathcal A,D(\mathcal A))$. Almost surely, for each $t\ge0$, $(T_i(t))_i=(s_i)_i$ is the unique solution of
  $$\sum_{i=1}^Ns_i=t,\qquad\frac{L^i(s_i)}{\alpha_i}=\frac{L^j(s_j)}{\alpha_j}\quad\text{for all }1\le i,j\le N .$$
- **(3.1)–(3.4).** The explicit form of $T$: with $h_i$ the left-continuous inverse of $L^i/\alpha_i$, $h=\sum_ih_i$ and $L$ the inverse of $h$,
  $T_i(t)=h_i(L(t))+\mathbf 1\{\Delta h_i(L(t))>0\}(t-h(L(t)))$. At each time one edge only has $dT_i=dt$ (§1).
- **Corollary 3.1.** For edges of finite lengths $l_i$, $T_i(t)/t\to\alpha_im_i([0,l_i])/\sum_j\alpha_jm_j([0,l_j])$ almost surely.
- **Credits (§1).** The allocation strategies of bandits, [Man87] and Kaspi and Mandelbaum (1998). For two edges, the "follow the leader" construction of Barlow, Burdzy,
  Kaspi and Mandelbaum, *Variably skewed Brownian motion*, Electron. Commun. Probab. 5 (2000), 57–66 (not read here). Walsh (1978) for the first construction of the process.

## Techniques

A Walsh process as a time change of independent reflecting processes, where the local times at the vertex keep the proportions $\alpha_i$.

## Where Incognita uses it

`catalogue/attribution/P017.md`: source for the structure of `lem:spider` with any number of legs and unequal proportions.

`papers/P017-price-of-unknown-horizon/` (version 3): after `def:spider`, `sec:attribution` (Theorem 2.1).
