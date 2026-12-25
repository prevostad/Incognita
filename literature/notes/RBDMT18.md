# RBDMT18: categorical distributional reinforcement learning

| | |
|---|---|
| Work | M. Rowland, M. G. Bellemare, W. Dabney, R. Munos, Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the Twenty-First International Conference on Artificial Intelligence and Statistics (AISTATS), PMLR 84:29–37, 2018 |
| Identifiers | arXiv 1802.08163, proceedings.mlr.press/v84/rowland18a.html |
| Read | arXiv v1 PDF (22 Feb 2018), text layer: §3.3–§3.4 ((7), (8), Lemma 2 and the paragraph after it), §4.1 (Definition 3, Proposition 1, Lemma 3), Proposition 3, Appendix §7 (Proposition 6 and its proof), Appendix §9 (proofs of Lemma 2, Proposition 1, Lemma 3, Proposition 5). Then page images of pp. 3–7 and 10–12 (Definition 2, (7), Lemmas 2–3, Propositions 1, 5 and 6, proofs of Lemmas 2–3 and Propositions 1 and 6). Not read: the proofs of the convergence analysis of §4.3. The PMLR PDF not compared |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-25; Claude Opus 5.6 (fix-pr), 2026-12-25 (page images) |

The words are the source's; the displays and Lemma 2 were compared with the page images.

## Results

$\Pi_{\mathcal C}$ is the projection of a law on $\mathbb R$ onto the laws carried by $z_1<\dots<z_K$: a Dirac mass between two
neighbouring points is split between them in proportion to its distance to the other one, (7); the paper takes it from
Bellemare, Dabney and Munos (2017, the C51 algorithm; not read).

- **Proposition 1.** "The Cramér metric $\ell_2$ endows a particular subset of $\mathcal P(\mathbb R)$ with a notion of orthogonal
  projection, and the orthogonal projection onto the subset $\mathcal P$ is exactly the heuristic projection $\Pi_{\mathcal C}$.
  Consequently, $\Pi_{\mathcal C}$ is a non-expansion with respect to $\ell_2$."
- **Definition 2** (in part). $d_p$ is the $p$-Wasserstein distance between two laws, and $\overline d_p$ the supremum metric between two
  families of laws indexed by the state-action pairs: $\overline d_p(\eta,\mu)=\sup_{(x,a)}d_p(\eta^{(x,a)},\mu^{(x,a)})$.
- **Lemma 2.** "The operator $\Pi_{\mathcal C}\mathcal T^\pi$ is in general not a contraction in $\overline d_p$, for $p>1$." Here
  $\mathcal T^\pi$ is the distributional Bellman operator, (3). The proof shows that $\Pi_{\mathcal C}$ alone can expand $d_p$ for $p>1$:
  $z_1=0$, $z_2=1$, $\nu_1=\delta_{1/4}$, $\nu_2=\delta_{3/4}$. The next sentence says that contractivity with respect to $\overline d_1$
  "is in fact maintained": it concerns the composed operator $\Pi_{\mathcal C}\mathcal T^\pi$, not $\Pi_{\mathcal C}$ alone, and no proof
  was found in the parts read.
- **Proposition 5** (second claim). The projection $\Pi_{\mathcal C}$ is monotone for stochastic dominance.
- **Proposition 6** (Appendix §7). "For each $i=1,\dots,K$, define $h_{z_i}:\mathbb R\to[0,1]$ to be the (possibly asymmetric) hat function
  centered in $z_i$ defined by" $h_{z_i}(x)=\frac{z_{i+1}-x}{z_{i+1}-z_i}$ for $x\in[z_i,z_{i+1}]$ and $1\le i<K$;
  $\frac{x-z_{i-1}}{z_i-z_{i-1}}$ for $x\in[z_{i-1},z_i]$ and $1<i\le K$; $1$ for $x\le z_1$ and $i=1$; $1$ for $x\ge z_K$ and $i=K$; $0$ otherwise.
  "Then defining $\Pi_{\mathcal C}\nu=\sum_{i=1}^K\mathbb E_{w\sim\nu}[h_{z_i}(w)]\delta_{z_i}$ for all probability distributions
  $\nu\in\mathcal P(\mathbb R)$, is consistent with the earlier definition in (7) for mixtures of Diracs. Further,
  $F_{\Pi_{\mathcal C}\nu}(z_i)$ is equal to the average value of $F_\nu$ in the interval $[z_i,z_{i+1}]$, for $i=1,\dots,K-1$, and
  $F_{\Pi_{\mathcal C}\nu}(z_K)=1$."

## Techniques

- Linear splitting between neighbouring grid points written with hat functions, and the CDF of the projected law as a cell
  average (Proposition 6).
- *Reader's remark (not in the source).* With $z_i=i/M$ and laws on $[0,1]$, $\Pi_{\mathcal C}P$ is the law of the randomised rounding of
  P013. Since the CDF after projection is a cell average of the CDF before, the projection contracts every $L^p$ norm of the
  difference of two CDFs: the Kolmogorov distance ($p=\infty$) and the Wasserstein distance $W_1$ ($p=1$) in particular.

## Where Incognita uses it

`catalogue/attribution/P013.md`: lem:hat (Proposition 6) and lem:rounding (b), for the Kolmogorov and Wasserstein distances.
