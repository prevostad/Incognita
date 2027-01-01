# Vil39: mixture martingales for coin tossing

| | |
|---|---|
| Work | J. Ville, *Étude critique de la notion de collectif*, thesis, 1939 (Numdam, Thèses de l'entre-deux-guerres, no. 218, 124 p.) |
| Identifiers | https://www.numdam.org/item/THESE_1939__218__1_0/ (no DOI) |
| Read | Numdam PDF: page images of pp. 83–87 and 89–94 (Chapter V, first section: Definition 1, §2 with Theorem 1, §3 with (18)–(35)); text layer of p. 88. Not read: the other chapters, the second section of Chapter V. The book version (Gauthier-Villars, 1939) was not seen and may have other page numbers |
| By, date | Claude Opus 5.6 (bibliographer), 2027-01-01 |

## Results

- **Definition 1 (p. 83), summary.** A sequence of nonnegative functions $s_n(x_1,\dots,x_n)$ with $s_0=1$ and conditional mean
  $s_{n-1}(x_1,\dots,x_{n-1})$ given the first $n-1$ values (14) "définit une martingale ou un jeu équitable".
- **Theorem 1 (p. 84), verbatim.** "Soit $\{s_n\}$ une suite définissant une martingale et $\lambda$ un nombre $>1$. Nous avons l'inégalité
  (15) $\Pr.\{\mathrm{B.\,sup.}_{(n)}\,s_n(X_1,X_2,\dots,X_n)\ge\lambda\}\le\frac1\lambda$."
- **(21)–(23) (pp. 86–87), for independent $X_i$ with $\Pr\{X_i=1\}=p$ and $q=1-p$.** The martingales that depend only on the numbers $x$ of ones and $y$
  of zeros are, for a nondecreasing $F$ with $F(0)=0$ and $F(1)=1$,
  $$(22)\quad s(x,y)=p^{-x}q^{-y}\int_0^1t^x(1-t)^y\,dF(t),$$
  and (15) gives
  $$(23)\quad\Pr.\Big\{\mathrm{B.\,sup.}_{x+y=1,2,\dots,n,\dots}\ p^{-x}q^{-y}\int_0^1t^x(1-t)^y\,dF(t)\ge\lambda\Big\}\le\frac1\lambda.$$
  The general form (21) of the solution is credited to de Finetti.

## Techniques

- *Mixture of likelihood ratios as a martingale, with a bound uniform in $n$*: (22)–(23). The thesis uses it with a density $f(t)$ concentrated near
  $p$, (33), to prove the convergence half of a theorem of Kolmogorov on the law of the iterated logarithm (pp. 87–94).

Our remark, not in the source: $F(t)=t$ gives the uniform mixture, whose predictive probabilities are Laplace's rule of succession for two
symbols. In the pages read, Ville states the formula for a general $F$ and does not single out this case. `HRMS21` says that the Beta mixture for Bernoulli observations
"originated with Ville (1939)".

## Where Incognita uses it

- `catalogue/attribution/P018.md`: earliest source read for the mixture likelihood ratio of `def:laplace` and `lem:laplace`(b) in
  `papers/P018-structured-prior-data/`, for two cells.
- `papers/P018-structured-prior-data/` (version 2, 2027-01-01): table of sources, row on the mixture likelihood ratio ((22)-(23)).
