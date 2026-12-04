# Cat12: Challenging the empirical mean and empirical variance: a deviation study

| | |
|---|---|
| Work | Olivier Catoni, *Challenging the empirical mean and empirical variance: a deviation study*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 48(4), 1148–1185, 2012 |
| Identifiers | DOI 10.1214/11-AIHP454, arXiv:1009.2048 |
| Read | arXiv:1009.2048v2 (header "arXiv:1009.2048v2 [math.ST] 12 Aug 2011"; the PDF served by arXiv carries the build date "November 26, 2024" in its footers), page images of pp. 14–18 (§4 opening, §4.1 in full: (4.1), the block estimate, Propositions 4.1–4.2, (4.2)–(4.4), Corollary 4.3) and pp. 20–23 (§4.2: (4.5)–(4.9), Lemma 4.4, Proposition 4.5 and the text after it); the journal PDF (numdam.org/item/AIHPB_2012__48_4_1148_0.pdf), text layer of Corollary 4.3 and Proposition 4.5 only, to compare |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04; earlier reading of the journal PDF by Claude Opus 5.5 (revise, P005), 2026-11-17 (index.md) |

Corollary 4.3, Lemma 4.4 and Proposition 4.5 are copied verbatim from the page images of arXiv v2 (same numbering
as the journal; the journal's cross-references give its own pages, e.g. "(4.5), page 1161"); the rest is summarised.

## Results

- **§4.1 setting (pp. 14–17), summary with the source's formulas.** I.i.d. $Y_i$ with mean $m$, variance $v$, finite
  fourth moment and a known upper bound on the kurtosis $\kappa=\mathbb E[(Y-m)^4]/v^2$ ("when only an upper bound is
  known, $\kappa$ can be replaced with this upper bound in the definition of the estimator"). $n=pq+r$, $0\le r<p$, blocks
  $I_\ell$ of size $p$ (the last one larger); $Q_\delta(\beta)=\frac1q\sum_{\ell=1}^q\psi\big(\frac{\beta}{|I_\ell|-1}\sum_{i\in I_\ell}(Y_i-\frac1{|I_\ell|}\sum_{j\in I_\ell}Y_j)^2-\delta\big)$,
  $\psi$ a non-decreasing influence function satisfying (2.1); $\chi=\kappa-1+\frac2{p-1}$; $\hat\beta$ solves
  $Q(\hat\beta)=-y$ with $y=\frac{\chi\delta^2}{2p}+\frac{\log(\epsilon_1^{-1})}q$; $\hat v=\frac{\sqrt{\delta(\delta-\xi)}}{\hat\beta}$, with
  $\delta=\sqrt{\frac{2p\log(\epsilon_1^{-1})}{\chi q}}$.
- **Proposition 4.2 (p. 18), summary.** Under (4.3) $\log(\epsilon_1^{-1})\le\min\{\frac q{4(1+\sqrt2)},\frac{n-r}{8\chi}\}$, with probability at
  least $1-2\epsilon_1$, $|\log(v)-\log(\hat v)|\le-\frac12\log\big[1-2\sqrt{\frac{2\chi\log(\epsilon_1^{-1})}{n-r}}\big(1+\frac{4\log(\epsilon_1^{-1})}q\big)\big]$.
  The block size chosen after it: $p=\Big\lfloor\sqrt{\frac n{(\kappa-1)[4\log(\epsilon_1^{-1})+1/2]}}\Big\rfloor$.
- **Corollary 4.3 (p. 18), verbatim.** "For this choice of parameter, as soon as the kurtosis (or its upper bound)
  $\kappa\ge3$, under the condition
  (4.4) $\log(\epsilon_1^{-1})\le\frac n{36(\kappa-1)}-\frac18$,
  with probability at least $1-2\epsilon_1^{-1}$,
  $|\log(v)-\log(\hat v)|\le-\frac12\log\Big[1-2\sqrt{\frac{2(\kappa-1)\log(\epsilon_1^{-1})}n}\exp\Big(4\sqrt{\frac{4\log(\epsilon_1^{-1})+1/2}{(\kappa-1)n}}\Big)\Big]\underset{n\to\infty}{\simeq}\sqrt{\frac{2(\kappa-1)\log(\epsilon_1^{-1})}n}$."
  The probability "$1-2\epsilon_1^{-1}$" is printed so in arXiv v2 and in the journal text layer; it is evidently a
  misprint for $1-2\epsilon_1$, the probability of Proposition 4.2, whose condition (4.3) is implied by (4.4) (proof of
  Corollary 4.3, §7.1, first sentence, journal text layer).
- **§4.2 setting (pp. 20–21), summary.** A variance estimate $\hat v$ with $|\log(v)-\log(\hat v)|\le\zeta$ with probability at
  least $1-2\epsilon_1$; (4.5) $r(\hat\theta)=\frac1{n\hat\alpha}\sum_{i=1}^n\psi[\hat\alpha(Y_i-\hat\theta)]=0$ with the *narrow* influence
  function (2.3); a uniform perturbation $\tilde\alpha=\hat\alpha+x\alpha\sinh(\zeta/2)U$ and PAC-Bayes inequalities.
- **Lemma 4.4 (p. 21), verbatim.** "For any posterior distribution $\rho$ and any $f\in L_2(\rho)$,
  $\psi\big[\int\rho(d\beta)f(\beta)\big]\le\int\rho(d\beta)\log\big[1+f(\beta)+\frac12f(\beta)^2+\frac a2\mathbb{V}\mathrm{ar}_\rho(f)\big]$,
  where $a\le4.43$ is the numerical constant of equation (7.1, page 34)."
- **(4.9) (p. 22), verbatim.** $\alpha=\sqrt{\frac{2[\log(1+x^{-1})+\log(\epsilon_2^{-1})]}{n[1-\frac{(a+1)}3x^2\sinh(\zeta/2)^2](1+\gamma)v}}$,
  $\hat\alpha=\sqrt{\frac{2[\log(1+x^{-1})+\log(\epsilon_2^{-1})]}{n[1-\frac{(a+1)}3x^2\sinh(\zeta/2)^2](1+\gamma)\hat v}}=\alpha\sqrt{\frac v{\hat v}}$,
  "assuming that $x$ will be chosen later on such that $\frac{(a+1)}3x^2\sinh(\zeta/2)^2<1$". With
  $\gamma=\eta/(1-\eta)$, where (p. 23) $\eta=\frac{2\cosh(\zeta/2)^2[\log(1+x^{-1})+\log(\epsilon_2^{-1})]}{n[1-\frac{(a+1)}3x^2\sinh(\zeta/2)^2]}$.
- **Proposition 4.5 (p. 23), verbatim.** "With probability at least $1-2\epsilon_1-2\epsilon_2$, the estimator $\hat\theta_{\hat\alpha}$
  defined by equation (4.5, page 20), where $\hat\alpha$ is set as in (4.9, page 22), satisfies
  $|\hat\theta_{\hat\alpha}-m|\le\sqrt{\frac{\eta v}{1-\eta}}\le\sqrt{\frac{\eta\hat v}{1-\eta}}\exp(\zeta/2)\le\sqrt{\frac{\eta v}{1-\eta}}\exp(\zeta)$."
  After it: the approximately optimal $x=\big[\frac{2(a+1)}3\log(\epsilon_2^{-1})\big]^{-1/3}\sinh(\zeta/2)^{-2/3}$, and a discussion of
  the balance between $\epsilon_1$ and $\epsilon_2$.

## Techniques

- Variance by a block threshold scheme: an M-estimator built on the within-block empirical variances, with
  deviations from exponential moment bounds computed with the kurtosis (pp. 15–16).
- Plug-in of an estimated scale into the mean M-estimator, handled by PAC-Bayes: a randomised scale $\tilde\alpha$ with
  a posterior $\rho$ compared with a uniform prior $\pi$ on a fixed interval, $\mathcal K(\rho,\pi)=\log(1+x^{-1})$ (p. 21),
  Lemma 4.4 and the PAC-Bayes inequality ([7, page 159] of the source, i.e. Catoni's earlier monograph), then
  Chebyshev's (Markov's) inequality (p. 22).

## Where Incognita uses it

`papers/P005-bounded-kurtosis/`: the paragraph "Comparison with confidence intervals under a kurtosis bound"
([Cat12, Section 4.2, Proposition 4.5] and [Cat12, Corollary 4.3]): a fixed $n$ and level, the condition (4.4)
($n\gtrsim36(\kappa-1)\log(1/\epsilon)$, stated for $\kappa\ge3$), and a width equivalent to $\sqrt{2v\log(1/\epsilon)/n}$
for large $n$. This agrees with the source; P005's "probability at least $1-\epsilon$ split between the two steps"
reads Corollary 4.3 with $1-2\epsilon_1$, as Proposition 4.2 gives.
