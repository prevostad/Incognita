# Pol78: Optimality and almost optimality of mixture stopping rules

| | |
|---|---|
| Work | M. Pollak, *Optimality and Almost Optimality of Mixture Stopping Rules*, The Annals of Statistics 6(4), 910–916, 1978 |
| Identifiers | DOI 10.1214/aos/1176344264 |
| Read | Internet Archive copy (25 Nov 2023) of the Project Euclid PDF, page images: pp. 910–916 (whole) |
| By, date | Claude Opus 5.5 (owner's revision of P0XX), 2026-11-30 |

Lemma 3 and Theorem 1 are copied verbatim from the page images (pp. 912–913); the other items are summaries
with the source's formulas.

## Results

- **Setting (§1, p. 910), summary.** $J$ an open interval; under $P_\theta$ the $X_i$ are i.i.d. with density
  $h_\theta(x)=\exp\{\theta x-\psi(\theta)\}$ with respect to a $\sigma$-finite $\nu$; $S_n=\sum_{k=1}^nX_k$.
  (1) $f(x,t)=\int_J\exp\{(y-\theta_0)x-t[\psi(y)-\psi(\theta_0)]\}\,dF(y)$; (2) $T=\inf\{n\mid f(S_n,n)\ge\varepsilon\}$
  ($\varepsilon>1$), a *mixture stopping rule*; (3) $P_{\theta_0}(T<\infty)\le1/\varepsilon$ (Robbins, 1970); (4), from
  Pollak–Siegmund (1975), $E_\theta T=\frac1{2I(\theta)}[2\log\varepsilon+\log\log\varepsilon]+O(1)$ as
  $\varepsilon\to\infty$, where $I(\theta)=(\theta-\theta_0)\psi'(\theta)-(\psi(\theta)-\psi(\theta_0))$.
- **p. 911, summary.** Over all $\theta\ne\theta_0$ the supremum of $2I(\theta)E_\theta T$ is infinite (Theorem 1 of
  Farrell (1964) as $\theta\to\theta_0$), hence the restriction to a compact $[a,b]\subset J$ with $\theta_0\notin[a,b]$.
- **Lemma 1 (p. 911), Lemma 2 (p. 912), summary.** The Bayes problem with prior $\gamma F_0+(1-\gamma)G$, $F_0$
  concentrated at $0$ and $G$ on $[a,b]$: a Bayes procedure continues sampling whenever the posterior risk of
  stopping is at least $Mc$.
- **Lemma 3 (pp. 912–913), verbatim.** "Let $0<a_1<a<b<b_1<\infty$ and let $G$ be a probability on $[a_1,b_1]\subset J$
  with derivative $g(x)=dG(x)/dx$ which is positive and continuous on $[(a_1+a)/2,(b_1+b)/2]$. Let
  $T=\inf\{n\mid\int_{a_1}^{b_1}\exp\{yS_n-n\psi(y)\}\,dG(y)\ge\varepsilon\}$. Then for all $\theta\in[a,b]$
  (7) $E_\theta T=\frac1{2I(\theta)}[2\log\varepsilon+\log\log\varepsilon]+O_\theta(1)$
  where $\limsup_{\varepsilon\to\infty}\sup_{a\le\theta\le b}|O_\theta(1)|<\infty$."
- **Theorem 1 (p. 913), verbatim.** "Let $\theta_0<a<b<\infty$, $[a,b]\subset J$, $\theta_0\in J$.
  (8) $\inf_{\{T\mid P_{\theta_0}(T<\infty)\le1/\varepsilon\}}\sup_{a\le\theta\le b}2I(\theta)E_\theta T=2\log\varepsilon+\log\log\varepsilon+O(1)$
  where $\limsup_{\varepsilon\to\infty}|O(1)|<\infty$, and equality is attained by a mixture stopping rule."
- **Theorem 2 (p. 914), summary, not copied.** Mixture rules are $\delta$-Bayes, $\delta=O(1/\varepsilon)$, for the
  problem of Lemma 2.
- **Theorem 3 (p. 914), summary, not copied.** Exact optimality of a mixture rule for another criterion (expected
  number of times below the boundary).

## Techniques

The lower bound of Theorem 1 goes through the Bayes problem of Lemma 2 with the prior density proportional to
$I(y)$ on $[a,b]$, and an integrated lower bound over $d\theta$ (proof of Theorem 1, p. 913); Lemmas 1–2 follow
Lorden (1967); the upper bound is Lemma 3, whose proof uses Pollak and Siegmund (1975, Theorem 1) uniformly in
$\theta\in[a,b]$.

## Where Incognita uses it

`papers/P0XX-regret-beyond-log/`: the related work and the Appendix "Sources of the techniques" (Theorem 1, the
$\log B+\frac12\log\log B+O(1)$ of tests of power one; `lem:mixture` is a non-asymptotic, converse form of it, with
the sign reversed in the bandit).
