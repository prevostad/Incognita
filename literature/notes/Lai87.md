# Lai87: Adaptive treatment allocation and the multi-armed bandit problem

| | |
|---|---|
| Work | T. L. Lai, *Adaptive Treatment Allocation and the Multi-Armed Bandit Problem*, The Annals of Statistics 15(3), 1091–1114, 1987 (byline "Tze-Leung Lai") |
| Identifiers | DOI 10.1214/aos/1176350495 |
| Read | JSTOR scan saved by the owner (pp. 1091–1114, whole), key pages re-rendered at 220 dpi |
| By, date | Claude Opus 5.5 (owner's revision of P009), 2026-11-30; read in full earlier by the owner's agents (17/11/2026) |

(2.3)–(2.6), Theorem 1, the class $\mathscr C$ and Theorem 2 are copied verbatim from the page images
(pp. 1094–1095, 1097, 1099); the other items are summaries.

## Results

- **(2.3)–(2.6) (p. 1094), verbatim.** "Let $N>1$ and let $g$ be a nonnegative function on $(0,\infty)$ satisfying
  the following assumptions: (2.3) $\sup_{t\ge a}g(t)/t<\infty$, for all $a>0$, (2.4) $g(t)\sim\log t^{-1}$, as
  $t\to0$, (2.5) $g(t)\ge\log t^{-1}+\xi\log\log t^{-1}$, as $t\to0$, for some $\xi$. Based on the $n$ observations
  $Y_1,\dots,Y_n$, define the 'upper confidence bound' (2.6)
  $U_n(g,N)=\inf\{\theta\in A:\theta\ge\hat\theta_n\text{ and }I(\hat\theta_n,\theta)\ge n^{-1}g(n/N)\}$
  ($\inf\varnothing=\infty$), where $I(\theta,\lambda)$ is the Kullback–Leibler information number given by (1.5)."
  So the level at the count $n$ and the horizon $N$ is $g(n/N)\approx\log(N/n)+\xi\log\log(N/n)$.
- **Theorem 1 (pp. 1094–1095), verbatim.** "Define $\hat\theta_n$ by (2.2) and $U_n(g,N)$ by (2.6), where $g$ is a
  nonnegative function on $(0,\infty)$ satisfying (2.3)–(2.5). Let $\alpha_N<\beta_N$ be positive numbers such that as
  $N\to\infty$, (2.7) $\alpha_N\to0$ and $N^{1/2}\alpha_N\to\infty$, $\beta_N\to\infty$ and
  $\beta_N=o((\log N)^{1/2})$. For $d>0$ and $\theta\in\Theta$ define (2.8)
  $T(\theta,d)=\inf\{n:U_n(g,N)\le\theta+d\}$, $L(\theta,d)=\sup\{n:U_n(g,N)\ge\theta+d\}$,
  $\#(\theta,d)=\#\{n:U_n(g,N)\ge\theta+d\}$, where $\inf\varnothing=\infty$, $\sup\varnothing=0$ and the notation
  $\#S$ denotes the number of elements of a set $S$.
  (i) $T(\theta,d)-1\le\#(\theta,d)\le L(\theta,d)$ and as $N\to\infty$,
  (2.9) $P_\theta\{T(\theta,d)\le(1-\gamma)(\log Nd^2)/I(\theta,\theta+d)\}\to0$,
  (2.10) $P_\theta\{L(\theta,d)\ge(1+\gamma)(\log Nd^2)/I(\theta,\theta+d)\}\to0$,
  for every $0<\gamma<1$; moreover,
  (2.11) $E_\theta T(\theta,d)\sim E_\theta\#(\theta,d)\sim E_\theta L(\theta,d)\sim(\log Nd^2)/I(\theta,\theta+d)$,
  the convergence in (2.9), (2.10) and (2.11) being uniform in $\alpha_N\le d\le\beta_N$, $\theta\in A$ and
  $\theta+d<a_2+r$, where $r$ is given in (2.1).
  (ii) As $N\to\infty$,
  (2.12) $P_\theta\{U_n(g,N)\le\theta-d\text{ for some }n\}=O((Nd^2)^{-1}(\log Nd^2)^{-\xi-1/2})$,
  uniformly in $d\ge\alpha_N$ and $a_1<\theta-d<\theta<a_2$, where $\xi$ is given in (2.5)."
- **The class $\mathscr C$ (p. 1097), verbatim.** "Hence, Theorem 1 implies that $N$ times the boundary crossing
  probability (2.12) is of a smaller order of magnitude than $E_\theta T(\theta,d)$ [or
  $E_\theta\#(\theta,d)$, $E_\theta L(\theta,d)$ by (2.11)] if $\xi>-3/2$, but has a larger order of magnitude than
  $E_\theta T(\theta,d)$ if $\xi<-3/2$. […] Throughout the sequel we let $\mathscr C$ denote the class of all
  nonnegative functions $g$ on $(0,1]$ satisfying (2.26) and (2.4), (2.5) for some $\xi>-3/2$." Here (2.26) is
  "$g$ is bounded on $[a,1]$ for all $0<a<1$". Example 1 (p. 1097) gives (2.29)
  $g(t)=\log t^{-1}-\frac12\log\log t^{-1}-\frac12\log16\pi+o(1)$ as $t\to0$.
- **Theorem 2 (p. 1099), verbatim.** "Let $\alpha_N$, $\beta_N$ be positive numbers satisfying condition (2.7). Let
  $g\in\mathscr C$. For the allocation rule $\varphi_N(g)$, we have for every $j=1,\dots,k$,
  (3.2) $E_\theta T_N(j)\sim(\log[N(\theta^*-\theta_j)^2])/I(\theta_j,\theta^*)$,
  as $N\to\infty$, uniformly in $\theta\in A^k$ such that (3.3) $\beta_N\ge\theta^*-\theta_j\ge\alpha_N$."
  First order only.
- **Theorem 3** (Bayes risk of order $(\log N)^2$), **Lemma 3** (Lai–Robbins), **Theorem 4**, **§5** (simulations):
  summaries only, not used.

## Techniques

Part (ii) of Theorem 1 is proved from Theorem 1(iii) of Lai (1985, *Boundary crossing problems for sample means*)
and Lemma 1 (proof of Theorem 1, p. 1095).

## Where Incognita uses it

`papers/P009-regret-beyond-log/`: related work (levels $\log(N/n)+\xi\log\log(N/n)$ with $\xi>-3/2$, first-order
results uniform over a range of gaps), Table 2 (Theorem 2), the Appendix "Sources of the techniques" (Theorem 1(ii),
an upper bound of the order of the Mills factor; the levels that decrease with the count). Version 3 (2026-12-28): also p. 1097
and Example 1, (2.29), as the first source of the level $\log N-\frac32\log\log N$ at a count of order $\log N$.
