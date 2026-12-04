# KKM13: Thompson sampling for 1-dimensional exponential family bandits

| | |
|---|---|
| Work | N. Korda, E. Kaufmann, R. Munos, *Thompson Sampling for 1-Dimensional Exponential Family Bandits*, Advances in Neural Information Processing Systems 26 (NIPS 2013) |
| Identifiers | arXiv:1307.3400 (v1, 12 Jul 2013, the only version) |
| Read | arXiv:1307.3400v1 PDF (dated July 15, 2013 on its title page), page images of pp. 1–5: abstract, §1 (Theorem 1), §2 ((2)–(4), the Jeffreys prior, Figure 1, Algorithm 1), §3 opening (Theorem 2, Step 0 with (5), Step 1: Lemma 3, (6)–(7), Theorem 4). The rest of the proof (pp. 6 onwards) and the appendix not read; the NIPS proceedings text not read |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04 |

Theorems 1 and 2 are copied verbatim from the page images; the rest is summarised.

## Definitions

- **Canonical exponential family (§2, (2), p. 3), summary.** Densities $p(x\mid\theta)=A(x)\exp(T(x)\theta-F(\theta))$
  with respect to a reference measure, $\theta\in\Theta\subset\mathbb R$, $F$ twice differentiable with a
  continuous second derivative; mean function $\mu(\theta)$; $\mathrm K(\theta,\theta')=F(\theta')-[F(\theta)+F'(\theta)(\theta'-\theta)]$ (3).
- **Jeffreys prior (p. 3).** "$\pi_J(\theta)\propto\sqrt{|F''(\theta)|}$", possibly improper; posterior (4).
  Being invariant under reparametrisation, it may be used on another parameter $\lambda$ as
  $\propto\sqrt{I(\lambda)}$.
- **Figure 1 (p. 4), the Gaussian row, verbatim.** Name "$\mathcal N(\lambda,\sigma^2)$", distribution
  "$\frac1{\sqrt{2\pi\sigma^2}}e^{-\frac{(x-\lambda)^2}{2\sigma^2}}$", $\theta=$ "$\frac\lambda{\sigma^2}$", prior on
  $\lambda$ "$\propto1$", posterior on $\lambda$ "$\mathcal N\left(\frac sn,\frac{\sigma^2}n\right)$", where
  "The posterior distribution after observations $y_1,\ldots,y_n$ depends on $n$ and $s=\sum_{i=1}^nT(y_i)$".
  (Other rows: Bernoulli with prior Beta$(\frac12,\frac12)$, Gamma, Poisson, Pareto, Weibull.)
- **Algorithm 1 (p. 4), summary.** Pull each arm once; then at each round draw $\theta_{a,t}$ from the
  posterior $\propto\sqrt{F''(\theta)}\exp(\theta S_a-N_aF(\theta))$ of each arm and pull
  $\arg\max_a\mu(\theta_{a,t})$.

## Results

- **Theorem 1 (§1, p. 2), verbatim.** "Suppose that the rewards distributions belong to a 1-dimensional
  canonical exponential family and that $\pi_J$ is the Jeffrey's prior. Then,
  $$\lim_{T\to\infty}\frac{\mathcal R(\phi^{TS,\pi_J},T)}{\ln T}=\sum_{a=1}^K\frac{\mu(\theta_{a^*})-\mu(\theta_a)}{\mathrm K(\theta_a,\theta_{a^*})},\qquad(1)$$
  where $\mathrm K(\theta,\theta'):=\mathrm{KL}(p_\theta,p'_\theta)$ is the Kullback-Leibler divergence between
  $p_\theta$ and $p'_\theta$." (As printed; the sum is over the suboptimal arms, see Theorem 2. The source: "This
  theorem follows directly from Theorem 2"; the matching lower bound is the one "provided by Lai and Robbins
  in [11]" that the paragraph before Theorem 1 refers to.)
- **Theorem 2 (Regret Bound, §3, p. 4), verbatim.** "Assume that $\mu_1>\mu_a$ for all $a\ne1$, and that
  $\pi_{a,0}$ is taken to be the Jeffrey's prior over $\Theta$. Then for every $\epsilon>0$ there exists a
  constant $C(\epsilon,\mathcal P)$ depending on $\epsilon$ and on the problem $\mathcal P$ such that the regret
  of Thompson Sampling using the Jeffrey's prior satisfies
  $$\mathcal R(\phi^{TS,\pi_J},T)\le\frac{1+\epsilon}{1-\epsilon}\left(\sum_{a=2}^K\frac{(\mu_1-\mu_a)}{\mathrm K(\theta_a,\theta_1)}\right)\ln(T)+C(\epsilon,\mathcal P).$$"
- **Lemma 3 and Theorem 4 (p. 5), summary.** A Chernoff bound for the empirical sufficient statistic with
  the rate $\tilde K(\theta,\delta)$, and a finite-time concentration bound for the posterior under the Jeffreys
  prior (Theorem 4), "new to the literature" according to the authors (p. 2).

## Techniques

- Posterior concentration in exponential families from closed forms of $\mathrm K$ (a Bregman divergence of
  $F$) and of the Fisher information $F''$; the Jeffreys prior gives prior mass $\Omega(\sqrt\epsilon)$ to
  $\epsilon$-balls in $\mathrm K$ (p. 3), which drives Theorem 4.
- Regret decomposition following the Bernoulli analyses of Thompson sampling credited to [1, 2, 10, 12]
  (p. 2) (the reference list was not read).

## Where Incognita uses it

`papers/P009-regret-beyond-log/`, numerical experiments (list of algorithms and Table `tab:algos`):
"Thompson sampling uses the Jeffreys prior, which is flat here [KKM13]", with the sampling rule
$\tilde\mu_k\sim\mathcal N(\hat\mu_k,1/N_k)$, guarantee [KKM13]. For Gaussian arms of variance $\sigma^2=1$, Figure 1
gives the prior $\propto1$ on the mean and the posterior $\mathcal N(s/n,\sigma^2/n)$, which is the rule of the
table, and Theorems 1–2 apply (the Gaussian family with known variance is a 1-dimensional canonical
exponential family, Figure 1).

Not cited by `papers/P001-minimax-constant/`, whose experiments use the same flat-prior Gaussian sampler
$\mathcal N(\hat\mu_k,1/N_k)$ as an asymptotically optimal policy but cite AG13 for it (see the note AG13).
