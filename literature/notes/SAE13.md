# SAE13: Lower bounds and selectivity of weak-consistent policies in stochastic multi-armed bandit problem

| | |
|---|---|
| Work | A. Salomon, J.-Y. Audibert, I. El Alaoui, *Lower Bounds and Selectivity of Weak-Consistent Policies in Stochastic Multi-Armed Bandit Problem*, Journal of Machine Learning Research 14 (2013) 187–207 (see `bibliography.json`; running head "Lower Bounds, Weak Consistency and Selectivity in Bandit Problems") |
| Identifiers | JMLR PDF https://jmlr.org/papers/volume14/salomon13a/salomon13a.pdf (header "Journal of Machine Learning Research 14 (2013) 187-207 Submitted 12/11; Revised 9/12; Published 1/13") |
| Read | JMLR PDF: page image of p. 195 (Lemma 3, Theorem 4 and the start of its proof); text layer of pp. 188–191 (§1.1 setting, (1), §1.2 opening, §1.4 on UCB($\rho$), §1.5 outline), pp. 194–197 (§2.2 with the definition of UCB($\rho$), the proof of Theorem 4, §3 opening, Definition 5, Theorem 6). Earlier readings: see `index.md`. Not read: §2.1 beyond Lemmas 1–2 headings, §4–§5, the proofs of §3 |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03 |

## Results

Setting (§1.1): $K\ge2$ arms with laws on $[0,1]$, environment $\theta=(\nu_1,\dots,\nu_K)$ in a known set $\Theta$; "Dirac/Bernoulli
property": $\Theta$ contains every environment whose laws are Dirac or Bernoulli; "product property": $\Theta=\Theta_1\times\dots\times\Theta_K$.
$\mathbb E_\theta R_n=\sum_k\Delta_k\mathbb E_\theta[T_k(n)]$ (1).

- **UCB($\rho$) (§2.2, p. 194).** The UCB policy with $f_k(t)=\rho\log(t)$, "that is, $B_{k,s,t}=\hat X_{k,s}+\sqrt{\frac{\rho\log t}s}$" (the variant of
  UCB1 of Audibert et al. 2009 with $2\log t$ replaced by $\rho\log t$, §1.4).
- **Lemma 3 (p. 195, page image), verbatim.** "Let $0\le b<a\le1$ and $n\ge1$. For $\theta=(\delta_a,\delta_b)$, the random variable $T_2(n)$ is
  uniformly upper bounded by $\frac\rho{\Delta^2}\log(n)+1$. Consequently, the expected regret of UCB($\rho$) is upper bounded by
  $\frac\rho\Delta\log(n)+1$."
- **Theorem 4 (p. 195, page image), verbatim.** "For any $\rho\in(0,\frac12]$, any $\theta\in\Theta$ and any $\beta\in(0,1)$, one has
  $$\mathbb E_\theta[R_n]\le\sum_{k:\Delta_k>0}\frac{4\rho\log n}{\Delta_k}+\Delta_k+2\Delta_k\Bigl(\frac{\log n}{\log(1/\beta)}+1\Bigr)\frac{n^{1-2\rho\beta}}{1-2\rho\beta}.$$
  Moreover, if $\Theta$ has the Dirac/Bernoulli property, then for any $\varepsilon>0$ there exists $\theta\in\Theta$ such that
  $\lim_{n\to+\infty}\frac{\mathbb E_\theta[R_n]}{n^{1-2\rho-\varepsilon}}=+\infty$." Proof of the second part (pp. 195–196): $\theta=(\mathrm{Ber}(\frac12),\delta_{\frac12-\Delta})$ with
  $2\rho(1+\sqrt\Delta)^2<2\rho+\varepsilon$, and the Berry–Esseen inequality for the probability that the empirical mean of arm 1
  stays low.
- **Definition 5 (§3, p. 197), verbatim.** "A policy is $\alpha$-consistent if $\forall a>\alpha,\ \forall\theta\in\Theta,\ \mathbb E_\theta[R_n]=o(n^a)$." Then: "For
  example, we showed in the previous section that, for any $\rho\in(0,\frac12]$, UCB($\rho$) is $(1-2\rho)$-consistent and not
  $\alpha$-consistent if $\alpha<1-2\rho$."
- **Theorem 6 (p. 197), text layer.** "Assume that $\Theta$ has the product property. Fix an $\alpha$-consistent policy and $\theta\in\Theta$.
  If $\Delta_k>0$ and if $0<D_k(\theta)<\infty$, then $\forall\varepsilon>0$, $\lim_{n\to+\infty}\mathbb P_\theta\bigl(T_k(n)\ge(1-\varepsilon)\frac{(1-\alpha)\log n}{D_k(\theta)}\bigr)=1$. Consequently
  $\liminf_{n\to+\infty}\frac{\mathbb E_\theta[T_k(n)]}{\log n}\ge\frac{1-\alpha}{D_k(\theta)}$", with $D_k(\theta)=\inf_{\tilde\nu_k\in\Theta_k:E[\tilde\nu_k]>\mu^*}\mathrm{KL}(\nu_k,\tilde\nu_k)$.

## Techniques

Upper bound of Theorem 4: the general bound of Lemma 2 for UCB policies with $f_k=\rho\log t$, summed against
$t^{-2\rho\beta}$; lower bound: a two-arm Bernoulli/Dirac environment in which the empirical mean of the optimal arm
stays low with probability about $n^{-2\rho(1+\sqrt\Delta)^2}$ (Berry–Esseen).

## Where Incognita uses it

`roadmaps/StochasticBandits/KNOWN.md`, K6 (checked 2026-12-03). The statements K6 gives agree with the source
(Definition 5, Theorem 6). K6 places the $(1-2\rho)$-consistency of UCB($\rho$) in "[SAE13, Section 4]", saying its proof is
to be checked and the definition of UCB($\rho$) was not read. In the source it is proved in §2.2, Theorem 4: (1−2ρ)-consistency
from the upper bound with $\beta\to1$, and no $\alpha<1-2\rho$ from its second part. The definition is
$B_{k,s,t}=\hat X_{k,s}+\sqrt{\rho\log t/s}$. §1.5 places "the problem of selectivity" in §4.

`papers/P004-imed-finite-variance/paper.tex` (version 2, 2026-12-28), `sec:counter` and `sec:attribution`: Theorem 4 (its lower
bound, with $\rho<1/2$), an index policy that loses consistency by a low start of the optimal arm. The proof (pp. 195–196) was read again
in the text layer by Claude Opus 5.6 (revise, P004): with $T_n=\lceil\rho\log n/\Delta\rceil$, if the mean of the first $T_n$ rewards of
arm 1 is below $\frac12-(1+1/\sqrt\Delta)\Delta$, arm 1 is pulled at most $T_n$ times up to $n$.

`catalogue/attribution/P016.md` (2026-12-27): Theorem 6 is a statement in probability of the lower bound without source data (P016 credits that form to LR85,
which was not read). P016 (version 1) does not cite SAE13.
