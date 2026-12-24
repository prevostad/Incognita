# Kat25: Minimax and Bayes Optimal Best-Arm Identification

| | |
|---|---|
| Work | M. Kato, *Minimax and Bayes Optimal Best-Arm Identification*, arXiv preprint (econ.EM), 2025 |
| Identifiers | arXiv 2506.24007 (v1 30 Jun 2025, v6 25 Jul 2026); DOI 10.48550/arXiv.2506.24007 |
| Read | arXiv v6 PDF, text layer (pp. 10–11, 32–38 and 40 also as images): abstract, §1.1 (Definition 1.1), §2 (part, with Table 1), §3 (Definition 3.1, Assumption 3.1), §4, opening of §5 with Definition 5.1 and Algorithm 1, §6 (Theorems 6.1–6.2, Corollary 6.3), App. C (Theorem C.1, Definition C.1, Lemmas C.2–C.3), App. D (whole, with the proofs), App. M.1 and M.3 (Lemma M.2 and its proof); abstracts of v4 and v5. The proofs were read for the techniques they use, not checked. Not read: the proofs of Theorems 6.1–6.2 (App. E–G), the rest |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24 |

## Results

Fixed budget $T$, $K$ arms, **simple** regret of the recommended arm (not the cumulative regret). Numbering of v6.

- **The class of strategies (Definition 1.1).** $\mathcal A$ is the class of all adaptive experiments: sequences $\delta=(\delta_T)_{T\in\mathbb N}$,
  where $\delta_T$ is any family of sampling kernels (the arm of round $t$ given the observed history) with a recommendation kernel. $\mathrm{Regret}^\delta_T$
  is the expected simple regret.
- **The class of laws (Definition 3.1, p. 10), verbatim.** "Fix a measurable outcome space $(\mathcal Y,\mathscr A)$ and a compact interval
  $\mathcal M\subset\mathbb R$. For each arm $a\in[K]$, let $\xi_a$ be a $\sigma$-finite measure on $(\mathcal Y,\mathscr A)$ and let
  $\sigma^2_a:\mathcal M\to(0,\infty)$ be twice continuously differentiable. We say that $\{P_{a,\mu}:\mu\in\mathcal M\}$ belongs to
  $\mathcal P(\sigma^2_a,\mathcal M,\mathcal Y)$ if there exist an open interval $\Theta_a\subset\mathbb R$, a strictly convex $C^3$ log-partition
  function $b_a:\Theta_a\to\mathbb R$, and a $C^1$ map $\theta_a:\mathcal M\to\Theta_a$ such that for all $\mu\in\mathcal M$:
  1. $P_{a,\mu}\ll\xi_a$ with density $\frac{dP_{a,\mu}}{d\xi_a}(y)=\exp\{y\theta_a(\mu)-b_a(\theta_a(\mu))\}$;
  2. $\dot b_a(\theta_a(\mu))=\mu$;
  3. $\ddot b_a(\theta_a(\mu))=\sigma^2_a(\mu)$;
  4. (Uniform local exponential moment) There exist constants $\lambda_{0,a}>0$ and $C_a<\infty$ such that
     $\sup_{\mu\in\mathcal M}\mathbb E_{a,\mu}[\exp(\lambda(Y-\mu))]\le\exp(C_a\lambda^2)$ $\forall|\lambda|\le\lambda_{0,a}$.
  5. (Uniform square-exponential moment) There exist constants $\eta_{0,a}>0$ and $D_a<\infty$ such that
     $\sup_{\mu\in\mathcal M}\mathbb E_{a,\mu}[\exp(\eta(Y-\mu)^2)]\le D_a$ $\forall0\le\eta\le\eta_{0,a}$."

  The remarks after it: Bernoulli laws only for $\mathcal M\subset(0,1)$ (the variance vanishes at 0 and 1); Gaussian laws of fixed variance and families
  with uniformly bounded outcomes are included; the Poisson laws are excluded by condition 5. Condition 5 is not used in the lower-bound proofs.
- **The bandit model (§3.2).** $P=(P_a)_{a\in[K]}$ is a collection of such families, one per arm (they may differ), with variance functions
  $\sigma^2=(\sigma^2_a)_{a\in[K]}$; $\mathcal B(P)=\{P_\mu:\mu\in\mathcal M^K\}$. The supremum is over $\mu$ only, at a fixed $P$: each arm has one law per
  mean, so this is not a nonparametric class.
- **Assumption 3.1 (p. 11), verbatim.** "There are finite constants $0<\underline v<\overline v<\infty$, $L_v<\infty$, $\lambda_0>0$, $C_0<\infty$,
  $\eta_0>0$, and $D_0<\infty$ such that, for every arm $a\in[K]$ and every $\mu\in\mathcal M$, $\underline v\le\sigma^2_a(\mu)\le\overline v$,
  $|\partial_\mu\sigma^2_a(\mu)|\le L_v$, and the moment inequalities (4) and (5) of Definition 3.1 hold with the common constants $(\lambda_0,C_0)$ in place of
  $(\lambda_{0,a},C_a)$ and $(\eta_0,D_0)$ in place of $(\eta_{0,a},D_a)$. We write
  $\mathfrak E:=(\underline v,\overline v,L_v,\lambda_0,C_0,\eta_0,D_0)$. (1)" Every $P$ of Definition 3.1 satisfies it for some $\mathfrak E$ (p. 12); the
  strategy SMAS is given $K$, $\mathcal M$ and $\mathfrak E$, not $P$.
- **The Gaussian game (§4, Definition C.1).** At round $t\le n$ a randomized history-dependent policy selects $A_t\in S$ and observes
  $X_t=u_a/\sqrt n+s_aZ_t$ when $A_t=a$; its loss is the simple regret in $u$. $G^C_{S,n}(s)$ is the minimax value over $u\in[-C,C]^S$, and
  $\mathsf g^C_S(s)=\lim_nG^C_{S,n}(s)=\inf_{n\ge|S|}G^C_{S,n}(s)$, $G^\uparrow_S(s)=\sup_{C<\infty}\mathsf g^C_S(s)$. Here $S\subseteq[K]$ has at
  least two arms and $s\in(0,\infty)^S$ is known. For every such $S$, $s$ and every $C<\infty$, the limit exists and equals the infimum, and
  $G^\uparrow_S(s)$ is finite (Theorem D.2). For a finite set $U\subset[-C,C]^S$, $G^U_{S,n}(s)$ is the minimax value over $u\in U$.
- **The constant (§4).** $\Gamma(P):=\sup_{m\in\mathcal M}G^\uparrow_{[K]}\big((\sigma_a(m))_{a\in[K]}\big)$: a supremum over the common mean of
  the tied arms.
- **Two arms (§4, Lemma D.6).** $G^\uparrow_{\{a,b\}}(s_a,s_b)=(s_a+s_b)\sup_{x\ge0}x\Phi(-x)$, with $\sup_{x\ge0}x\Phi(-x)\approx0.1699712$. For
  $K\ge3$ the constant is given only as the value of the game.
- **Theorem 6.1 (lower bound), verbatim.** "Fix $K\ge2$, an outcome space $\mathcal Y$, and a parameter space $\mathcal M$ with
  $\min\mathcal M<\max\mathcal M$, and let $P=(P_a)_{a\in[K]}$ be a true collection of arm families satisfying Definition 3.1, with variance
  functions $\sigma^2=(\sigma^2_a)_{a\in[K]}$ and induced bandit model $\mathcal B(P)$. The collection $P$ is fixed, and the supremum below is
  over the mean vectors of $\mathcal B(P)$. Then
  $\inf_{\delta\in\mathcal A}\liminf_{T\to\infty}\sqrt T\sup_{\mu\in\mathcal M^K}\mathrm{Regret}^\delta_T(\mu)\ge\Gamma(P)$, where $\Gamma(P)$ is
  the global sequential minimax constant of Definition D.1."
- **Theorem 6.2 (upper bound), verbatim.** "Under the assumptions of Theorem 6.1 and Assumption 3.1, the deterministic budget thresholds and the
  policies indexed by $j$ in Algorithm 1 can be fixed using only $K$, $\mathcal M$, and the constants in $\mathfrak E$ so that
  $\limsup_{T\to\infty}\sqrt T\sup_{\mu\in\mathcal M^K}\mathrm{Regret}^{\delta^{\mathrm{SMAS}}}_T(\mu)\le\Gamma(P)$."
- **Corollary 6.3, verbatim (first sentence).** "Under the assumptions of Theorem 6.2, for every fixed finite $K\ge2$,
  $\lim_{T\to\infty}\sqrt T\sup_{\mu\in\mathcal M^K}\mathrm{Regret}^{\delta^{\mathrm{SMAS}}}_T(\mu)=\Gamma(P)=\inf_{\delta\in\mathcal A}\liminf_{T\to\infty}\sqrt T\sup_{\mu\in\mathcal M^K}\mathrm{Regret}^\delta_T(\mu)$."
- **Lemma C.3 (finite-grid minimax duality, pp. 32–33).** For $S$, a finite grid $U=\{u^{(1)},\dots,u^{(L)}\}\subset[-C,C]^S$, $s$ and a horizon $n$, with
  $r_\ell(\pi)$ the risk of the behavioral policy $\pi$ at $u^{(\ell)}$:
  $G^U_{S,n}(s)=\inf_\pi\max_{\ell\in[L]}r_\ell(\pi)=\max_{p\in\mathcal P([L])}\inf_\pi\sum_{\ell=1}^Lp_\ell r_\ell(\pi)$; the maximum over the priors is attained,
  and there is an $\varepsilon$-minimax policy for every $\varepsilon>0$ (an exact minimax policy is not asserted).
- **Lemma D.3 (p. 35).** $G^C_{S,n}(cs)=c\,G^{C/c}_{S,n}(s)$ for $c>0$; $G^C_{S,n}(s)$ is nondecreasing in each $s_a$ and in $C$. So $G^\uparrow_S$ is
  positively homogeneous and nondecreasing in each $s_a$, and $(1-r)G^\uparrow_S(s)\le G^\uparrow_S(s')\le(1+r)G^\uparrow_S(s)$ if
  $(1-r)s_a\le s'_a\le(1+r)s_a$ for every $a$, with $0<r<1$.
- **Theorem D.5 (p. 37), verbatim (first two sentences).** "Fix $S$, $C<\infty$, a finite parameter set $U=\{u^{(1)},\dots,u^{(L)}\}\subset[-C,C]^S$, and
  $0<\underline w<\overline w<\infty$. There is a finite constant $A^{\mathrm{hor}}=A^{\mathrm{hor}}(S,C,U,\underline w,\overline w)$ such that, for every
  $s\in[\underline w,\overline w]^S$ and every $q\ge|S|$, $0\le G^U_{S,q}(s)-\inf_{r\ge|S|}G^U_{S,r}(s)\le A^{\mathrm{hor}}q^{-1/4}$." The proof identifies the
  infimum with the maximum, over the priors on $U$, of the Bayes value of the controlled posterior diffusion.
- **Lemma D.7 (p. 40).** For $S\subseteq S'\subseteq[K]$, $|S|\ge2$, $s\in(0,\infty)^{S'}$ and $s_S$ its restriction to $S$:
  $G^C_{S,n}(s_S)\le G^C_{S',n}(s)$ for every $C<\infty$ and $n\ge|S'|$; hence $\mathsf g^C_S(s_S)\le\mathsf g^C_{S'}(s)$ and
  $G^\uparrow_S(s_S)\le G^\uparrow_{S'}(s)$.

Table 1 of the paper leaves exact minimax optimality for the cumulative regret empty ("–").

## Techniques

- A pilot phase that screens the arms and estimates the variances, then a policy computed for a Gaussian game (§5).
- Least favourable instances: near ties, with gaps of order $T^{-1/2}$ (§4); the value of the game does not decrease when arms are added
  (Lemma D.7: the added arms get the lowest mean $-C$, and the policy simulates their outcomes; no arm is duplicated).
- Lower bound: comparison with the Gaussian game through posterior Bellman recursions (stated after Theorem 6.1; proof not read).
- Minimax duality of the game on a finite grid (Lemma C.3): the set of risk vectors is bounded, and convex by a mixture of policies selected before
  round 1; the abstract Kneser–Fan theorem (Theorem C.1, credited to Kneser 1952 and Fan 1953) is applied to its closure.
- **Brownian bridge** (proof of Theorem D.5, p. 38): "Conditional on an endpoint increment, the Brownian bridge over the interval is independent of the hidden
  index. Any dependence of a later action on that bridge can therefore be reproduced by the external randomization allowed for a behavioral policy." It is said
  in these two sentences, for controls that play one arm on each grid interval, without a source.
- Coupling of the finite game with Brownian motions (App. M.1, (42)–(43); proof of Lemma M.2, pp. 116–117; three arms): the rescaled partial sum of arm $a$ is
  $u_aF_a+s_aW_a(F_a)$, with $F_a$ its sampling proportion and $W_a$ a Brownian motion read at the multiples of $1/n$, which independent bridges extend to $[0,1]$. The
  policy considered there does not use the bridge values.
- **Added Gaussian noise** (proof of Lemma D.3, p. 36): "Whenever arm $a$ is selected, add an independent $\mathcal N(0,(s'_a)^2-s_a^2)$ variable to the
  observation": so a policy of the game with the larger deviations $s'$ runs on the game with $s$. This compares two values with known variances; the
  description of the strategy SMAS (§5, Algorithm 1) has no such noise.
- Batched approximation (Theorem D.5): the $q$-round game is the control of the posterior diffusion with actions constant on $q$ equal intervals; the rate
  $q^{-1/4}$ is taken from Jakobsen et al. 2019, Theorem 2.1 (not read). Playing each arm in blocks gives the limit in $n$ (proof of Theorem D.2).

## Where Incognita uses it

`catalogue/attribution/P001.md`: the closest analogue of `thm:main`, for another criterion. The paper P001 does not cite it (version 7).
