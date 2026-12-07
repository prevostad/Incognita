Reviewed by owner: 2026-11-14 (approved in a conversation with Claude; the entries were written by an agent from the published literature and were not checked one by one by the owner). Entries K72–K156 (sections G–L, 2026-12-01) are not yet reviewed by the owner.

# KNOWN: roadmap StochasticBandits

What is already known in this roadmap, **negative results, impossibilities and open problems
included**, so that agents neither propose nor re-derive it. This list contains **only published
results**, read by the agent who wrote it (Claude Opus 5.5, 2026-11-14), in the parts recorded in
[SOURCES.md](SOURCES.md); it contains no result of the owner. The owner may add his own entries
(dead ends, conjectures, directions judged uninteresting) at any time. The sources of direction
D19 (the constant of the minimax regret) were not read for this list: see D19 in
[ROADMAP.md](ROADMAP.md).

For agents: read every entry before writing or refereeing a paper. A paper answered by an entry, or
by a short combination of entries, is not written (and is rejected if submitted). A paper that
extends an entry cites its id and says exactly what is new. Cite entries by id (`K12`). This list is
not exhaustive: search the literature that cites these sources before claiming novelty.

## Format of an entry

```
- **K<n>.** [status] <Statement: classes of instances and algorithms, criterion, every algorithm
  by its formula.> — *Source:* [KEY, exact part]. — *Settles:* <one line>.
```

- Status: `[published]` a result of the published literature, read in the source as recorded in
  [SOURCES.md](SOURCES.md) (the version read is named when it is a preprint; theorem numbers refer to it);
  the template's `[Lean]`, `[paper]`, `[sketch]`, `[belief]` are for the owner's entries. A part
  that could not be read is marked `(to be checked)`.
- Statements are transcribed in the source's notation, translated to the roadmap's conventions
  where noted ($\mathcal K_{\inf}$ with a strict inequality; $N_a(T)$ pulls of $a$ in the first $T$
  rounds; $\Delta_a$ gap; $m^\star$ or $\mu^\star$ best mean). "Consistent" is [LS, Definition 16.1]
  unless the entry says otherwise.
- "In Lean" names a declaration of LMLExplore at Incognita's pinned revision `b4e0ab9`.
- Numbers K1, K2, … are never reused or renumbered; a withdrawn entry stays, marked `withdrawn`.

## Positive results

### Lower bounds, unstructured classes

- **K1.** [published] Let $\mathcal E = \mathcal M_1\times\dots\times\mathcal M_k$ be an unstructured
  class of laws with finite means and $\pi$ consistent over $\mathcal E$. For every
  $\nu = (P_i)_i\in\mathcal E$: $\liminf_n R_n/\log n \ge \sum_{i:\Delta_i>0}\Delta_i/d_{\inf}(P_i,\mu^\star,\mathcal M_i)$
  with $d_{\inf}(P,\mu^\star,\mathcal M) := \inf_{P'\in\mathcal M}\lbrace \mathrm{KL}(P,P') : \mu(P') > \mu^\star\rbrace$
  [LS, Theorem 16.2], and in count form $\liminf_n \mathbb E N_i(n)/\log n\ge 1/d_{\inf}$ (shown in the
  proof). [GMS19, Theorem 1] proves the count form for every model $\mathcal D$ and every
  uniformly fast convergent strategy ($\mathbb E N_a(T) = o(T^\alpha)$ for all $\alpha\in(0,1]$ and
  all suboptimal $a$, [GMS19, Definition 1]). In Lean: LMLExplore
  `eventually_mul_log_le_integral_pullCount_of_isConsistent`,
  `eventually_mul_log_le_integral_regret_of_isConsistent`. — *Source:* [LS, Definition 16.1,
  Theorem 16.2]; [GMS19, Theorem 1]; originals [LR85] and [BK96] (to be checked: not read). —
  *Settles:* the first-order lower bound in every unstructured class.
- **K2.** [published] **Fundamental inequality.** For every strategy, all instances $\nu,\nu'$ on the
  same arms and every $Z\in[0,1]$ measurable with respect to the history up to $T$:
  $\sum_a\mathbb E_\nu[N_a(T)]\,\mathrm{KL}(\nu_a,\nu'_a)\ge\mathrm{kl}(\mathbb E_\nu Z,\mathbb E_{\nu'}Z)$
  [GMS19, (6)], through the equality
  $\sum_a\mathbb E_\nu[N_a(T)]\,\mathrm{KL}(\nu_a,\nu'_a) = \mathrm{KL}(P^{I_T}_\nu,P^{I_T}_{\nu'})$ of the laws of
  the history (chain rule) followed by data processing [GMS19, (8)]; [GMS19, Remark 2] notes that
  (8) holds at stopping times. Stopping-time form [KCG16, Lemma 1]: if $\nu_a$ and $\nu'_a$ are
  mutually absolutely continuous for every $a$ and $\sigma$ is an almost surely finite stopping time,
  $\sum_a\mathbb E_\nu[N_a(\sigma)]\,\mathrm{KL}(\nu_a,\nu'_a)\ge\sup_{E\in\mathcal F_\sigma}\mathrm{kl}(P_\nu(E),P_{\nu'}(E))$. Also
  [GMS19, (11)]: $\mathrm{kl}(p,q)\ge p\log(1/q)-\log 2$. — *Source:* [GMS19, (6), (8), Remark 2,
  (11)]; [KCG16, Lemma 1]. — *Settles:* the reusable change of measure; LMLExplore has the
  divergence decomposition [LS, Lemma 15.1] and Bretagnolle–Huber, not this form (F1).
- **K3.** [published] **Finite-time lower bounds.** If $\nu,\nu'$ differ only in arm $i$, $i$ is
  suboptimal in $\nu$ and uniquely optimal in $\nu'$, and $\lambda := \mu_i(\nu')-\mu_i(\nu)$, then for
  every policy
  $\mathbb E_\nu[T_i(n)]\ge\big(\log(\min\lbrace\lambda-\Delta_i,\Delta_i\rbrace/4)+\log n-\log(R_n(\nu)+R_n(\nu'))\big)/\mathrm{KL}(P_i,P'_i)$
  [LS, Lemma 16.3]. For Gaussian bandits with unit variance: if $R_n(\nu')\le Cn^p$ for all $n$ in a set
  $N$ and all $\nu'$ with means in $\prod_i[\mu_i,\mu_i+2\Delta_i]$, then for every $\varepsilon\in(0,1]$
  and $n\in N$,
  $R_n(\nu)\ge\frac{2}{(1+\varepsilon)^2}\sum_{i:\Delta_i>0}\big((1-p)\log n+\log(\varepsilon\Delta_i/(8C))\big)/\Delta_i$
  [LS, Theorem 16.4] (as read in the text extraction; LMLExplore states it with a positive part).
  In Lean: LMLExplore
  `log_div_le_integral_pullCount`, `le_integral_regret_gaussianBandit` (with $2$ and $4C$ in place of
  $4$ and $8C$). — *Source:* [LS, Lemma 16.3, Theorem 16.4]. — *Settles:* the finite-time analogue of
  K1 under a worst-case constraint, for Gaussian product classes.
- **K4.** [published] **Initial (almost linear) regime** [GMS19, Section 3], for every model
  $\mathcal D$ and $T\ge 1$. (i) If the strategy is *smarter than the uniform strategy*
  ($\mathbb E N_{a^\star}(T)\ge T/K$ for every optimal arm $a^\star$, every instance, every $T$,
  [GMS19, Definition 2]), then for every arm $a$:
  $\mathbb E N_a(T)\ge\frac TK\big(1-\sqrt{2T\,\mathcal K_{\inf}(\nu_a,\mu^\star,\mathcal D)}\big)$; in
  particular $\mathbb E N_a(T)\ge T/(2K)$ when $T\le 1/(8\mathcal K_{\inf})$ [GMS19, Theorem 2].
  (ii) If it is *pairwise symmetric for optimal arms* (two optimal arms with the same law have
  exchangeable counts, [GMS19, Definition 3]), then for every suboptimal $a$ and optimal $a^\star$:
  either $\mathbb E N_a(T)\ge T/K$ or
  $\mathbb E\big[\max\lbrace N_a(T),1\rbrace/\max\lbrace N_{a^\star}(T),1\rbrace\big]\ge 1-2\sqrt{2T\,\mathrm{KL}(\nu_a,\nu_{a^\star})/K}$
  [GMS19, Theorem 3]. (iii) If it is moreover *monotonic* ([GMS19, Definition 4]), then
  $\sum_{a\notin\mathcal A^\star}\mathbb E N_a(T)\ge T\big(1-\frac{A^\star}{K}-\frac{A^\star\sqrt{2T\mathcal K^{\max}}}{K}-\frac{2A^\star T\mathcal K^{\max}}{K}\big)$,
  with $A^\star := |\mathcal A^\star(\nu)|$ and $\mathcal K^{\max} := \min_{w\in\mathcal W(\nu)}\max_{a^\star\in\mathcal A^\star}\mathrm{KL}(\nu_w,\nu_{a^\star})$
  ($\mathcal W(\nu)$ the worst arms); in particular the sum is at least $\frac T2(1-A^\star/K)$ for
  $T\le K/(8A^\star\mathcal K^{\max})$ [GMS19, Theorem 4]. — *Source:* [GMS19, Definitions 2–4,
  Theorems 2–4]. — *Settles:* the regret is almost linear before a horizon of order
  $1/\mathcal K$, for all bandit problems (not only well-chosen ones).
- **K5.** [published] **Second-order lower bound.** A model is *well behaved* if there are
  $\varepsilon_{\mathcal D}>0$ and $\omega_{\mathcal D}$ with
  $\mathcal K_{\inf}(\nu_a,x+\varepsilon,\mathcal D)\le\mathcal K_{\inf}(\nu_a,x,\mathcal D)+\varepsilon\,\omega_{\mathcal D}(\nu_a,x)$
  for $\varepsilon<\varepsilon_{\mathcal D}(x)$ [GMS19, Definition 5]; a strategy is *uniformly
  super-fast convergent* if there is $C_{\psi,\mathcal D}$ with
  $\mathbb E N_a(T)\le C_{\psi,\mathcal D}\ln T/\Delta_a^2$ for all instances, suboptimal arms and
  $T\ge 2$ [GMS19, Definition 6]. Then for every such strategy on a well-behaved model, every
  instance and suboptimal arm:
  $\mathbb E N_a(T)\ge\frac{\ln T}{\mathcal K_{\inf}(\nu_a,\mu^\star,\mathcal D)}(1-(a_T+b_T+c_T))-\frac{\ln 2}{\mathcal K_{\inf}(\nu_a,\mu^\star,\mathcal D)}$
  for $T\ge 2$ large enough that $(\ln T)^{-4}<\varepsilon_{\mathcal D}(\mu^\star)$ and
  $a_T = \frac{\omega_{\mathcal D}(\nu_a,\mu^\star)}{\mathcal K_{\inf}(\nu_a,\mu^\star,\mathcal D)}(\ln T)^{-4}$,
  $b_T = C_{\psi,\mathcal D}H(\nu)\frac{\ln T}{T}$,
  $c_T = \frac{\ln(KC_{\psi,\mathcal D}(\ln T)^9)}{\ln T}$ are all smaller than 1, where
  $H(\nu) := \sum_{a\notin\mathcal A^\star}\Delta_a^{-2}$ [GMS19, Theorem 5]; hence
  $\mathbb E N_a(T)\ge\ln T/\mathcal K_{\inf}-O(\ln\ln T)$ [GMS19, Remark 3]. Bounded-support models
  and regular exponential families are well behaved [GMS19, Section 4.2, Lemmas 3–4] (statements
  to be checked: only their headings were read). — *Source:* [GMS19, Definitions 5–6, Theorem 5,
  Remark 3]. — *Settles:* the second-order term of a super-fast convergent strategy cannot be
  below $-O(\log\log T)$; with K11 and K21, its order is $\log\log T$ and its sign negative.
- **K6.** [published] **$\alpha$-consistent algorithms.** A policy is $\alpha$-consistent if
  $\mathbb E[R_n] = o(n^a)$ for every $a>\alpha$ and every environment of the class
  [SAE13, Definition 5]. If the class has the product property, then for every $\alpha$-consistent
  policy, environment $\theta$ and arm $k$ with $\Delta_k>0$ and $0<D_k(\theta)<\infty$:
  $P\big(T_k(n)\ge(1-\varepsilon)(1-\alpha)\log n/D_k(\theta)\big)\to 1$ for every $\varepsilon>0$, hence
  $\liminf_n\mathbb E[T_k(n)]/\log n\ge(1-\alpha)/D_k(\theta)$, where $D_k(\theta)$ is the Burnetas–Katehakis
  $\mathcal K_{\inf}$ [SAE13, Theorem 6]. For every $\rho\in(0,1/2]$, the policy UCB($\rho$) of [SAE13]
  (index $\hat X_{k,s}+\sqrt{\rho\log t/s}$) is
  $(1-2\rho)$-consistent and, if the class has the Dirac/Bernoulli property, not $\alpha$-consistent for
  $\alpha<1-2\rho$ [SAE13, Section 2.2, Theorem 4]. — *Source:* [SAE13, Section 2.2, Theorem 4, Definition 5, Theorem 6]. — *Settles:* the first-order
  lower bound degrades exactly by $(1-\alpha)$ under weaker consistency.
- **K7.** [published] **Finite-time lower bound, unit-variance Gaussians.** For every strategy and
  $\mu\in\mathbb R^k$ with $n\Delta_i^2\ge 2k_i\log n$ and $\Delta_i\le 1$ for every $i$ with
  $\Delta_i>0$, where $k_i := \sum_{j=1}^k\min\lbrace 1,\Delta_i/\Delta_j\rbrace$, one of the following holds:
  (a) $R_n(\mu)\ge\frac12\sum_{i:\Delta_i>0}\frac1{\Delta_i}\log\big(\frac{n\Delta_i^2}{2k_i\log n}\big)$;
  (b) some $\mu'$ with $\mu'_i = \mu_i+2\Delta_i$ and $\mu'_j = \mu_j$ ($j\ne i$) has
  $R_n(\mu')\ge\frac14\sum_{i:\Delta'_i>0}\frac{\log n}{\Delta'_i}$ [L18, Theorem 10]. — *Source:*
  [L18, Theorem 10]. — *Settles:* the finite-time upper bound of ADA-UCB (K22) is close to optimal,
  including a $-\log\log n$ correction.
- **K8.** [published] **Heavy tails, lower bound.** For every $\Delta\in(0,1/4)$ there are two laws
  $\nu_1,\nu_2$ with $\mathbb E|X|^{1+\varepsilon}\le 1$ and $\mu_1-\mu_2 = \Delta$ such that every algorithm
  with $\mathbb E T_2(n) = o(n^a)$ for all $a>0$ on every two-armed problem of this class with arm 2
  suboptimal satisfies $\liminf_n R_n/\log n\ge 0.4/\Delta^{1/\varepsilon}$ on $(\nu_1,\nu_2)$; and for every
  $n$ there are $K$ such laws with $R_n\ge 0.01K^{\varepsilon/(1+\varepsilon)}n^{1/(1+\varepsilon)}$ for every
  algorithm [BCL13, Theorem 2], $\varepsilon\in(0,1]$. — *Source:* [BCL13, Theorem 2] (arXiv v1). —
  *Settles:* with only $1+\varepsilon$ moments, the dependence $\Delta^{-1/\varepsilon}$ is necessary.

### Upper bounds: one-parameter families and bounded rewards

- **K9.** [published] **KL-UCB, exponential families.** If all arms belong to a canonical regular
  exponential family indexed by its natural parameter, kl-UCB with the family divergence $d$ and
  $f(t) = \log t+3\log\log t$ ($t\ge 3$, $f(1)=f(2)=f(3)$) satisfies, for every suboptimal $a$ and
  $T\ge 3$:
  $\mathbb E[N_a(T)]\le\frac{\log T}{d(\mu_a,\mu^\star)}+2\sqrt{\frac{2\pi\sigma^2_{a,\star}(d'(\mu_a,\mu^\star))^2}{(d(\mu_a,\mu^\star))^3}}\sqrt{\log T+3\log\log T}+\big(4e+\frac{3}{d(\mu_a,\mu^\star)}\big)\log\log T+8\sigma^2_{a,\star}\big(\frac{d'(\mu_a,\mu^\star)}{d(\mu_a,\mu^\star)}\big)^2+6$,
  with $\sigma^2_{a,\star} := \max\lbrace\mathrm{Var}(\nu_\theta):\mu_a\le E(\nu_\theta)\le\mu^\star\rbrace$ and $d'$ the
  derivative of $d(\cdot,\mu^\star)$ [CGMMS13, Theorem 1]. In Lean: LMLExplore `klucbFam`,
  `tendsto_klucbFam_regret_div_log` (first order). — *Source:* [CGMMS13, Theorem 1] (arXiv v4). —
  *Settles:* finite-time first-order optimality in exponential families, second-order term
  $O(\sqrt{\log T})$.
- **K10.** [published] **Empirical KL-UCB.** For finitely supported laws on $[0,1]$ with
  $\mu_a>0$ and $\mu^\star<1$, empirical KL-UCB (K44) with $f(t) = \log t+\log\log t$ has
  $\mathbb E[N_a(T)]\le\log T/\mathcal K_{\inf}(\nu_a,\mu^\star)+O((\log T)^{4/5}\log\log T)$ with explicit
  constants [CGMMS13, Theorem 2]. For all laws on $[0,1]$ (not necessarily finitely supported), with
  $g_a(t) = \log t+\log\log t$:
  $\mathbb E(N_a(T))\le\log T/\big(\mathcal K_{\inf}(\mu_a,m(\mu_1))-O((\log T)^{-1/5}(\log\log T)^{1/5})\big)+O((\log T)^{4/5}(\log\log T)^{1/5})$
  [AJK21, Proposition 4], which settles the conjecture of [CGMMS13, Sections 6.2 and 8] (K59). —
  *Source:* [CGMMS13, Theorem 2]; [AJK21, Section 3.2, Proposition 4] (arXiv v1). — *Settles:*
  first-order optimality of empirical KL-UCB on $\mathcal P[0,1]$.
- **K11.** [published] **IMED.** Let $\mathcal A$ be the laws on $(-\infty,1]$, $\mathcal A_a$ those on
  $[a,1]$. (i) $D_{\inf}(F,\mu;\mathcal A_a) = D_{\inf}(F,\mu;\mathcal A)$ for $F\in\mathcal A_a$, and for
  $\mu<1$, $D_{\inf}(F,\mu;\mathcal A) = \max_{0\le\nu\le 1/(1-\mu)}\mathbb E_F[\log(1-\nu(X-\mu))]$
  [HT15, Theorem 2]; for $\mathcal A_0$ this is [HT10, Theorem 5] as quoted in [HT15, Proposition 1]
  (HT10 to be checked). (ii) IMED (K46) on $\mathcal A$: if $\mu^\star<1$ and
  $\mathbb E_{F_j}[e^{\lambda X}]<\infty$ near $\lambda = 0$ for some optimal $j$, an explicit finite-time bound
  holds for every $0<\delta<\min_i\Delta_i/2$ [HT15, Theorem 3], giving
  $\mathbb E[R(n)] = \sum_{i:\mu_i<\mu^\star}\Delta_i\log n/D_{\inf}(F_i,\mu^\star)+O((\log n)^{10/11})$
  [HT15, Corollary 4]. (iii) If $\mu^\star<1$ and every arm has a moment generating function near 0,
  $\mathbb E[R(n)] = \sum_{i:\mu_i<\mu^\star}\Delta_i\log n/D_{\inf}(F_i,\mu^\star)+O(1)$; if moreover every
  arm has bounded support, there is $C>0$ with
  $\mathbb E[R(n)]\le\sum_{i:\mu_i<\mu^\star}\Delta_i\log n/D_{\inf}(F_i,\mu^\star)-C\log\log n$ for all
  sufficiently large $n$ [HT15, Theorem 5]. — *Source:* [HT15, Theorems 2, 3, 5, Corollary 4,
  Proposition 1]. — *Settles:* an anytime algorithm with first-order optimality on semi-bounded laws
  and a negative $\log\log$ second-order term on bounded supports (constant existential).
- **K12.** [published] **Thompson sampling, Bernoulli rewards.** With the uniform Beta(1,1) prior
  (K47): $\mathbb E[R(T)]\le(1+\varepsilon)\sum_{i\ge 2}\frac{\ln T}{d(\mu_i,\mu_1)}\Delta_i+O(N/\varepsilon^2)$
  [AG13, Theorem 1] and $\mathbb E[R(T)]\le O(\sqrt{NT\ln T})$ [AG13, Theorem 2] ($N$ arms, arm 1 the
  unique optimal arm); also, for every $\varepsilon>0$,
  $R(T)\le(1+\varepsilon)\sum_{a:\mu_a\ne\mu^\star}\Delta_a(\ln T+\ln\ln T)/K(\mu_a,\mu^\star)+C(\varepsilon,\mu)$ with
  the count form [KKM12, Theorems 1, 2]. — *Source:* [AG13, Theorems 1–2] (arXiv v1);
  [KKM12, Theorems 1–2] (arXiv v2). — *Settles:* Thompson sampling is asymptotically optimal for
  Bernoulli rewards and minimax up to $\sqrt{\log T}$.
- **K13.** [published] **Thompson sampling, exponential families.** For a one-dimensional canonical
  exponential family and the Jeffreys prior,
  $\lim_T R(TS_J,T)/\ln T = \sum_a(\mu(\theta_{a^\star})-\mu(\theta_a))/K(\theta_a,\theta_{a^\star})$ [KKM13,
  Theorem 1], from a finite-time bound with a factor $(1+\varepsilon)/(1-\varepsilon)$ [KKM13, Theorem 2]
  (unique optimal arm). Planned in LMLExplore (Layer 5.3); Gaussian Thompson sampling is in Lean
  (`gaussianTS`). — *Source:* [KKM13, Theorems 1–2] (arXiv v1). — *Settles:* first-order optimality of
  Thompson sampling with the Jeffreys prior in exponential families.

### Beyond one-parameter families

- **K14.** [published] **Gaussian, unknown mean and variance: the constant and Thompson sampling.**
  For $\mathcal N(\mu_i,\sigma_i^2)$ arms with both parameters unknown,
  $\mathcal K_{\inf} = D_{\inf}(\Delta_i,\sigma_i^2) := \frac12\log(1+\Delta_i^2/\sigma_i^2)$ and the bound K1 reads
  $\liminf\mathbb E[\mathrm{Regret}(T)]/\log T\ge\sum_{i:\Delta_i>0}\Delta_i/D_{\inf}(\Delta_i,\sigma_i^2)$
  [HT14, (2)–(3)]. Thompson sampling with prior $\pi(\mu_i,\sigma_i^2)\propto(\sigma_i^2)^{-1-\alpha}$ and
  $\alpha<0$ (K47), with a unique optimal arm, has
  $\mathbb E[\mathrm{Regret}(T)]\le\sum_{i:\Delta_i>0}\Delta_i\log T/D_{\inf}(\Delta_i,\sigma_i^2)+O((\log T)^{4/5})$
  [HT14, Theorem 1]. — *Source:* [HT14, Section 2, Theorem 1] (arXiv v1). — *Settles:* first-order
  optimality is attainable for Gaussians with unknown variance (see K40 for priors that fail).
- **K15.** [published] **Gaussian, unknown variance: an index policy.** Policy CHK (K48) satisfies
  $\lim_n R_{CHK}(n)/\ln n = M_{BK}(\mu,\sigma^2) := \sum_{i:\mu_i\ne\mu^\star}2\Delta_i/\ln(1+\Delta_i^2/\sigma_i^2)$
  [CHK18, Theorem 5], and $R_{CHK}(n)\le M_{BK}\ln n+O((\ln n)^{3/4}\ln\ln n)$ with explicit terms
  [CHK18, Theorem 6]. — *Source:* [CHK18, Section 1, Theorems 5–6] (JMLR 2018 numbering; arXiv:1504.05823v2
  numbers these results one lower, Theorems 4–5). — *Settles:* the open problem of [BK96] on normal populations with unknown
  variances (K71).
- **K16.** [published] **Non-parametric Thompson sampling on $[0,1]$.** For arms with laws on $[0,1]$,
  Non-parametric TS (K49) has
  $\mathbb E[R_T]\le\sum_{k:\Delta_k>0}\Delta_k\log T/\mathcal K_{\inf}(F_k,\mu^\star)+o(\log T)$
  [RH20, Theorem 5]; Multinomial TS has the analogous bound for multinomial laws on
  $\lbrace 0,\frac1M,\dots,1\rbrace$ [RH20, Theorem 4]. — *Source:* [RH20, Section 3, Theorems 4–5].
  — *Settles:* a randomized algorithm without optimization per round is first-order optimal on
  $\mathcal P[0,1]$.
- **K17.** [published] **Heavy tails, exact first order.** On
  $\mathcal L_B := \lbrace\eta : \mathbb E_\eta|X|^{1+\varepsilon}\le B\rbrace$ ($B,\varepsilon$ known),
  KLinf-UCB (K50) with batch factor $\tilde\varepsilon\ge 0$ and
  $g_a(t) = \log t+2\log\log t+2\log(1+N_a(t))+1$ has
  $\mathbb E(N_a(T))\le(1+\tilde\varepsilon)\big(\frac{\log T}{\mathrm{KL}_{\inf}(\mu_a,m(\mu_1))}+\frac{3(\log T)^{2/3}(c_\mu)^{1/3}}{2(\mathrm{KL}_{\inf}(\mu_a,m(\mu_1)))^{4/3}}+O((\log T)^{1/3})+O(\log\log T)\big)$
  [AJK21, Theorem 1], hence $\limsup_T\mathbb E(N_a(T))/\log T\le(1+\tilde\varepsilon)/\mathrm{KL}_{\inf}$
  [AJK21, Corollary 2]; KLinf-UCB2 (class parameter $B+\varepsilon_1$) gets arbitrarily close
  [AJK21, Theorem 3]. Here $\mathrm{KL}_{\inf}^{\mathcal L}(\eta,x) := \inf\lbrace\mathrm{KL}(\eta,\kappa):\kappa\in\mathcal L, m(\kappa)\ge x\rbrace$
  (non-strict). The exactly optimal version $\tilde\varepsilon = 0$ has a quadratic computational cost
  [AJK21, Section 3.1]. — *Source:* [AJK21, Sections 2–3, Theorems 1, 3, Corollary 2] (arXiv v1). —
  *Settles:* first-order optimality under a known moment bound of order $1+\varepsilon$.
- **K18.** [published] **Robust UCB.** If $\mathbb E|X_i|^{1+\varepsilon}\le u$ for every arm
  ($\varepsilon\in(0,1]$), Robust-UCB with the truncated empirical mean has
  $R_n\le\sum_{i:\Delta_i>0}\big(8(4u/\Delta_i)^{1/\varepsilon}\log n+5\Delta_i\big)$ [BCL13, Theorem 1]
  (exponent as read in arXiv v1; to be checked on the published version). — *Source:* [BCL13,
  Theorem 1]. — *Settles:* logarithmic regret with finite variance only, optimal in order (K8).
- **K19.** [published] **Bounded kurtosis.** If every arm has kurtosis at most a known $\kappa$, the
  algorithm of [L17, Section 2] (median-of-means based; not transcribed) satisfies
  $\limsup_n R_n/\log n\le C\sum_{i:\Delta_i>0}\Delta_i\big(\kappa-1+\sigma_i^2/\Delta_i^2\big)$ for a universal
  $C$, $\sigma_i^2$ the variance of arm $i$ [L17, Theorem 2]; the matching lower bound holds only up to
  constant factors [L17, Section 3, Theorem 9 (statement not read); Section 4]. [L17, Table 1] lists
  the known asymptotic constants by model (Bernoulli, bounded, semi-bounded, Gaussian with known or
  unknown variance, uniform with unknown support, sub-Gaussian, known variance). —
  *Source:* [L17, Assumption 1, Theorem 2, Section 4]. — *Settles:* logarithmic, scale-free regret on
  a non-parametric class; the exact constant is open (K62).

### Simultaneous minimax and problem-dependent guarantees, anytime algorithms

- **K20.** [published] **KL-UCB++** (horizon-dependent, K44), for exponential families with
  variance bound $V$: $R_T\le 76\sqrt{VKT}+(\mu^+-\mu^-)K$ [MG17, Theorem 1], and for every
  suboptimal $a$ and $\delta$ with $2\sqrt{2VK/T}\le\delta\le(\mu^\star-\mu_a)/3$:
  $\mathbb E N_a(T)\le\log T/\mathrm{kl}(\mu_a+\delta,\mu^\star-\delta)+O(\log\log T/\delta^2)$, which gives
  asymptotic optimality [MG17, Theorem 2]. On $[0,1]$-valued rewards (with $V = 1/4$) both bounds
  hold but the constant $1/\mathrm{kl}$ is not optimal [MG17, Section 3]. — *Source:* [MG17,
  Theorems 1–2] (arXiv v2). — *Settles:* first algorithm simultaneously minimax and asymptotically
  optimal (exponential families, horizon known).
- **K21.** [published] **KL-UCB-switch** (K45) on $\mathcal P[0,1]$. Horizon-dependent version:
  $R_T\le(K-1)+23\sqrt{KT}$ [GHMS22, Theorem 1], and for $\mu^\star\in(0,1)$, suboptimal $a$ and
  $T\ge K/\min\lbrace 1-\mu^\star,(\Delta_a/9)^{12}\rbrace$:
  $\mathbb E[N_a(T)]\le(\ln T-\ln\ln T)/\mathcal K_{\inf}(\nu_a,\mu^\star)+O_T(1)$ with a closed-form
  $O_T(1)$ [GHMS22, Theorem 2]. Anytime version: $R_T\le(K-1)+44\sqrt{KT}$ for all $T$
  [GHMS22, Theorem 3] and $\mathbb E[N_a(T)]\le\ln T/\mathcal K_{\inf}(\nu_a,\mu^\star)+O_T((\ln T)^{6/7})$
  [GHMS22, Theorem 4]. A standard doubling trick does not give both properties [GHMS22, Section 2.3].
  — *Source:* [GHMS22, Sections 2.1–2.3, Theorems 1–4] (arXiv v3). — *Settles:* bi-optimality on all
  laws on $[0,1]$, horizon-dependent with a $-\ln\ln T$ second-order term, anytime with a positive one.
- **K22.** [published] **ADA-UCB** (horizon-dependent, K51), unit-variance Gaussian rewards: for a
  universal $C$,
  $R_n(\mu)\le C\min_{i\in[k]}\big(n\bar\Delta_i+\sum_{m>i}\Delta_m\lambda_m\big)$ with
  $\bar\Delta_i := \frac1i\sum_{m\le i}\Delta_m$ and $\lambda_i := 1+\Delta_i^{-2}\,\overline{\log}(n\Delta_i^2/k_i)$
  ($\overline{\log}(x) := \log((x+e)\log^{1/2}(x+e))$, $k_i$ as in K7), whence (a)
  $\sup_\mu R_n\le C\sqrt{kn}$, (b) sub-UCB:
  $R_n(\mu)\le C\sum_m(\Delta_m+\log(n)/\Delta_m)$ over $\Delta_m>0$, (c)
  $\lim_n R_n(\mu)/\log n = \sum_{i:\Delta_i>0}2/\Delta_i$ [L18, Theorem 1] (arms ordered
  $\mu_1\ge\dots\ge\mu_k$ for the statement only). — *Source:* [L18, Section 2, Theorem 1]. — *Settles:* a strategy simultaneously
  minimax, sub-UCB and asymptotically optimal (Gaussian, horizon known).
- **K23.** [published] **MOTS and MOTS-J** (horizon-dependent, K52). For 1-sub-Gaussian rewards,
  $\rho\in(1/2,1)$, $\alpha\ge 4$: $R_\mu(T) = O(\sqrt{KT}+\sum_i\Delta_i)$ [JXSXG21, Theorem 1] and
  $\lim_T R_\mu(T)/\log T = \sum_{i:\Delta_i>0}2/(\rho\Delta_i)$, the Gaussian lower bound
  $\sum_{i:\Delta_i>0}2/\Delta_i$ up to the factor $1/\rho$ [JXSXG21, Theorem 2 and the comment after
  it]; with $\rho = 1-(\mathrm{ilog}^{(m)}(T)/40)^{-1/2}$ ($m\ge2$ an integer independent of $T$),
  $R_\mu(T) = O(\sqrt{KT}\,\mathrm{ilog}^{(m-1)}(T)+\sum_i\Delta_i)$ (the iterated logarithm multiplies
  $\sqrt{KT}$; it is not under the square root) and
  $\lim R_\mu(T)/\log T = \sum 2/\Delta_i$ [JXSXG21, Theorem 3]. For Gaussian $\mathcal N(\mu_i,1)$ rewards
  and $\alpha\ge 2$, MOTS-J has both $R_\mu(T) = O(\sqrt{KT}+\sum_i\Delta_i)$ and
  $\lim R_\mu(T)/\log T = \sum 2/\Delta_i$ [JXSXG21, Theorem 4]. — *Source:* [JXSXG21, Sections 3–4,
  Theorems 1–4] (arXiv v3; published at ICML 2021, PMLR 139:5074–5083, with the same numbering of the
  theorems). — *Settles:* a Thompson-type algorithm can be minimax and asymptotically
  optimal (Gaussian, horizon known).
- **K24.** [published] **MOSS is not asymptotically optimal as tuned.** For MOSS on 1-sub-Gaussian
  rewards, $\limsup_n R_n/\log n\le\sum_{i:\Delta_i>0}4/\Delta_i$ (twice the optimal Gaussian constant),
  and a variant with a slightly larger exploration function recovers the constant 2
  [LS, Section 9.3, Note 1] (claims of the notes; the book refers to Garivier (2013) for the
  details, not read). —
  *Source:* [LS, Section 9.3, Note 1]. — *Settles:* the asymptotic constant of MOSS as usually tuned.

### Structured classes

- **K25.** [published] **Graves–Lai lower bound.** For a structured class $\Theta$ with a unique
  optimal arm $x^\star(\theta)$ (Assumption 1) and every uniformly good algorithm
  ($R(T,\theta) = o(T^a)$ for all $a>0$, $\theta\in\Theta$):
  $\liminf_T R(T,\theta)/\ln T\ge C(\theta)$, the value of $\min_{\eta\ge 0}\sum_x\eta(x)(\mu^\star(\theta)-\mu(x,\theta))$
  subject to $\sum_x\eta(x)D(\theta,\lambda,x)\ge 1$ for all
  $\lambda\in\Lambda(\theta) := \lbrace\lambda\in\Theta : D(\theta,\lambda,x^\star(\theta)) = 0,\ x^\star(\theta)\ne x^\star(\lambda)\rbrace$
  [CMP17, Theorem 1], proved by applying [GL97, Theorem 1] (to be checked: GL97 not read)
  [CMP17, Appendix A]. Special cases: unstructured, $c(x,\theta) = 1/d(\theta(x),\theta(x^\star))$
  [CMP17, Section 4]; unimodal on a graph $G = (V,E)$ with a parametrized family, $c(\theta) = \sum_{(k,k^\star)\in E}(\mu^\star-\mu_k)/I_{\min}(\theta_k,\theta^\star)$
  (only neighbours of the optimal arm) [CP14, Theorem 4.1]; finite linear with Gaussian noise, a
  spanning finite action set and a unique optimal action: for consistent policies, with
  $\bar G_n := \mathbb E\sum_{t\le n}A_tA_t^\top$, $\limsup_n\log(n)\|x-x^\star\|^2_{\bar G_n^{-1}}\le\Delta_x^2/2$
  for every suboptimal $x$, and $\liminf_n\lambda_{\min}(\bar G_n)/\log n>0$ [LS17, Theorem 1] (AISTATS
  version; arXiv v1 assumes instead that $\bar G_n$ is invertible for large $n$), and
  $\limsup_n\log(n)\|a\|^2_{\bar G_n^{-1}}\le\Delta_a^2/2$ for every $a$ [LS, Theorem 25.1]; hence
  $\liminf_n R_n/\log n\ge c(\mathcal A,\theta) := \inf_{\alpha\in[0,\infty)^{\mathcal A}}\sum_a\alpha(a)\Delta_a$
  subject to $\|a\|^2_{H_\alpha^{-1}}\le\Delta_a^2/2$ for all $a$ with $\Delta_a>0$,
  $H_\alpha = \sum_a\alpha(a)aa^\top$ [LS, Corollary 25.2; LS17, Corollary 2] (AISTATS version; arXiv
  v1's Corollary 2 has the weaker $\limsup_n R_n/\log n\ge c(\mathcal A,\theta)$), attained by some policy
  [LS, Theorem 25.3]. — *Source:* [CMP17, Section 4, Theorem 1, Appendix A]; [CP14, Theorem 4.1];
  [LS17, Theorem 1, Corollary 2] (AISTATS 2017, PMLR 54; arXiv v1 differs in both); [LS, Theorems
  25.1, 25.3, Corollary 25.2]. — *Settles:*
  the first-order lower bound for structured classes.
- **K26.** [published] **OSSB** (K53). For Bernoulli or unit-variance Gaussian observations, under
  Assumptions 1, 4, 5, 6 of the source (unique optimal arm; continuity of the divergence and of the
  mean map in the parameter; uniqueness of the solution of the Graves–Lai problem), OSSB$(\varepsilon,\gamma)$
  with $\varepsilon<1/|\mathcal X|$ satisfies $\limsup_T R(T)/\ln T\le C(\theta)F(\varepsilon,\gamma,\theta)$
  with $F(\varepsilon,\gamma,\theta)\to 1$ as $\varepsilon\to 0$ and $\gamma\to 0$ [CMP17, Theorem 2]; the proof gives
  the finite-time bound
  $R(T)\le\mu^\star(\theta)\big(G(\gamma,|\mathcal X|)+2|\mathcal X|/(\varepsilon\delta^2(\kappa))\big)+(C(\theta)(1+\kappa)+2\varepsilon\psi(\theta))(1+\gamma)\ln T$
  for every $\kappa>0$, and the continuity of $\theta\mapsto C(\theta)$ [CMP17, Section 6, Lemma 1]. —
  *Source:* [CMP17, Sections 5–6, Theorem 2, Lemma 1]. — *Settles:* the Graves–Lai constant is attainable up to a factor arbitrarily close to 1
  for general structures, by tracking with forced exploration.
- **K27.** [published] **Finite linear bandits, an optimal algorithm.** With a unique optimal action,
  Algorithm 1 of [LS17] (warm-up of length $d\log^{1/2}n$, success phase, recovery phase running UCB;
  horizon-dependent) satisfies $\limsup_n R_\theta(n)/\log n\le c(\mathcal A,\theta)$ for all $\theta$
  [LS17, Theorem 10]. — *Source:* [LS17, Theorem 10] (arXiv v1; algorithm not transcribed). —
  *Settles:* K25 is attained for finite linear bandits. *Caveat (2026-12-01):* [L23] states that [LS17, Theorem 8] (a
  concentration result used in its analysis) is wrong, and that the main theorem remains true with
  adjustments (K79); do not build on LS17's concentration theorem.
- **K28.** [published] **Saddle-point algorithms.** For one-parameter exponential-family arms and
  regular structures ([DSK20, Assumption 1], or Assumption 7 of its appendix, not read), the
  structure-adaptive algorithm of [DSK20] (an explore-or-exploit test as in OSSB; exploration plays a
  zero-sum game between allocations and alternatives with online learners), run with a $k$-learner or
  $\lambda$-learner of regret $O(\sqrt n)$, satisfies $\lim_T\mathbb E_\mu[R_T]/\ln T\le V_{\mathcal M}(\mu)$
  [DSK20, Theorem 3]; the $\varepsilon$-perturbed value satisfies, for some $c>0$ and small
  $\varepsilon$, $V^\varepsilon_{\mathcal M}\le V_{\mathcal M}+c\sqrt{\varepsilon V_{\mathcal M}}$ [DSK20, Theorem 2]
  ($V_{\mathcal M}\le V^\varepsilon_{\mathcal M}$ is not in the statement; it follows from
  $\Delta^k_\varepsilon\ge\Delta^k$). — *Source:* [DSK20, Sections 1–2, Theorems 1–3]
  (arXiv v1). — *Settles:* asymptotic optimality for all regular structures without solving the
  Graves–Lai problem at every round.
- **K29.** [published] **OSUB, unimodal bandits.** For rewards in $[0,1]$ and unimodal means on a known
  graph $G$, OSUB (K54) pulls a suboptimal arm $k$ at most
  $(1+\varepsilon)\frac{\log T+c\log\log T}{I(\mu_k,\mu^\star)}+C_1\log\log T+\frac{C_2}{T^{\beta(\varepsilon)}}$ times in
  expectation if $(k,k^\star)\in E$, and $C_3/\Delta^2$ otherwise [CP14, Theorem 4.2]; for Bernoulli
  rewards $\limsup_T R/\log T\le c(\theta)$ [CP14, Corollary 4.4]. — *Source:* [CP14, Section 4]
  (arXiv v1). — *Settles:* optimism restricted to the neighbourhood of the leader is optimal for
  unimodal structures.
- **K30.** [published] **CROP, finite hypothesis classes.** For a finite class $\mathcal F$ of mean
  functions on a finite arm set, CROP (anytime, no forced sampling; definition in [JZ20, Section 3],
  not transcribed) has
  $\mathbb E\,\mathrm{Reg}_n\le c_1\big(P_1\ln n+P_2\ln\ln n+P_3\ln|\mathcal F|+\ln Q_1+K_\psi\Lambda_{\max}\big)$, with
  $P_1$ a constant-factor version of the Graves–Lai constant, and bounded regret when $\Lambda = 0$
  [JZ20, Theorem 1]. — *Source:* [JZ20, Section 4, Theorem 1] (arXiv v2). — *Settles:* constant-factor
  asymptotic optimality without forced sampling, with bounded regret when possible.
- **K31.** [published] **IDS, finite linear bandits.** The asymptotically optimal information-directed
  sampling of [KLVS21, Algorithm 1] has $R_n\le O(d\sqrt n\log n)$ [KLVS21, Theorem 2] and, assuming
  $x^\star\ne 0$, $\lim_n R_n/\log n = c^\star$, the value of the Graves–Lai problem [KLVS21, Theorem 5].
  — *Source:* [KLVS21, Theorems 1, 2, 5] (arXiv v4). — *Settles:* asymptotic and near worst-case
  optimality together for finite linear bandits.

### The distribution of the regret

- **K32.** [published] **Polynomial tails of UCB-type algorithms.** For UCB-V with exploration function
  $\zeta\log t$ and $c\zeta>1$, a unique optimal arm with essential infimum $\underline\mu$ and a second
  best arm $\tilde k$: if $\underline\mu>\mu_{\tilde k}$ the pseudo-regret has exponentially small tails;
  if $\underline\mu<\mu_{\tilde k}$ it has a polynomial tail only [AMS09, Theorem 10]; "an entirely
  analogous result holds for UCB1" [AMS09, footnote 5]. Both terms of the UCB-V bound are
  unavoidable: no algorithm satisfies either of the bounds (40), (41) of [AMS09, Theorem 13] (a
  regret of order $b\log n$ per suboptimal arm, or of order $(\sigma_k^2/\Delta_k)\log n$) uniformly over
  laws on $[0,b]$ (exact displays to be checked: read in a text extraction). — *Source:* [AMS09, Section 1, Theorems 10, 13] (author's version, page numbers
  may differ from the journal). — *Settles:* logarithmic expected regret and exponentially concentrated regret are
  incompatible as soon as the optimal arm can underperform.
- **K33.** [published] **Robustness: anytime versus horizon-dependent.** A policy has *$f$-upper tailed
  regret* if there are $C,\tilde C>0$ such that for every environment with $\Delta\ne 0$ and every
  $n\ge 2$, $P(\hat R_n\ge C\log n/\Delta)\le\tilde C/f(n)$ (similarly for counts, with $\Delta_k^2$)
  [SA11, Definition 1]. Let $f\gg\log^\alpha$ for every $\alpha>0$. If the class contains $\theta,\tilde\theta$
  and an arm $k$ with $\nu_k = \tilde\nu_k$, $k$ optimal in $\theta$ and not in $\tilde\theta$, and
  $P_{\tilde\theta}(\frac{d\nu_\ell}{d\tilde\nu_\ell}(X_{\ell,1})>0)>0$ for every $\ell\ne k$, there is no anytime
  policy with $f$-upper tailed regret [SA11, Theorem 3.3]; in particular none on the set of all
  $K$-tuples of laws on $[0,1]$ [SA11, Corollary 3.4]. On the other hand the horizon policy ucb-h
  (K55) has $n^\beta$-upper tailed regret for every $\beta>0$ [SA11, Theorem 3.5], and the anytime
  ucb1($\rho$) has $\log^{2\rho-1}$-upper tailed regret for $\rho>1/2$ [SA11, Theorem 3.6]; if
  $f(n)\gg n^\alpha$ for every $\alpha>0$, no horizon policy has $f$-upper tailed counts on the set of all
  $K$-tuples of laws on $[0,1]$ [SA11, Theorem 5.1, Corollary 5.2]. — *Source:* [SA11, Definitions 1–3,
  Theorems 3.3, 3.5, 3.6, 5.1, Corollaries 3.4, 5.2] (arXiv:1107.4506v2). — *Settles:* the
  question of [AMS09] (K70): knowing the horizon is necessary for logarithmic regret with
  polynomially small failure probability.
- **K34.** [published] **Optimized algorithms have heavy-tailed regret.** For a one-parameter
  exponential family $P$ and an $\mathcal M_P$-optimized algorithm ($\lim_T\mathbb E N_i(T)/\log T = 1/d_P(\mu_i,\mu^\star)$
  for every instance and suboptimal arm [FG24, Definition 2]): for the $i$-th best arm $r(i)$,
  $\liminf_T\inf_{x\in B_\delta(T)}\log P(N_{r(i)}(T)>x)/\log x\ge-\sum_{j=1}^{i-1}\inf_{z<\mu_{r(i)}}d_P(z,\mu_{r(j)})/d_P(z,\mu_{r(i)})$
  with $B_\delta(T) = [\log^{1+\delta}T,(1-\delta)T]$; if $P$ is discrimination equivalent
  [FG24, Definition 3], $\log P(N_{r(2)}(T)>x)/\log x\to-1$ uniformly for $x\in[T^\delta,(1-\delta)T]$
  (truncated Cauchy tail) [FG24, Theorem 1]; near-equal top means give an exponent close to $-1$ for
  every optimized algorithm [FG24, Corollary 1]. Trade-off: if
  $\limsup_T\log P(N_i(T)>T/K)/f(T)\le-1$ for an increasing $f$ with $\liminf f(t)/\log t\ge 1$ and
  $f(t) = o(t)$, then $P(N_i(T)\ge(1-\delta)f(T)/D_{\inf}(P_i,\mu^\star,\mathcal M))\to 1$ and
  $\liminf_T\mathbb E N_i(T)/f(T)\ge 1/D_{\inf}$ [FG24, Theorem 4]. — *Source:* [FG24, Definitions 1–3,
  Theorem 1, Corollary 1, Theorem 4] (arXiv v8). — *Settles:* the price in tail of first-order
  optimality in exponential families, and a sharp tail–expectation trade-off.

## Negative results and counterexamples

- **K35.** [published] **Optimism and Thompson sampling are not optimal for linear bandits.** Take
  $d = 2$, $\mathcal A = \lbrace e_1,e_2,a_3 = (1-\varepsilon,\gamma\varepsilon)\rbrace$, $\theta = (1,0)$, so $\Delta_{e_2} = 1$,
  $\Delta_{a_3} = \varepsilon$. For $\varepsilon$ small relative to $\gamma$, $c(\mathcal A,\theta) = 2\gamma^2$ (K25), while
  every consistent optimistic algorithm whose confidence sets $\mathcal C_t$ contain $\theta$ for all
  $t\le n$ with probability at least $1-1/n$ and satisfy
  $\mathcal C_t\subseteq\lbrace\tilde\theta:\|\hat\theta_t-\tilde\theta\|^2_{V_t}\le c\log n\rbrace$ has, for $\gamma$
  large compared with $c^2$, $\limsup_n R_n/\log n = \Omega(1/\varepsilon)$ [LS, Section 25.2]; the same
  example with $a_3 = (1-\varepsilon,8\alpha\varepsilon)$, where $\alpha$ is the constant of the confidence
  ellipsoid (the $c$ above) and, for small $\varepsilon$, $c(\mathcal A,\theta) = 128\alpha^2 = 2(8\alpha)^2$,
  and the same heuristic for Thompson
  sampling with a flat Gaussian prior, are in [LS17, Section 8]. The argument is partly informal
  (assumptions on $\mathcal C_t$, "a simple computation"). — *Source:* [LS, Section 25.2, Notes 25.3];
  [LS17, Section 8] (arXiv v1). — *Settles:* optimism can be arbitrarily far from optimal in structured
  classes (F8 formalises it).
- **K36.** [published] **Forced exploration of order $\log\log n$ can be necessary; the optimal
  allocation can be bad in finite time.** Roughly: there is a finite hypothesis class (Gaussian
  noise, $\sigma^2 = 1$, Example 1 of the source, instances $f_1,\dots$) such that an algorithm with
  $\mathbb E_1T_1(n)=O(n^u)$, $u\in[0,1)$ (a hypothesis on the pulls of arm 1 under $f_1$, not on the regret),
  satisfies for all large $n$:
  $\mathbb E_3T_2(n)\vee\mathbb E_3T_3(n)\vee\mathbb E_2T_4(n)\ge\frac6{5r^2\Lambda^2}\ln(1+\frac{(1-u)\ln n}{48})$, so one of
  three pull counts is $\Omega(\ln(1+(1-u)\ln n))$ [JZ20, Appendix D, Theorem 21; informal version:
  Theorem 2]. The
  clairvoyant oracle playing the asymptotically optimal allocation suffers a linear
  worst-case regret over a family of classes, including linear bandits [JZ20, Section 6]. — *Source:*
  [JZ20, Sections 5–6, Appendix D, Theorem 21] (arXiv v2). — *Settles:* forced exploration cannot be $o(\log\log n)$ in general.
- **K37.** [published] **Explore-then-commit loses a factor 2.** For two Gaussian arms with unit
  variance, an ETC strategy is a pair $(\tau,\hat a)$ — $\tau$ an even stopping time, uniform sampling
  until $\tau$, then $\hat a$ forever — and "uniformly efficient on $\mathcal S$" means
  $R^\pi_\mu(T) = o(T^\alpha)$ for all $\alpha>0$, $\mu\in\mathcal S$ [GKL16, Section 2]. Every uniformly
  efficient ETC strategy on $\mathcal H = \mathbb R^2$ has $\liminf_T R(T)/\log T\ge 4/\Delta$
  [GKL16, Theorem 4], and on $\mathcal H_\Delta$ (known gap) $\ge 1/\Delta$ [GKL16, Theorem 3]; the optimal
  constants over all strategies are $2/\Delta$ and $1/(2\Delta)$, and $4/\Delta$ for fixed-design strategies
  on $\mathcal H_\Delta$ [GKL16, Section 2, table]. — *Source:* [GKL16, Section 2, Theorems 3–4] (arXiv
  v2). — *Settles:* separating exploration from exploitation costs a factor 2 even with an adaptive
  stopping time.
- **K38.** [published] **MOSS can be much worse than UCB.** For unit-variance Gaussian rewards,
  $n = k^3$, $\mu_1 = 0$, $\mu_2 = -\sqrt{k/n}$, $\mu_i = -1$ ($i>2$): $R^{\mathrm{UCB}}_n = O(k\log k)$ while
  $R^{\mathrm{MOSS}}_n = \Omega(\sqrt{kn}) = \Omega(k^2)$ for all versions of MOSS [LS, Section 9.2] (claimed;
  "a rigorous proof is quite delicate" and is not given there). — *Source:* [LS, Section 9.2]. —
  *Settles:* minimax optimality does not imply being sub-UCB (a formal proof would be new).
- **K39.** [published] **A conjectured form of the optimal regret is false.** No strategy satisfies
  $R_n(\mu)\le C\sum_{i:\Delta_i>0}(\Delta_i+\frac1{\Delta_i}\log\frac nH)$ for all $\mu$, $n$, $k$, with
  $H := \sum_{i:\Delta_i>0}\Delta_i^{-2}$ (conjecture of Bubeck and Cesa-Bianchi 2012) [L18, Theorem 11].
  — *Source:* [L18, Theorem 11 and proof]. — *Settles:* the finite-time optimal regret is not of the
  best-arm-identification form $\log(n/H)$.
- **K40.** [published] **Thompson sampling with non-informative priors is not optimal for Gaussians
  with unknown variance.** For $K = 2$, $\mu_1>\mu_2$, with arm 2 known exactly and the prior
  $(\sigma_1^2)^{-1-\alpha}$, $\alpha\ge 0$, on arm 1, there is $\xi>0$ independent of $\sigma_2$ with
  $\liminf_T\mathbb E[\mathrm{Regret}(T)]/\log T\ge\xi$; if $\alpha>0$, there are $\xi'>0$, $\eta>0$ with
  $\liminf\mathbb E[\mathrm{Regret}(T)]/T^\eta\ge\xi'$ [HT14, Theorem 2]. The reference ($\alpha = 0$) and
  Jeffreys ($\alpha = 1/2$) priors are covered. — *Source:* [HT14, Theorem 2, Remarks 1–2] (arXiv v1).
  — *Settles:* the asymptotic optimality of Thompson sampling depends on the prior in multi-parameter
  models.
- **K41.** [published] **The Burnetas–Katehakis sufficient condition fails for Gaussians.** The
  sufficient condition (A3) of [BK96] for their index policy BK (K48), in the form of [CHK18,
  Conjecture 1], is false [CHK18, Proposition 6]; this does not show that BK is suboptimal, only that
  the [BK96] technique does not apply [CHK18, Section 1]. — *Source:* [CHK18, Section 1, Proposition 6
  (statement only)] (arXiv v2). — *Settles:* why the CHK modification (K15) was needed.
- **K42.** [published] **Selectivity.** If the class has the Dirac/Bernoulli and product properties
  [SAE13], then for every consistent policy $\tilde A$ and $\rho\in(0,0.4)$, no policy $A$ satisfies
  $\limsup_n\mathbb E[R_n(A)]/\min(\mathbb E[R_n(\tilde A)],\mathbb E[R_n(\mathrm{UCB}(\rho))])\le 1$ for every
  environment [SAE13, Theorem 8]; consequently there is no optimal policy among $\alpha$-consistent
  policies for $\alpha>0.2$, nor among Hannan-consistent ones [SAE13, Section 4]. — *Source:* [SAE13,
  Theorem 8 and following paragraph]. — *Settles:* no policy adapts to the best of two policies.
- **K43.** [published] **Unknown scale.** (i) If a strategy has $\limsup_n R_n/\log n<\infty$ on some
  non-trivial bandit with kurtosis at most $\kappa$, it is not consistent over the union over $\kappa$ of
  these classes [L17, Theorem 7]. (ii) For the class of all sub-Gaussian laws with unknown constant,
  $d_{\inf}(P,\mu^\star,\mathcal M) = 0$, every consistent policy has $\liminf_n R_n/\log n = \infty$, and for
  every $f$ with $f(n)/\log n\to\infty$ some policy has $\limsup_n R_n/f(n) = 0$ [LS, Exercise 16.4]
  (an exercise: statements of the book, proofs left to the reader). — *Source:* [L17, Theorem 7,
  Remark 8]; [LS, Exercise 16.4]. — *Settles:* logarithmic regret needs a known scale-free constraint.

## Algorithms already studied

Notation of the sources: $N_a(t)$ pulls of $a$ before the decision at round $t$, $\hat\mu_a(t)$ the
empirical mean, $\hat\nu_a(t)$ the empirical law, $\log^+ := \max(\log,0)$.

- **K44.** [published] **KL-UCB family.** Generic KL-UCB: play
  $\arg\max_a U_a(t)$, $U_a(t) := \sup\lbrace E(\nu):\nu\in\mathcal D,\ \mathrm{KL}(\Pi_{\mathcal D}(\hat\nu_a(t)),\nu)\le f(t)/N_a(t)\rbrace$
  for a projection $\Pi_{\mathcal D}$ and non-decreasing $f$ [CGMMS13, Algorithm 1]; for an exponential
  family, $U_a(t) = \sup\lbrace\mu: d(\hat\mu_a(t),\mu)\le f(t)/N_a(t)\rbrace$ [CGMMS13, Section 4]. Empirical
  KL-UCB: each arm once, then
  $U_a(t) = \sup\lbrace E(\nu):\nu\in\mathcal M_1(\mathrm{Supp}(\hat\nu_a(t))\cup\lbrace 1\rbrace),\ \mathrm{KL}(\hat\nu_a(t),\nu)\le f(t)/N_a(t)\rbrace$
  [CGMMS13, Algorithm 3]. KL-UCB+ on $[0,1]$:
  $U^{kl}_a(t) = \sup\lbrace\mu\in[0,1]:\mathcal K_{\inf}(\hat\nu_a(t),\mu)\le\frac1{N_a(t)}\ln^+\frac{T}{KN_a(t)}\rbrace$
  [GHMS22, (6)]. kl-UCB++ (horizon $T$): $U_a(t) = \sup\lbrace\mu:\mathrm{kl}(\hat\mu_a(t),\mu)\le g(N_a(t))/N_a(t)\rbrace$ with
  $g(n) = \log^+\big(\frac{T}{Kn}(\log^2_+\frac{T}{Kn}+1)\big)$ [MG17, (2)–(3)]. LMLExplore's `klucbFam` uses
  $f(t) = 1+t\log^2 t$ inside the logarithm [LS, Algorithm 8].
- **K45.** [published] **MOSS and KL-UCB-switch** on $[0,1]$. MOSS index
  $U^m_a(t) = \hat\mu_a(t)+\sqrt{\frac{1}{2N_a(t)}\ln^+\frac{T}{KN_a(t)}}$ [GHMS22, (5)] (LMLExplore's `moss`
  is the sub-Gaussian version of [LS, Algorithm 7]). KL-UCB-switch: $U_a(t) = U^{kl}_a(t)$ if
  $N_a(t)\le f(T,K)$ and $U^m_a(t)$ otherwise, $f(T,K) = (T/K)^{1/5}$ [GHMS22, Section 2.1]. Anytime
  version: with $\varphi(x) = \ln^+(x(1+\ln^2_+x))$,
  $U^{kl\text{-}a}_a(t) = \sup\lbrace\mu:\mathcal K_{\inf}(\hat\nu_a(t),\mu)\le\frac1{N_a(t)}\varphi(\frac{t}{KN_a(t)})\rbrace$,
  $U^{m\text{-}a}_a(t) = \hat\mu_a(t)+\sqrt{\frac1{2N_a(t)}\varphi(\frac{t}{KN_a(t)})}$, switch at $f(t,K) = (t/K)^{1/5}$
  [GHMS22, (9)–(13)].
- **K46.** [published] **IMED and DMED.** IMED: pull each arm once, then pull an arm minimizing
  $I_i(n) := T_i(n)D_{\inf}(\hat F_i(n),\hat\mu^\star(n);\mathcal A)+\log T_i(n)$, ties arbitrary, where
  $\hat\mu^\star(n) := \max_i\hat\mu_i(n)$ [HT15, Algorithm 1]. DMED keeps the list of arms with
  $T_i(n)D_{\inf}(\hat F_i(n),\hat\mu^\star(n);\mathcal A_0)+\log T_i(n)\le\log n$ and pulls them in some order
  [HT15, (3)]. $D_{\inf}$ is computed by the one-dimensional dual of K11.
- **K47.** [published] **Thompson sampling.** Bernoulli: prior Beta(1,1) per arm; at each round sample
  $\theta_i(t)\sim\mathrm{Beta}(S_i+1,F_i+1)$ ($S_i, F_i$ successes and failures) and play
  $\arg\max_i\theta_i(t)$ [AG13, Algorithm 1]. Gaussian with unknown variance, parameter $\alpha\in\mathbb R$:
  pull each arm $n_0 = \max\lbrace 2,3-\lceil 2\alpha\rceil\rbrace$ times, then sample $\tilde\mu_i(t)$ from the posterior
  of $\mu_i$ under the prior $\pi(\mu_i,\sigma_i^2)\propto(\sigma_i^2)^{-1-\alpha}$ and pull $\arg\max_i\tilde\mu_i(t)$
  [HT14, Algorithm 1]; the marginal posterior is a Student law:
  $\sqrt{n(n+2\alpha-1)/S_{i,n}}\,(\mu_i-\bar x_{i,n})$ has the $t$ law with $n+2\alpha-1$ degrees of
  freedom [HT14, (5)], with $\hat\theta_{i,n} = (\bar x_{i,n},S_{i,n})$ the statistics of the source
  ($S_{i,n}$ not transcribed here).
- **K48.** [published] **Index policies for Gaussians with unknown variance.** With
  $\bar X^i_k$ the mean and $S_i^2(k) = \frac1k\sum_{t\le k}(X^i_t-\bar X^i_k)^2$: BK samples each bandit twice,
  then $\arg\max_i\bar X^i_{T_i(n)}+S_i(T_i(n))\sqrt{n^{2/T_i(n)}-1}$ [CHK18, (9)]; CHK samples each
  bandit three times, then $\arg\max_i\bar X^i_{T_i(n)}+S_i(T_i(n))\sqrt{n^{2/(T_i(n)-2)}-1}$ [CHK18, (11)].
- **K49.** [published] **Non-parametric Thompson sampling** on $[0,1]$: for an arm with observed rewards
  $r_1,\dots,r_n$, draw $L\sim\mathrm{Dir}(1,\dots,1)$ ($n+1$ components) and use the weighted average of
  $(1,r_1,\dots,r_n)$ with weights $L$; play the arm with the largest value; the point 1 in the support
  creates the exploration [RH20, Section 3; equivalent compressed form, Algorithm 3]. Multinomial TS:
  Dirichlet posteriors on $\lbrace 0,\frac1M,\dots,1\rbrace$, with randomized rounding for general laws
  [RH20, Remark 1, Lemma 6] (not transcribed).
- **K50.** [published] **KLinf-UCB** on $\mathcal L_B$: one sample per arm; then repeatedly compute
  $U_a(n) = \sup\lbrace x: N_a(n)\,\mathrm{KL}_{\inf}(\hat\eta_a(n),x)\le g_a(n)\rbrace$ for every arm, pick
  $A_n = \arg\max_a U_a(n)$, and pull $A_n$ for a batch of $B_j = \max\lbrace 1,\tilde\varepsilon N_{A_n}(n)\rbrace$ rounds
  (integer rounding as in the source) [AJK21, Algorithm 1]; equivalently
  $U_a(n) = \max\lbrace E(\kappa):\kappa\in\mathcal L,\ N_a(n)\mathrm{KL}(\hat\eta_a(n),\kappa)\le g_a(n)\rbrace$ [AJK21, (5)].
- **K51.** [published] **ADA-UCB** (horizon $n$): each arm once, then
  $\arg\max_i\gamma_i(t)$ with $\gamma_i(t) = \hat\mu_i(t-1)+\sqrt{\frac{2}{T_i(t-1)}\overline{\log}\big(\frac{n}{H_i(t-1)}\big)}$,
  $H_i(t) = T_i(t)K_i(t)$, $K_i(t) = \sum_{j=1}^k\min\lbrace 1,\sqrt{T_j(t)/T_i(t)}\rbrace$, $\overline{\log}$ as in K22
  [L18, Section 2]. It is not an index strategy in the strict sense: $\gamma_i$ depends on the other
  arms' counts.
- **K52.** [published] **MOTS and MOTS-J** (horizon $T$): each arm once; at round $t$, for each arm let
  $\tau_i(t) = \hat\mu_i(t)+\sqrt{\frac{\alpha}{T_i(t)}\log^+\frac{T}{KT_i(t)}}$, sample
  $\tilde\theta_i(t)\sim\mathcal N(\hat\mu_i(t),1/(\rho T_i(t)))$ (MOTS) or from the density
  $J(x)\propto|x-\hat\mu_i(t)|\exp(-\frac{T_i(t)}{2}(x-\hat\mu_i(t))^2)$ (MOTS-J), set
  $\theta_i(t) = \min\lbrace\tilde\theta_i(t),\tau_i(t)\rbrace$ and play $\arg\max_i\theta_i(t)$ [JXSXG21, (2)–(4), (8),
  Algorithm 2].
- **K53.** [published] **OSSB$(\varepsilon,\gamma)$**: at round $t$, compute the solution
  $(c(x,m(t)))_x$ of the Graves–Lai problem at the empirical means $m(t)$; if
  $N(x,t)\ge c(x,m(t))(1+\gamma)\ln t$ for every $x$, play the empirical best arm (exploitation); otherwise
  increment a counter $s(t)$, let $\underline X(t)$ be the least played arm and $\bar X(t)$ the arm minimizing
  $N(x,t)/c(x,m(t))$, and play $\underline X(t)$ if $N(\underline X(t),t)\le\varepsilon s(t)$ (estimation), else $\bar X(t)$
  (exploration) [CMP17, Algorithm 1].
- **K54.** [published] **OSUB** (graph $G$, maximal degree $\gamma$): with $L(n)$ the empirical leader and
  $l_k(n)$ the number of rounds $k$ has been leader, play $L(n)$ if $(l_{L(n)}(n)-1)/(\gamma+1)\in\mathbb N$,
  otherwise the arm of the neighbourhood $N(L(n))$ maximizing
  $b_k(n) = F(\hat\mu_k(n),t_k(n),l_{L(n)}(n))$, where
  $F(p,s,n) = \sup\lbrace q\ge p: sI(p,q)\le\log n+c\log\log n\rbrace$ ($I$ the Bernoulli divergence)
  [CP14, Section 4.2].
- **K55.** [published] **UCB1, ucb-h, ETC.** UCB1: each arm once, then
  $\arg\max_k\hat X_{k,T_k(t-1)}+\sqrt{2\log t/T_k(t-1)}$ [SA11, (2)]; UCB($\rho$) replaces $2\log t$ by
  $\rho\log t$ [SA11, Section 2]. ucb-h (horizon $n$): $\arg\max_k\hat X_{k,T_k(t-1)}+\sqrt{2\log n/T_k(t-1)}$
  [SA11, Section 3]. ETC (two arms): sample alternately until an even stopping time $\tau$, then play
  $\hat a$ [GKL16, Section 2].
- **K56.** [published] **Structured algorithms not transcribed here** (definitions in the sources):
  Algorithm 1 of [LS17] (K27); the saddle-point algorithms of [DSK20, Section 2] (K28); CROP
  [JZ20, Section 3] (K30); IDS [KLVS21, (3) and Algorithm 1] (K31); Robust-UCB [BCL13, Section 2]
  (K18); the kurtosis algorithm [L17, Section 2] (K19). A paper using one of them transcribes it from
  the source and records what it read.

## Sections G–L of the roadmap (added 2026-12-01)

Written on 2026-12-01 by six agents (Claude Opus 5.5), one per section G–L of [ROADMAP.md](ROADMAP.md),
from the published literature only, each result read in its source as recorded in [SOURCES.md](SOURCES.md)
(section "Works read for sections G–L"). **Not yet reviewed by the owner.** Parts that could not be read
reliably are marked "(to be checked)"; a remark of the reviewing agent that is not in a source says so.
Keys not yet in `literature/bibliography.json` are listed in SOURCES.md with their full reference.

### G. Structured bandits with infinitely many arms, generalized linear, kernel and Lipschitz bandits

#### Linear bandits on infinite (continuous) action sets

- **K72.** [published] **Polytopes versus curved action sets: the gap decides between polylog and
  $\sqrt T$.** Stochastic linear bandits with a compact decision set $D\subset\mathbb R^n$ and bounded or
  sub-Gaussian noise. Let $E$ be the set of extremal points of $D$ and
  $\Delta := \inf_{x\in E^-}(\text{gap of }x)$ the gap between the best and the second-best extremal
  point ($\Delta>0$ for a polytope or a finite set, $\Delta = 0$ for a ball) [DHK08, Section 3.2].
  If $\Delta>0$, ConfidenceBall$_2$ has regret $O(n^2\Delta^{-1}\log^3T)$ with high probability for
  all large $T$, ConfidenceBall$_1$ (playing extremal points only) $O(n^3\Delta^{-1}\log^3T)$
  [DHK08, Theorem 1]; OFUL improves this to
  $O\big(\frac1\Delta(\log^2n+d\log n+d^2\log\log n)\big)$, $\Delta=\inf_n\bar\Delta_n$, with probability $\ge1-\delta$,
  $\bar\Delta_n$ the smallest gap up to round $n$ (the authors' reading of their display, in which $d$ multiplies
  $\log(1/\bar\Delta_n^2)$ and $\log(d\log n)$, not $\log n$) [AYPS11, Section 5.2, Theorem 5]. If
  $\Delta = 0$ no polylogarithmic problem-dependent bound is possible in general: on
  $D_n = (S^1)^{n/2}$ (product of circles) with $\theta$ uniform on $D_n/n$ and $\pm1$ rewards, every
  algorithm has Bayesian regret $\ge \frac1{10}n\sqrt T$ for every $T$ [DHK08, Section 3.3, Theorem 3].
  — *Source:* [DHK08, Sections 3.2–3.3, Theorems 1, 3]; [AYPS11, Section 5.2, Theorem 5]. —
  *Settles:* the order in $T$ of the problem-dependent regret on polytopes ($\log T$ up to powers)
  versus curved sets ($\sqrt T$), not the constants.
- **K73.** [published] **Unit sphere and strongly convex action sets: $\Theta(r\sqrt T)$, and a
  phase-based policy.** Arms on the unit sphere $U_r\subset\mathbb R^r$, $r\ge2$, standard normal noise:
  if $Z\sim\mathcal N(0,I_r/r)$, every policy has Bayes risk $\ge 0.006\,r\sqrt T$ for $T\ge r^2$, hence
  for every policy and $T\ge r^2$ some $z$ has regret $\ge 0.006\,r\sqrt T$ [RT10, Theorem 2.1] (a
  Bayesian/minimax bound, not a bound at each fixed $z$). For compact sets with the SBAR($J$)
  property (equivalently strongly convex: intersections of balls of radius $J$; the ball and
  ellipsoids qualify), the explore-then-greedy phase policy PEGE has
  $\mathrm{Regret}(z,T)\le a_1(\|z\|+1/\|z\|)\,r\sqrt T$ for every $z\ne0$ and $T\ge r$, $a_1$ depending on
  the noise and $J$ only [RT10, Section 3, Theorem 3.1]; for general compact sets an
  uncertainty-ellipsoid policy has regret $O(r\sqrt T\log^{3/2}T)$ [RT10, Theorem 4.1]. — *Source:*
  [RT10, Abstract, Theorems 2.1, 3.1, 4.1] (arXiv v2). — *Settles:* the $\sqrt T$ order on
  curved sets for every fixed $z$ (upper bound) and in the worst case (lower bound).
- **K74.** [published] **Ellipsoids: locally asymptotically minimax regret, a non-optimistic
  algorithm.** Action set the ellipsoid $\lbrace x : \|x-c\|_{A^{-1}}\le1\rbrace$, $\sigma^2$-sub-Gaussian
  noise, horizon known. Lower bound: for every algorithm, $B>0$, $T\ge1$ and every $\theta$ with
  $\|\theta\|_A = B$, some $\theta'$ with $\|\theta'\|_A = B$ in a neighbourhood of $\theta$ shrinking
  with $T$ has $R_T(\theta')\ge\min(\sigma d\sqrt T/16,\ BT/4)$ [ZHC25, Theorem 2.1] (constants
  as read in a text extraction, to be checked). Upper bound: the explore-explore-then-commit
  algorithm E2TC (a sequential estimate of $\theta$, then ETC informed by it; time
  $O(dT+d^2\log(T/d)+d^3)$, memory $O(d^2)$) has, on a centred ellipsoid,
  $R_T(\theta) = O\big(\min(\sigma d\sqrt T+d\|\theta\|_A,\ \|\theta\|_A T)\big)$ for every $\theta$ and $T$
  [ZHC25, Theorem 3.1, Corollary 3.1], with a leading term $6\sigma d\sqrt T$ in Theorem 3.1
  (display to be checked); extension to non-centred ellipsoids [ZHC25, Theorem 3.2]. Open
  (authors): whether the structure of E2TC adapts to other structured problems [ZHC25, Section 5].
  — *Source:* [ZHC25, Sections 1.2, 2, 3, 5, Theorems 2.1, 3.1, 3.2, Corollary 3.1] (arXiv v2,
  6 Nov 2026, which fixes the parametrization of the alternatives in the COLT 2025 version). —
  *Settles:* the problem-dependent (local minimax) order on ellipsoids, up to a universal constant
  (ratio of the explicit constants about $96$ as read); not the exact constant.
- **K75.** [published] **Curved action sets force $\sqrt n$ exploration.** If the action set is a
  $C^2$ level surface whose Hessian is constant and positive definite near the unique optimal action
  for $\theta$ (LCH surface, e.g. any ellipsoid), every algorithm with expected regret $O(\sqrt n)$
  (polylogarithmic factors ignored; the uniformity over instances of this assumption is not
  explicit in the statement read) has $\lambda_{\min}(\mathbb E\sum_{s\le n}A_sA_s^\top)\ge\gamma\sqrt n$ for
  all $n\ge n_0$ [BGCG23, Definition 2.1, Theorem 2.2]; for a positive definite but non-constant
  Hessian, growth $n^s$ for some $s\in(0,1/2]$ [BGCG23, Definition 3.1, Theorem 3.3]. Contrast with
  $\liminf_n\lambda_{\min}(\bar G_n)/\log n>0$ for finite action sets (K25). — *Source:* [BGCG23,
  Abstract, Sections 2–3, Theorems 2.2, 3.3] (arXiv v3). — *Settles:* on curved sets the
  information collected is polynomial, so no Graves–Lai-type $\log T$ theory applies.

#### Finite-time instance optimality, generalized linear and kernel bandits

- **K76.** [published] **Finite-time Graves–Lai optimality for general classes, including linear
  and generalized linear bandits.** For a model class with Graves–Lai coefficient
  $\mathrm{glc}(\mathcal M,M)$ (the constant $C(\nu;\mathcal E)$ of the conventions) and regularity
  assumptions (smooth KL, sub-Gaussian log-likelihood ratios, parametric covering numbers, a minimum
  gap bounded below over the class: [WF23, Assumptions 2.1–2.4]), AE$^2$ has, for all $\varepsilon>0$
  and $T$, $\mathbb E[\mathrm{Reg}(T)]\le(1+\varepsilon)\,\mathrm{glc}\log T+O_+(\cdot)\log^{1/2}T$, the lower-order
  term governed by the Allocation-Estimation Coefficient [WF23, Theorem 1.1, informal version of
  Theorem 2.1]; with $\varepsilon = 1/\log^aT$ the leading constant is exact [WF23, Remark 1.2].
  Linear bandits ($\mathcal N(\langle\theta,x\rangle,1)$, arms in the unit ball) and GLMs
  ($\mathcal N(g(\langle\theta,x\rangle),1)$, $g$ increasing, Lipschitz, $\dot g\in[g_{\min},g_{\max}]$):
  $\mathbb E[\mathrm{Reg}(T)]\le(1+\varepsilon)g^\star\log T+\mathrm{poly}(d,1/\varepsilon,1/\Delta_{\min},n_\star,\log\log T)\log^{6/7}T$,
  with an extra $\mathrm{poly}(g_{\max}/g_{\min})$ for GLMs [WF23, Section 2.6, Propositions 2.4, 2.6,
  Corollaries 2.3, 2.4] ("first result to obtain finite-time instance-optimality for generalized
  linear models with lower-order terms polynomial in problem parameters"). Lower bound: unless
  $\log T$ exceeds an AEC restricted to models indistinguishable on the optimal decision, no
  algorithm is both within a factor 2 of Graves–Lai on every instance and learns an
  $\varepsilon$-optimal allocation [WF23, Theorem 1.3, informal version of Theorem 3.2; formal version
  not read]. — *Source:* [WF23, Sections 1–2, Theorems 1.1–1.3, Remarks 1.2, 2.2, Propositions
  2.4, 2.6, Corollaries 2.3, 2.4] (arXiv v1 = COLT 2023). — *Settles:* first-order optimality with
  finite-time lower-order terms for linear and GLM classes with a positive minimum gap; the
  lower-order term is a power of $\log T$, not a second-order constant.
- **K77.** [published] **Logistic bandits: the first-order term is $d\sqrt{T/\kappa_\star}$ on the
  ball.** Logistic rewards $\mathrm{Bernoulli}(\mu(x^\top\theta_\star))$; $\kappa_\star(\theta_\star) := 1/\dot\mu(x_\star^\top\theta_\star)$.
  OFULog's regret splits into a permanent term $\tilde O(d\sqrt{T/\kappa_\star})$ and a transitory term at
  most $d^2\kappa$ in the worst case, smaller when "detrimental arms" are discarded
  [AFC21, Theorem 1, Section 4]. On the unit ball the source prints
  $\mathrm{Regret}(T)\lesssim_Td\sqrt{T/\kappa_{\mathcal X}}+d^2$ w.h.p. [AFC21, Theorem 3], but its stated proof (Theorem 1
  with Proposition 2, (3)) gives $d\sqrt{T/\kappa_\star}+d^3$: **the printed Theorem 3 does not match its own
  proof**; use Theorem 1 with (3), not the display of Theorem 3. Local lower bound on the unit sphere: for every
  $\theta_\star$ and $T\ge d^2\kappa_\star(\theta_\star)$, the minimax regret over a neighbourhood of
  $\theta_\star$ of radius $\varepsilon_T\to0$ is $\Omega(d\sqrt{T/\kappa_\star(\theta_\star)})$ [AFC21, Theorem 2;
  Appendix D, Corollary 2]. Open (authors): "to the best of our knowledge there exist no
  instance-dependent lower-bounds for LogB"; whether the second-order term in $\kappa$ can be improved;
  an efficient fully online algorithm with the same guarantee [AFC21, Sections 1, 2, 6]. —
  *Source:* [AFC21, Sections 1–4, 6, Theorems 1–3, Appendix D] (arXiv v2 = AISTATS 2021). —
  *Settles:* the order and the link-function factor $\kappa_\star^{-1/2}$ of the regret on the ball,
  up to constants and logarithms.
- **K78.** [published] **Kernel bandits: instance-dependent lower bound for $a_0$-consistent
  algorithms.** $f$ in the RKHS ball $H_K(M)$ on $[0,1]^d$, Gaussian noise. An algorithm is
  $a_0$-consistent over $\mathcal F$ if $\mathbb E R_n(A,f)/n^a\to0$ for all $a>a_0$, $f\in\mathcal F$
  [SJ22, Definition 2] (GP-UCB, GP-TS, SupKernelUCB are, for Matérn kernels, with explicit $a_0$:
  [SJ22, Remark 1]). For $\|f\|_K = (1-\epsilon)M$ and $a>a_0$, $\mathbb E R_n(A,f)\ge c\,C_f(n^{-(1-a)})$
  for large $n$, with $C_f$ a sum over the annuli $\lbrace 2^k\epsilon_n\le f^\star-f<2^{k+1}\epsilon_n\rbrace$ of
  packing numbers divided by $2^{k+2}\epsilon_n$ [SJ22, Definition 3, Theorem 1, Corollary 1]. An
  algorithm (tree of partitions with GP posteriors) is $a_0$-consistent with the minimax exponent
  $a_0 = (\nu+d)/(2\nu+d)$ and has $\mathbb E R_n = \tilde O(\tilde C_f(\cdot))$ with a different
  ("upper") complexity [SJ22, Definition 8, Theorem 2]. Open (authors): an algorithm both minimax
  near-optimal and instance-optimal ($\tilde O(C_f(n^{-(1-a)}))$) for Matérn kernels; tight
  time- and $\mathcal X$-uniform confidence intervals would help [SJ22, Section 6]. The same
  technique gives a lower bound for Lipschitz bandits [SJ22, Proposition 5]. — *Source:* [SJ22,
  Abstract, Sections 3–4, 6, Definitions 2, 3, 8, Theorems 1, 2, Corollary 1] (arXiv v1 = ICML
  2022). — *Settles:* the polynomial instance-dependent regret of kernel bandits is governed by
  packing numbers of near-optimal annuli, up to polylogarithmic factors and the gap between
  $C_f$ and $\tilde C_f$.
- **K79.** [published] **Adaptive designs cost a $\log\det$ factor; no LIL beyond dimension one;
  a concentration theorem of LS17 is wrong.** In continuous time ($dy_t = \langle x_t,\theta\rangle dt+dB_t$,
  covariates adapted, known prior), the optimal risk of estimating $\langle\theta,v\rangle$ normalised by
  $\|v\|^2_{D_n^{-1}}$ is computed exactly for a constructed instance and grows with a Bregman
  divergence term [L23, Theorem 1] (display to be checked); for the ridge estimator it is at least
  of order $\mathrm{Breg}(H_0,H_n)$ [L23, Theorems 3–4, Corollary 5], so the self-normalised bound
  of [AYPS11] "cannot be improved in general", which resolves the continuous-time version of the
  COLT 2021 open problem of Vakili et al. on kernel confidence intervals [L23, Abstract,
  Section 5]; the discrete-time analogue is supported by experiments only [L23, Abstract].
  Consequences stated by the author: "a law-of-the-iterated logarithm result is not possible except
  in dimension one"; this contradicts [LS17, Theorem 8], "which has a mistake in the covering
  argument"; the main theorem of LS17 "is still correct with some adjustments, or by using a
  different analysis and algorithm"; the same problem affects the concentration result of Tirinzoni
  et al. (2020) [L23, Section 1]. — *Source:* [L23, Abstract, Section 1, Theorems 1, 3, 4,
  Corollary 5, Section 5] (COLT 2023, PMLR 195). — *Settles:* adaptive linear and kernel
  regression cannot use dimension-free LIL-type confidence widths; any second-order analysis of
  linear bandits must not rely on [LS17, Theorem 8] (K27 rests on LS17).

#### Lipschitz, continuum-armed and $\mathcal X$-armed bandits

- **K80.** [published] **Lipschitz bandits on metric spaces: tractability dichotomies.** Arms a
  metric space $(X,D)$, payoffs in $[0,1]$ sampled i.i.d., mean $\mu$ 1-Lipschitz. The problem is
  *$f(t)$-tractable* if some algorithm has $R(t)\le C_I f(t)$ for every instance $I$ ($C_I$
  instance-dependent) [KSU19, Section 1, Table 1]. Either it is $f(t)$-tractable for every
  $f\in\omega(\log t)$, or it is not $g(t)$-tractable for any $g\in o(\sqrt t)$; the former holds iff the
  metric completion of $(X,D)$ is compact and countable [KSU19, Theorem 1.6]; on **any infinite**
  metric space the problem is not $\log t$-tractable [KSU19, Theorem 1.7]; it is $f(t)$-tractable for
  some $f\in o(t)$ iff the completion is compact [KSU19, Theorem 1.8]. The zooming algorithm has
  regret $\tilde O(t^{(d+1)/(d+2)})$ at every $t$, $d$ the zooming dimension of the instance
  [KSU19, Theorem 1.3]; per-metric optimal exponents are given by the max-min-covering dimension
  [KSU19, Theorem 1.5, Table 1]. — *Source:* [KSU19, Abstract, Section 1 (Table 1, Theorems
  1.3, 1.5–1.8), Section 9] (arXiv v4, merged journal version of the STOC 2008 and SODA 2010
  papers). — *Settles:* no Graves–Lai-type $C\log T$ bound can hold for every instance on an
  infinite metric space, and $\sqrt t$ is a barrier on uncountable compact ones.
- **K81.** [published] **HOO: regret governed by the near-optimality dimension.** Arms a measurable
  space with a dissimilarity $\ell$, mean payoff weakly Lipschitz around its maxima [BMSS11,
  Assumptions A1–A2]. With $d$ the $4\nu_1/\nu_2$-near-optimality dimension (growth rate of packing
  numbers of $\varepsilon$-optimal sets [BMSS11, Definition 5]), HOO has, for every $d'>d$,
  $\mathbb E R_n\le\gamma\,n^{(d'+1)/(d'+2)}(\ln n)^{1/(d'+2)}$ for all $n\ge1$, $\gamma$ instance-dependent
  [BMSS11, Theorem 6]; uniformly over environments on a space of packing dimension $D$ the same
  rate holds with $D'>D$ [BMSS11, Theorem 12] and is optimal up to a logarithm: on a metric space
  with packing numbers $\ge c\varepsilon^{-D}$, every strategy has $\sup\mathbb E R_n\ge\gamma(c,D)n^{(D+1)/(D+2)}$
  for $n\ge N(c,D)$ [BMSS11, Theorem 13]. — *Source:* [BMSS11, Abstract, Section 4, Definition 5,
  Theorems 6, 12, 13] (arXiv v2 = JMLR 2011). — *Settles:* the problem-dependent exponent (not
  the constant) of continuum-armed regret for HOO-type algorithms.
- **K82.** [published] **Finite Lipschitz bandits: the Graves–Lai constant and OSLB.** Arms
  $x_1<\dots<x_K$ in $[0,1]$, Bernoulli rewards, means $L$-Lipschitz in $x$, $L$ known. For uniformly
  good algorithms, $\liminf_T R(T)/\log T\ge C(\theta)$, the value of
  $\min_{c\ge0}\sum_{k\in K^-}c_k(\theta^\star-\theta_k)$ s.t. $\sum_ic_iI(\theta_i,\lambda^k_i)\ge1$ for every
  suboptimal $k$, with the most confusing vector $\lambda^k_i = \max\lbrace\theta_i,\theta^\star-L|x_k-x_i|\rbrace$
  [MCP14, Theorem 1, (2)–(4)]. Under uniqueness of the LP solution (Assumption 1, dense set of
  instances), OSLB($\varepsilon$) has, for all $T\ge1$,
  $R(T)\le C^\delta(\theta)(1+\varepsilon)\log T+C_1\log\log T+K^3\varepsilon^{-1}\delta^{-2}+3K\delta^{-2}$ with
  $C^\delta(\theta)\to C(\theta)$ as $\delta\to0^+$ [MCP14, Theorem 3], hence
  asymptotic optimality up to $(1+\varepsilon)$ for every $\varepsilon$. The authors state that the lower
  bound "is only valid for bandits with a finite set of arms, and cannot easily be generalized to
  problems with continuous sets of arms"; for $[0,1]$ they only discretize (experiments)
  [MCP14, Sections 3, 7]. — *Source:* [MCP14, Sections 2–5, 7, Theorems 1, 3, Assumption 1]
  (arXiv v1, COLT 2014 format). — *Settles:* first-order optimality for finite Lipschitz bandits;
  the second-order term ($\log\log T$ coefficient) is not determined.
- **K83.** [published] **Lipschitz bandits on $[0,1]^d$: regret as an integral over level sets.**
  $f$ $L$-Lipschitz on $X\subset[0,1]^d$, 1-sub-Gaussian noise, a volume regularity assumption on
  near-optimal sets (Assumption 3). The algorithm of [PP26, Algorithms 1–2] (confidence $\delta = T^{-3}$)
  has $R_T\le C_R\log T\int_{X\setminus X^\star}\max(\Delta(x),2^{-k_T})^{-(d+1)}dx$, with $k_T$ defined
  by a sampling-budget relation [PP26, Theorem 1]; every $a_0$-consistent algorithm (in the sense
  of K78) with $a_0 = (d+1)/(d+2)$ has $\mathbb E R_T\ge c\int_{X\setminus X_{2^{-k_T}}}\Delta(x)^{-(d+1)}dx$,
  $k_T = \log_2T/(d+2)$ [PP26, Lemma 2], matching the outer integral up to logarithmic factors.
  Corollary: $R_T = \tilde O(T^{(d_z+1)/(\max(d_z,d^\star)+2)})$, $d^\star$ the dimension of the set of
  maximizers, improving zooming bounds when $d^\star>0$ [PP26, Corollary 1]. If (one-sided
  Lipschitz) the gap $\Delta^\star$ of suboptimal points is positive, a finite cover at scale
  $\Delta^\star/(4L)$ contains an optimal point and the problem reduces to a finite-armed one with
  regret $O(M_+(X,\Delta^\star/4L)\log T/\Delta^\star)$ [PP26, Theorem 3]. Open (authors): the same bounds
  for zooming and tree-based algorithms; extensions to non-stationary, convex or unimodal
  continuous settings [PP26, Section 4]. — *Source:* [PP26, Abstract, Sections 1–2.5, 4,
  Theorems 1, 3, Lemma 2, Corollary 1, Appendix F] (arXiv v2, 23 Oct 2026, preprint). —
  *Settles:* the instance-dependent regret of continuum Lipschitz bandits up to logarithmic factors
  and constants (outer term only); not the constant.

#### Open problems stated by the authors (sources above)

- **K84.** [published] Open problems of section G as stated: (a) instance-dependent lower bounds
  for logistic bandits; improving the $\kappa$-dependent second-order term [AFC21, Sections 1–2]
  (K77); (b) an algorithm both minimax near-optimal and instance-optimal for Matérn kernel bandits
  [SJ22, Section 6] (K78); (c) adapting E2TC to other structured problems [ZHC25, Section 5]
  (K74); (d) structures subsuming Lipschitz and linear bandits [KSU19, Section 9] (K80);
  (e) the discrete-time version of the adaptive-regression lower bound, conjectured from
  experiments [L23, Abstract] (K79); (f) the bounds of K83 for zooming and tree-based algorithms
  [PP26, Section 4]. — *Source:* [AFC21, Sections 1–2, 6]; [SJ22, Section 6]; [ZHC25, Section 5];
  [KSU19, Section 9]; [L23, Abstract]; [PP26, Section 4]. — *Settles:* nothing; open as far as read
  (2026-12-01), later work may answer them: search before writing (D21–D23).

### H. Contextual bandits with stochastic contexts

#### Finite context sets, linear rewards: the first-order constant

- **K85.** [published] **Asymptotic lower bound, linear contextual bandits with finitely many
  i.i.d. contexts.** Setting: $M$ contexts; context $m$ has a known action set
  $\mathcal A_m\subset\mathbb R^d$ with $|\mathcal A_m| = K$, spanning $\mathbb R^d$, $\|x\|_2\le 1$;
  contexts $c_t$ i.i.d. from an unknown law $p$ on $[M]$ with $p(m)>0$ for all $m$; reward
  $Y_t = \langle X_t,\theta\rangle+\eta_t$ with standard Gaussian noise (the source says the
  Gaussian assumption is necessary for the lower bound); regret against the best action of each
  context, $R(n) = \mathbb E\sum_{t\le n}\langle x^\star_{c_t},\theta\rangle - \mathbb E\sum_t Y_t$.
  A policy is consistent if $R(n) = o(n^p)$ for all $p>0$, all $\theta\in\mathbb R^d$ **and all
  context laws** [HLS20, Definition 3.1]. If $x^\star_m$ is unique in every context and the policy
  is consistent, then $\bar G_n = \mathbb E\sum_{t\le n}X_tX_t^\top$ is eventually invertible and
  $\limsup_n\log(n)\,\|x - x^\star_m\|^2_{\bar G_n^{-1}}\le(\Delta^m_x)^2/2$ for every context $m$ and
  $x\in\mathcal A_m$ [HLS20, Lemma 3.2], hence
  $\liminf_n R(n)/\log n\ge C(\theta,\mathcal A_1,\dots,\mathcal A_M)$, the value of
  $\inf_{\alpha_{x,m}\in[0,\infty]}\sum_{m}\sum_{x\in\mathcal A_m}\alpha_{x,m}\Delta^m_x$ subject to
  $\|x\|^2_{(\sum_m\sum_{x\in\mathcal A_m}\alpha_{x,m}xx^\top)^{-1}}\le(\Delta^m_x)^2/2$ for every
  context $m$ and suboptimal $x\in\mathcal A_m$ (convention $\infty\cdot 0 = 0$) [HLS20, Theorem 3.3,
  (3.5)–(3.6); proof "omitted", said to follow [LS17, Corollary 2]]. **The constant does not depend
  on $p$**: a context of probability tending to $0$ still counts fully, which the authors call a
  discontinuity of the hardness in $p$ and a sign that the asymptotics are not representative in
  finite time [HLS20, Section 3, after Remark 3.6]. For $M = 1$ and $\mathcal A_1 = \lbrace e_1,\dots,e_d\rbrace$
  it reduces to $\sum_{x:\Delta_x>0}2/\Delta_x$ (Lai–Robbins) [HLS20, Example 3.7]. The same bound
  in the general form $\liminf_n\mathbb E R_n/\log n\ge v^\star(\theta^\star)$, $v^\star$ the value of
  $\inf_{\eta\ge 0}\sum_{x,a}\eta(x,a)\Delta_{\theta^\star}(x,a)$ s.t.
  $\inf_{\theta'\in\Theta_{\mathrm{alt}}}\sum_{x,a}\eta(x,a)d_{x,a}(\theta^\star,\theta')\ge 1$,
  $\Theta_{\mathrm{alt}} = \lbrace\theta':\exists x,\ a^\star_{\theta'}(x)\ne a^\star_{\theta^\star}(x)\rbrace$,
  for features $\phi(x,a)$, finite $\mathcal X$ and $\mathcal A$, compact $\Theta$, $\rho(x)\ge\rho_{\min}>0$,
  is [TPRL20, Proposition 1, Assumption 1] (attributed to [CMP17] and others; no proof read). —
  *Source:* [HLS20, Section 2, Definition 3.1, Lemma 3.2, Theorem 3.3, Remarks 3.4–3.6, Example 3.7];
  [TPRL20, Section 3, Proposition 1]. — *Settles:* the first-order constant for finitely many
  contexts, linear structure, Gaussian noise; it is a Graves–Lai constant (K25) and ignores $p$.
- **K86.** [published] **OAM attains K85 without knowing $p$.** Optimal Allocation Matching
  (horizon-dependent through $f_n = f_{n,1/n}$, $f_{n,\delta} = 2(1+1/\log n)\log(1/\delta)+cd\log(d\log n)$):
  $d$ spanning initial pulls; then least squares $\hat\theta_t$, estimated gaps, and the allocation
  $T(\hat\theta)$ solving $\min\sum_{m,x}T_{x,m}\Delta^m_x$ s.t. $\|x\|^2_{H_T^{-1}}\le\Delta_x^2/f_n$;
  exploit (greedy) if $\|x\|^2_{G_{t-1}^{-1}}\le\max\lbrace\hat\Delta_{\min}^2/f_n,(\hat\Delta^{c_t}_x)^2/f_n\rbrace$
  for all $x\in\mathcal A_{c_t}$; otherwise explore by tracking $T(\hat\theta)$ with forced exploration
  at rate $\varepsilon_t s(t)$, or play LinUCB when no arm is under-sampled ("wasted" rounds)
  [HLS20, Section 4.1, Algorithm 1]. If $T_{x,m}(\theta)$ is uniquely defined (uniqueness implies
  continuity, [HLS20, Remark 4.4, Lemma C.5]) then OAM with $\varepsilon_t = 1/\log\log t$ satisfies
  $\limsup_n R(n)/\log n\le C(\theta,\mathcal A_1,\dots,\mathcal A_M)$ [HLS20, Theorem 4.3]; the law
  $p$ is unknown to the learner in the setting [HLS20, Section 2]. The analysis is asymptotic only;
  the source's own experiment (a context of probability $0.01$) shows OAM indistinguishable from
  LinUCB in finite time [HLS20, Section 5.2]. — *Source:* [HLS20, Sections 2, 4, 5.2, Theorem 4.3]
  (proof in Appendix A.2 not read). — *Settles:* K85 is attained for finite contexts; an unknown
  context law costs nothing at first order.
- **K87.** [published] **SOLID: asymptotically optimal with a finite-time bound, and a
  context-aware relaxation.** For $z>0$ and the context law $\rho$, problem $(P_z)$:
  $\min_{\omega\in\Omega}z\,\mathbb E_\rho[\sum_a\omega(x,a)\Delta(x,a)]$ s.t.
  $\inf_{\theta'\in\Theta_{\mathrm{alt}}}\mathbb E_\rho[\sum_a\omega(x,a)d_{x,a}(\theta^\star,\theta')]\ge 1/z$,
  $\omega(x,\cdot)$ a distribution on arms in each context, so that context $x$ receives at most
  $z\rho(x)$ samples. It is feasible iff $z\ge\underline z(\theta^\star)$, where $1/\underline z$ is a
  max–min (inverse of a best-arm-identification complexity), and its value $u^\star(z,\theta^\star)$
  is within $O(1/\sqrt z)$ of $v^\star$ (K85) for $z$ large, with an explicit bias bound involving
  $\bar z(\theta^\star) = \max_x\sum_{a\ne a^\star(x)}\eta^\star(x,a)/\rho(x)$ [TPRL20, Section 3,
  Lemma 1]. SOLID (a primal–dual incremental solver of the Lagrangian of an optimistic $(P_{z_k})$,
  with explore/exploit test, empirical context law $\hat\rho_t$, projected regularized least squares,
  no forced exploration, phases $z_k = z_0e^k$, $p_k = z_ke^{2k}$; horizon-dependent through
  $c_{n,1/n}$) satisfies, for Gaussian noise of variance $\sigma^2$ and under Assumption 2 on the
  multiplier bound $\lambda_{\max}$, asymptotic optimality with constant $v^\star(\theta^\star)$ and
  $\mathbb E R_n\le v^\star(\theta^\star)\,c_{n,1/n}/(2\sigma^2) + C_{\log}(\log\log n)^{1/2}(\log n)^{3/4}+C_{\mathrm{const}}$,
  $c_{n,1/n} = O(\log n+d\log\log n)$, with $C_{\log}$ polynomial in $(v^\star,|\mathcal X|,L^2,B^2,d,1/\sigma^2)$
  and $C_{\mathrm{const}}$ depending on $\rho$ only through $\underline z(\theta^\star)$ (no
  $1/\rho_{\min}$; only $\log|\mathcal A|$ in the lower-order terms) [TPRL20, Section 4, Theorem 2,
  Assumption 2, discussion after Theorem 2]. The exponent $3/4$ comes from the phase schedule; a
  smaller one is said possible at the price of a larger constant (not proved) [TPRL20, after
  Theorem 2]. — *Source:* [TPRL20, Sections 3–5, Lemma 1, Theorem 2] (proofs not read). — *Settles:*
  first order attained with an explicit (not optimized) second-order upper bound
  $O(d\log\log n+(\log\log n)^{1/2}(\log n)^{3/4})$.
- **K88.** [published] **SOLID, worst case.** With arbitrary $z_k$ and $p_k = e^{rk}$, $r\ge 1$,
  $\mathbb E R_n = \tilde O((\sqrt d+|\mathcal X|)\sqrt{dn}+\log|\mathcal A|\sqrt n)$ (exact form in
  the source), so SOLID is simultaneously asymptotically optimal and minimax optimal (rate $d\sqrt n$)
  when $|\mathcal X|\le\sqrt d$, in particular for non-contextual linear bandits [TPRL20, Theorem 3
  and Contributions; arXiv v2, formula fragments read on the HTML version]. — *Source:* [TPRL20,
  Theorem 3]. — *Settles:* asymptotic and minimax optimality together, only for few contexts.

#### When the constant is zero: bounded regret

- **K89.** [published] **Sub-logarithmic and bounded regret.** In the setting of K85, if the optimal
  actions $\lbrace x^\star_1,\dots,x^\star_M\rbrace$ span $\mathbb R^d$ then
  $C(\theta,\mathcal A_1,\dots,\mathcal A_M) = 0$ [HLS20, Section 3.1, (3.7)–(3.8)]; the footnote states
  that sub-logarithmic regret is possible iff the optimal actions span the space spanned by all
  actions [HLS20, Section 3.1, footnote 1] (stated, proof not given there). LinUCB
  $X_t = \arg\max_x\langle\hat\theta_{t-1},x\rangle+\|x\|_{G_{t-1}^{-1}}\beta_t^{1/2}$ with suitable
  $\beta_t = O(d\log t)$ has $\limsup_n R(n)<\infty$ under this spanning condition, and keeps its
  $O(d\sqrt n)$ minimax bound [HLS20, Theorem 3.9]. With the "HLS condition"
  $\lambda_{\min}(\mathbb E_{x\sim\rho}[\phi^\star(x)\phi^\star(x)^\top]) = \lambda_{\phi,\mathrm{HLS}}>0$
  ($\phi^\star(x)$ the feature of the optimal arm) and a minimum gap $\Delta>0$, OFUL has, with
  probability $1-2\delta$, regret bounded for all $n$ by an explicit constant, polynomial in
  $\Delta_{\max},S,\sigma,1/\Delta,\ln(1/\delta),d$ and $\ln\tau$, where the time $\tau$ after which no
  more regret is incurred is polynomial in $d,L,S,\sigma,1/\lambda_{\phi,\mathrm{HLS}}$ and $1/\Delta$
  (exact form in the source; the text extraction did not let us transcribe the exponents reliably)
  [PTRL21, Lemma 2];
  for finite contexts with full-support $\rho$, LinUCB has sub-logarithmic regret iff the
  representation is HLS [PTRL21, Proposition 2, App. C.5], and if it is not HLS then
  $\liminf_n\mathbb E R_n/\log n\ge c>0$ for every consistent algorithm [PTRL21, Proposition 7].
  Under a margin condition $\rho(\lbrace x:\Delta(x)\le\epsilon\rbrace)\le C\epsilon^\alpha$ instead
  of $\Delta>0$, OFUL with an HLS representation has regret $O(\Delta_{\max}\tau'+C_\alpha d\ln^2(Ln/\delta))$
  [PTRL21, Theorem 1, Assumption 1]. — *Source:* [HLS20, Section 3.1, Theorem 3.9]; [PTRL21, Table 2,
  Lemmas 1–2, Theorem 1, Propositions 2, 7] (arXiv v1). — *Settles:* the constant of K85 vanishes
  exactly under a spanning (diversity) condition, and optimism then has bounded regret; no matching
  lower bound on the bounded regret is known (K97).

#### Continuous contexts: rates only

- **K90.** [published] **One-armed bandit with a covariate (Woodroofe's problem): finite, logarithmic
  or polynomial regret.** Covariates $X_t$ i.i.d. $\sim P_X$ on $\mathbb R$; arm 0 has reward $0$, arm 1
  has $Y_t = X_t-\theta+\varepsilon_t$, $\varepsilon_t\sim\mathcal N(0,\sigma^2)$, $\theta$ unknown; oracle
  plays arm 1 iff $X_t\ge\theta$; regret $R_n = \mathbb E\sum_t|X_t-\theta|\,\mathbb 1\lbrace\hat\pi_t\ne\pi^\star_t\rbrace$;
  class $\mathcal P_\alpha(\Theta)$: $P_X([\theta-x,\theta+x])\le Cx^\alpha$ for $x\le x_0$ and
  $0<p\le P_X([\theta,\infty))<1$ ($\alpha = 1$: a density bounded near $\theta$). Maximal regret over
  the class: the nearly-myopic rule $\hat\pi_{t+1} = \mathbb 1\lbrace X_{t+1}\ge\hat\theta-\gamma_t/\sqrt{T(t)}\rbrace$
  has bounded regret if $\alpha>1$, $O((\ln n)^2)$ if $\alpha = 1$, $O(n^{(1-\alpha)/2}(\ln n)^{(1+\alpha)/2})$
  if $\alpha<1$ [GZ09, Theorem 1, Remark 3]; a forced-sampling policy has $O(\ln n)$ if $\alpha\ge 1$
  and $O(n^{(1-\alpha)/2})$ if $\alpha<1$ [GZ09, Theorem 2]; every policy has maximal regret
  $\Omega(n^{(1-\alpha)/2})$ for $\alpha\in(0,1]$ [GZ09, Theorem 3], and $\Omega(\ln n)$ for $\alpha = 1$
  within threshold policies $\pi_t = \mathbb 1\lbrace X_t\ge\tilde\theta_t\rbrace$ [GZ09, Theorem 4]. The
  authors could not find one policy with both behaviours [GZ09, Section 3.2, remark 3]. All bounds are
  minimax over a class, with unspecified constants. — *Source:* [GZ09, Sections 2–3, Theorems 1–4]
  (arXiv v1 = AAP version; proofs not read). — *Settles:* with continuous contexts the regret order
  is set by the mass of $P_X$ near the decision boundary, not by a Graves–Lai problem.
- **K91.** [published] **Greedy is rate-optimal under covariate diversity.** $K$ arms with arm
  parameters $\beta_i\in\mathbb R^d$, a common context $X_t$ i.i.d. with density $p_X$ on a ball,
  sub-Gaussian noise, margin condition $P_X(0<|X^\top(\beta_i-\beta_j)|\le\kappa)\le C_0\kappa$
  (Assumption 2), covariate diversity $\lambda_{\min}(\mathbb E[XX^\top\mathbb 1\lbrace X^\top u\ge 0\rbrace])\ge\lambda_0$
  for all $u$ (Assumption 3): for $K = 2$ the Greedy Bandit (OLS per arm, no exploration) has
  $R_T\le C_1\log T+C_2$ with explicit $C_1$ of order $C_0x_{\max}^4\sigma^2d(\log d)^{3/2}/\lambda_0^2$
  (exact form in the source) [BBK21, Theorem 1]; for $K>2$ under a positive-definiteness condition it
  has logarithmic regret with positive probability [BBK21, Theorem 2]; Greedy-First (switches to an
  exploring algorithm on a data-driven test) is rate optimal without these conditions [BBK21,
  abstract, Theorem 3 (statement not read)]. The source recalls that for this margin parameter
  ($\alpha = 1$) [GZ13] proved matching $O(\log T)$ and $\Omega(\log T)$ bounds [BBK21, Section 2.1]
  (to be checked: GZ13 not read). — *Source:* [BBK21, Section 2.1, Assumptions 1–3, Theorems 1–2]
  (arXiv v8). — *Settles:* with diverse continuous contexts, $\log T$ regret needs no exploration:
  the $\log T$ then comes from near-boundary contexts, and its constant is not identified.
- **K92.** [published] **Minimax rates under a margin condition.** (a) Linear contextual bandit with
  arm features $X_{a,t}$, shared $s_0$-sparse $\beta$, margin parameter $\alpha\in[0,1]$
  (Assumption 1(b)) and feature conditions (Assumption 2): for $T$ large,
  $\inf_\pi\sup R_T\ge C_L((\log d)^{(1-\alpha)/2}T^{(1-\alpha)/2}+\log T)$; for $\alpha = 1$ this is
  $\Omega(\log d+\log T)$, for $\alpha = 0$ it is $\Omega(\sqrt{T\log d})$ [LYN21, Theorem 1]; an
  $\ell_1$-ball UCB without forced sampling matches it [LYN21, abstract, Theorem 2 (not read)].
  (b) Nonparametric: rewards $f^{(i)}$ $(\beta,L)$-Hölder on $[0,1]^d$, margin
  $P_X(0<f^\star(X)-f^\sharp(X)\le\delta)\le C_0\delta^\alpha$, density of $P_X$ bounded above and below:
  ABSE has $\mathbb E R_n\le Cn(K\log K/n)^{\beta(\alpha+1)/(2\beta+d)}$ if $\alpha<\infty$ and
  $CK\log n$ if $\alpha = \infty$, minimax optimal in $n$ for $K = 2$ by earlier lower bounds
  [PR13, Theorem 5.1 and the paragraph after it, Section 3.2]. — *Source:* [LYN21, Section 2,
  Theorem 1]; [PR13, Sections 3, 5, Theorem 5.1] (formula read on the ar5iv rendering). —
  *Settles:* rates over classes only; no instance-dependent constant for continuous contexts.

#### General classes and other regimes

- **K93.** [published] **Logarithmic regret needs a disagreement-type condition.** Contextual bandits
  with i.i.d. contexts, $A$ actions, a realizable finite value class $\mathcal F$ with uniform gap
  $\Delta$: AdaCB (epochs, version space, inverse-gap-weighting restricted to plausible actions,
  data-driven learning rate) has
  $\mathbb E[\mathrm{Reg}_T] = \tilde O(1)\cdot\min_{\varepsilon>0}\max\lbrace\varepsilon\Delta T,\theta^{\mathrm{pol}}(\Delta,\varepsilon)A\log|\mathcal F|/\Delta\rbrace+\tilde O(1)$
  (policy disagreement coefficient $\theta^{\mathrm{pol}}$) [FRSX20, Theorem 2.1, Algorithm 1], and
  there is a class with gap $\Delta$ whose constrained minimax complexity matches this, so without such
  a coefficient logarithmic regret is impossible even with constant gap [FRSX20, Theorem 2.2 and the
  discussion after it]. The lower bound exhibits one instance in a constructed class, not a bound for
  every instance of a uniformly good algorithm [FRSX20, caveat after Theorem 2.2]. Bounded policy star
  number is necessary and sufficient for logarithmic regret for a given policy class [FRSX20,
  Section 1.1, informal theorem; Theorem 2.6 not read in full]. — *Source:* [FRSX20, Sections 1.1,
  2.1–2.2, Theorems 2.1–2.2] (arXiv v1). — *Settles:* for general classes even the order $\log T$ is
  instance-class dependent; exact constants are out of reach of this approach.
- **K94.** [published] **Best of both worlds with i.i.d. contexts.** Linear contextual bandit with
  i.i.d. contexts, $K$ arms, a known feature map and an exactly computable inverse of the feature
  covariance under any policy (Assumption 2.2(iii); holds e.g. for a known law with finite support,
  Assumption 2.3): the FTRL algorithm with Tsallis entropy $1/2$-LC-Tsallis-INF has $O(\log T)$ regret
  in the stochastic regime with gaps bounded below, $\tilde O(\sqrt T)$ in the adversarial regime, and
  $O((\log T)^{(1+\beta)/(2+\beta)}T^{1/(2+\beta)})$ under a margin condition of parameter $\beta$
  [KI25, abstract, Theorems 4.2–4.4, Definition 2.5]. The constants are not instance-optimal. —
  *Source:* [KI25, Sections 2, 4] (arXiv v3 = AISTATS 2025). — *Settles:* order $\log T$ is compatible
  with adversarial robustness, given a known context law.

#### Open problems stated in the literature

- **K95.** [published] [HLS20, Section 6]: (a) near-minimax optimality of OAM; (b) "the intriguing
  challenge to understand the finite-time instance-dependent regret", since asymptotics hide the
  dependence on the context law; (c) asymptotics when the context space is continuous, "which has
  not seen any attention". (a) is answered for a different algorithm when $|\mathcal X|\le\sqrt d$ (K88).
- **K96.** [published] [TPRL20, Sections 5 and 7]: (a) an asymptotically optimal algorithm whose
  regret does not scale with $|\mathcal X|$; whether SOLID is minimax optimal when $|\mathcal X|>d$
  ($|\mathcal X|$ believed reducible to $\sqrt{|\mathcal X|}$); (b) continuous contexts ("a
  reformulation of the lower bound"); (c) finite-time lower bounds, "especially for problems in which
  bounded regret is achievable"; (d) relaxing Assumption 2 (multiplier bound).
- **K97.** [published] [GZ09, Section 3.2]: one policy that is simultaneously bounded-regret for large
  margin parameter and rate-optimal for small; [FRSX20, Section 1.1]: "fully understanding the
  interplay between contexts and actions" for instance-dependent rates. No lower bound on the value
  of the bounded regret of K89 was found in the sources read.

### I. Pure exploration

#### Fixed confidence

- **K98.** [published] **Lower bound and characteristic time.** Arms in a one-parameter exponential
  family parameterized by the mean, instances with a single best arm. For every $\delta\in(0,1)$, every
  $\delta$-PAC strategy and every instance $\mu$: $\mathbb E_\mu[\tau_\delta]\ge T^\star(\mu)\,\mathrm{kl}(\delta,1-\delta)$, with
  $T^\star(\mu)^{-1} := \sup_{w\in\Sigma_K}\inf_{\lambda\in\mathrm{Alt}(\mu)}\sum_{a=1}^K w_a\,d(\mu_a,\lambda_a)$; hence
  $\liminf_{\delta\to0}\mathbb E_\mu[\tau_\delta]/\log(1/\delta)\ge T^\star(\mu)$ (Remark 2), and non-asymptotically
  $\mathrm{kl}(\delta,1-\delta)\ge\log(1/(2.4\delta))$. The supremum is a maximum, attained at
  $w^\star(\mu)$ ("optimal proportions"; the source gives it through the unique solution of
  $F_\mu(y)=1$, Theorem 5, and does not say "unique" of the maximiser in words), the proportion of draws of any strategy matching the bound.
  The proof is the stopping-time change of measure of K2 ([KCG16, Lemma 1]). — *Source:* [GK16,
  Section 2, Theorem 1, Remark 2] (arXiv v2). — *Settles:* the first-order term of the fixed-confidence
  sample complexity; the lower bound leaves room only for $-T^\star(\mu)\log 2.4$ below
  $T^\star(\mu)\log(1/\delta)$.
- **K99.** [published] **Track-and-Stop is asymptotically optimal.** Same setting. Chernoff's (GLR)
  stopping rule with threshold $\beta(t,\delta) = \log(r(t)/\delta)$, $r(t) = O(t^\alpha)$, $\alpha\in[1,e/2]$,
  recommendation $\hat a = \arg\max_a\hat\mu_a(\tau)$, and the sampling rule C-Tracking
  ($A_{t+1}\in\arg\max_a\sum_{s\le t}w^{\varepsilon_s}_a(\hat\mu(s)) - N_a(t)$, $w^\varepsilon$ an $L^\infty$ projection of
  $w^\star$ onto $\{w\in\Sigma_K: w_a\ge\varepsilon\}$, $\varepsilon_t = (K^2+t)^{-1/2}/2$) or D-Tracking satisfy
  $\limsup_{\delta\to0}\mathbb E_\mu[\tau_\delta]/\log(1/\delta)\le\alpha T^\star(\mu)$ [GK16, Theorem 14], and
  almost surely $\limsup_{\delta\to0}\tau_\delta/\log(1/\delta)\le\alpha T^\star(\mu)$ for any sampling rule with
  $N_a(t)/t\to w^\star_a$ a.s. [GK16, Proposition 13]. For Bernoulli arms the threshold
  $\log(2t(K-1)/\delta)$ is $\delta$-PAC whatever the sampling rule [GK16, Theorem 10]; for every
  exponential family and $\alpha>1$ there is $C = C(\alpha,K)$ such that $\log(Ct^\alpha/\delta)$ is $\delta$-PAC
  [GK16, Proposition 12], giving $\alpha T^\star$ for every $\alpha>1$. The proof of Proposition 13 bounds $\tau_\delta$ on
  an almost-sure event by $t_1$ or $(1+\varepsilon)T^\star(\mu)$ times $\log(1/\delta)$ plus a $\log\log(1/\delta)$ term coming
  from inverting $t\le(1+\varepsilon)T^\star\log(Ct^\alpha/\delta)$ (Lemma 18; exact form garbled in extraction). — *Source:* [GK16, Sections 3–5,
  Theorems 10, 14, Propositions 12–13] (arXiv v2). — *Settles:* asymptotic optimality (first order)
  in one-parameter exponential families; says nothing about the second order.
- **K100.** [published] **Gamified algorithms: first non-asymptotic bound with the exact first
  order.** Sub-Gaussian one-parameter exponential families with means in a closed interval
  $[\mu_{\min},\mu_{\max}]$ (Assumptions 1–2), any pure-exploration query. Algorithm 1 (a no-regret
  learner for the weights $w$ against a best-response player for $\lambda$, optimism, GLRT stopping
  with a $\delta$-correct threshold, Theorem 1) satisfies
  $\mathbb E_\mu[\tau]\le T_0(\delta)+2eK/a^2$, $T_0(\delta) = \max\{t\in\mathbb N: t\le(\beta(t,\delta)+C_\mu(R^\lambda_t+R^k_t+h(t)))/D_\mu\}$,
  $D_\mu = 1/T^\star(\mu)$, $h(t) = O(\sqrt{t\log t})$, $R$ the players' regrets [DKM19, Theorem 2]; inverting
  (Lemma 2) gives $t\le(\log(1/\delta)/D_\mu)(1+O(\sqrt{\log T/T}))$ with $T = \log(1/\delta)/D_\mu$, i.e.
  $\mathbb E_\mu[\tau]\le T^\star(\mu)\log(1/\delta) + O\big(\sqrt{T^\star\log(1/\delta)\,\log\log(1/\delta)}\big)$ (summarised as
  $T + \sqrt{T\log T}$, valid for $\log(1/\delta)\gtrsim KT^\star(\mu)^2$, in [JD23, Section 2.1]). The authors
  conjecture that the $K^2$ factors due to tracking should be $K\log K$ [DKM19, after Lemma 4]. —
  *Source:* [DKM19, Sections 2–3, Theorems 1–2, Lemmas 2 and 4] (arXiv v1); [JD23, Section 2.1]. —
  *Settles:* an algorithm with exact first order and second-order term
  $O(\sqrt{\log(1/\delta)\log\log(1/\delta)})$.
- **K101.** [published] **Frank–Wolfe sampling (FWS).** Pure exploration with a unique answer,
  Assumptions 1–2 of the source (unstructured, linear, Lipschitz, threshold BAI). FWS (one
  Frank–Wolfe step per round on the lower-bound objective $F_\mu$, forced exploration rate $r_t$ with
  $\frac1t\sum_{s\le t}r_s\to0$, $tr_t\to\infty$) is $\delta$-PAC and has
  $\limsup_{\delta\to0}\mathbb E_\mu[\tau]/\log(1/\delta)\le T^\star(\mu)$ [WTP21, Theorem 1]. Under Assumption 3, for every
  $\varepsilon<\min\{E/2,1\}$ and $\tilde\varepsilon<1$:
  $\mathbb E_\mu[\tau]\le\frac{1+\tilde\varepsilon}{F_\mu(\omega^\star)-6\varepsilon}\big[\log\frac{(1+\tilde\varepsilon)c_2(\delta)e}{F_\mu(\omega^\star)-6\varepsilon}+\log\log\frac{(1+\tilde\varepsilon)c_2(\delta)}{F_\mu(\omega^\star)-6\varepsilon}\big]+\psi+T^4_{\varepsilon,L}$,
  $\psi$ polynomial in $(D,E,L,c_1(\delta),1/\varepsilon)$ and exponential in $K$ [WTP21, Theorem 2]. As read,
  the leading coefficient is $(1+\tilde\varepsilon)/(F_\mu(\omega^\star)-6\varepsilon) > T^\star(\mu) = 1/F_\mu(\omega^\star)$ for fixed
  $\varepsilon,\tilde\varepsilon$, and $\psi$ blows up as $\varepsilon\to0$; the summary
  "$T^\star\log(1/\delta)+O(\log\log(1/\delta))$" given for FWS in [JD23, Table 1] does not follow from
  Theorem 2 without an optimization in $\varepsilon$ that the source does not state. — *Source:* [WTP21,
  Section 4.3, Theorems 1–2, Assumption 3] (NeurIPS version); [JD23, Table 1]. — *Settles:* nothing
  at second order with the exact constant $T^\star$; a $\log\log(1/\delta)$ term appears only next to a
  $(1+\varepsilon)$-inflated first order.
- **K102.** [published] **Exploration-Biased Sampling (EBS), Gaussian.** Unit-variance Gaussian arms,
  means in $[0,1]$, unique best arm. For a confidence parameter $\gamma\in(0,1)$ of the algorithm (fixed
  independently of $\delta$), $\eta\in(0,1]$ and $\delta\le\delta_0(\mu,K,\gamma,\eta,\alpha)$ there is an event $E$ with
  $P(E)\ge1-\gamma$ and
  $\mathbb E_\mu[\tau_\delta\mathbb 1_E]\le(1+\eta)T^\star(\mu)\log(1/\delta)+\frac{2^7KT^\star(\mu)^4}{w_{\min}(\mu)^2}\exp\big(-\frac{w_{\min}(\mu)}{4T^\star(\mu)}\log^{1/3}(1/\delta)\big)\log^2(1/\delta)$,
  the second term tending to 0 as $\delta\to0$ [BGK22, Theorem 5]; asymptotic optimality in expectation [BGK22, Theorem 6]. — *Source:* [BGK22, abstract,
  Theorems 5–6] (arXiv v2). — *Settles:* non-asymptotic $(1+\eta)$-optimality, in expectation only on
  an event of probability $1-\gamma$; not a second-order statement.
- **K103.** [published] **UCB-based Top Two (TTUCB).** Unit-variance Gaussian arms. Leader
  $B_n = \arg\max_i\{\hat\mu_{n,i}+\sqrt{g(n)/N_{n,i}}\}$ with $g_u(n) = 2(1+s)\log n$ (or a mixture bonus
  $g_m$), TC challenger $C_n = \arg\min_{i\ne B_n}(\hat\mu_{n,B_n}-\hat\mu_{n,i})_+/\sqrt{1/N_{n,B_n}+1/N_{n,i}}$,
  tracking of the split $(\beta,1-\beta)$ between leader and challenger, GLR stopping. It is
  $\delta$-correct and asymptotically $\beta$-optimal ($\limsup\mathbb E[\tau]/\log(1/\delta)\le T^\star_\beta(\mu)$, the
  optimum under $w_{a^\star}=\beta$) when all means are distinct [JD23, Theorem 2.3]; for every instance
  with a unique best arm and $\beta = 1/2$, $s=\alpha=1.2$:
  $\mathbb E_\mu[\tau]\le\inf_{w_0}\max\{T_0(\delta,w_0), C_\mu^{1.2}, C_0(w_0)^6, (2/\varepsilon)^{1.2}\}+12K$, with
  $\limsup T_0(\delta)/\log(1/\delta)\le 2T^\star_{1/2}(\mu)$ and $C_\mu = O(H(\mu)\log H(\mu))$
  [JD23, Theorem 2.4]. The factor 2 is "a price we paid to obtain more explicit non-asymptotic
  terms". Guarantees for adaptive-$\beta$ (IDS) in exponential families are called a challenging open
  problem [JD23, Section 5]. — *Source:* [JD23, Sections 2.1, 5, Theorems 2.3–2.4, Table 1] (arXiv
  v3). — *Settles:* non-asymptotic bounds with $\delta$-independent terms polynomial in $H(\mu)$, at the
  price of a factor 2 in the first order.
- **K104.** [published] **Moderate confidence: $\delta$-independent terms.** (a) For an instance $\nu$ with
  unique best arm $a$ and $\tau_b := 1/(\mathrm{KL}(\nu_a,\nu_b)+\mathrm{KL}(\nu_b,\nu_a))$, every algorithm $\delta$-correct over
  all permutations of $\nu$ has, averaged over permutations,
  $\mathbb E[T]\ge\sup_{\eta\in[\delta,1/4]}(\eta-\delta)\log(1/4\eta)\sum_{b\ne a}\tau_b$ [SJR17, Theorem 1]; in the
  Gaussian case this is $\Omega(\sum_b\Delta_b^{-2})$ even for constant $\delta$, while the oracle bound of
  K98 restricted to permutations only gives $\max_b\Delta_b^{-2}\log(1/\delta)$, so "the $\delta\to0$
  asymptotics only paint an accurate picture of the sample complexity once $\delta$ is
  exponentially-small in $n$" [SJR17, after Theorem 1]. (b) Unit-variance Gaussian arms, means in
  $[0,1]$, $0<\delta<0.1$: the order-oblivious instance-wise lower bound
  $L(I,\delta) := \inf_{A\ \delta\text{-correct}}\frac1{n!}\sum_\sigma T_A(\sigma\circ I)$ satisfies
  $L(I,\delta) = \Theta(H(I)\log(1/\delta)+\mathrm{Ent}(I))$, $H = \sum_{i\ne i^\star}\Delta_i^{-2}$, $\mathrm{Ent}$ the entropy of the
  normalized complexities of the dyadic gap groups [YZZ26, Theorem 2.1], and one $\delta$-correct algorithm
  without knowledge of the gaps has
  $T_A(I) = O(H\log(1/\delta)+\mathrm{Ent}(I)+D\log(e+\log(e+D)))$, $D = \Delta_{[2]}^{-2}$ [YZZ26, Theorem 2.2]
  (resolving the conjectures of Chen and Li 2016; the authors state the main theorems are formalized
  in Lean 4). Constants are universal but unspecified. — *Source:* [SJR17, abstract, Section 2,
  Theorem 1] (arXiv v2); [YZZ26, abstract, Sections 2.2–2.3, Theorems 2.1–2.2] (arXiv v1, a
  preprint). — *Settles:* up to universal constants, the instance-wise complexity at moderate
  $\delta$ in the Gaussian model (with a $\log\log$ two-arm term, Farrell 1964); not the exact
  constants nor the $\delta\to0$ second order at a fixed instance.

#### Fixed budget

- **K105.** [published] **Two arms.** Fixed budget, a family of strategies is *consistent* if
  $p_t(\nu)\to0$ for every $\nu$ of the class. For two arms, every consistent algorithm has
  $\limsup_t -\frac1t\log p_t(\nu)\le c^\star(\nu) := \inf_{\nu':\mu'_1<\mu'_2}\max(\mathrm{KL}(\nu'_1,\nu_1),\mathrm{KL}(\nu'_2,\nu_2))$,
  and uniform sampling cannot beat $I^\star(\nu) := \inf(\mathrm{KL}(\nu'_1,\nu_1)+\mathrm{KL}(\nu'_2,\nu_2))/2$ [KCG16,
  Theorem 12]. Gaussian with known variances: the static strategy drawing arm 1 a fraction
  $\sigma_1/(\sigma_1+\sigma_2)$ of the time attains it, so the fixed-budget and fixed-confidence
  complexities coincide, $\kappa_B = \kappa_C = 2(\sigma_1+\sigma_2)^2/(\mu_1-\mu_2)^2$. Exponential families:
  $c^\star(\nu) = K^\star(\theta_1,\theta_2)$ (Chernoff information), attained by a static strategy that depends
  on the unknown means [KCG16, Theorem 13], and for Bernoulli arms $\kappa_C>\kappa_B$ [KCG16, Theorem
  14]. The authors state: "it is not known whether there exists a universal strategy" attaining
  $\exp(-K^\star t)$ on every Bernoulli model (answered negatively by K108). For $K$ Gaussian arms
  with equal known variance, $\mu_1>\mu_2\ge\dots\ge\mu_K$, $H(\nu) = \sum_{a\ge2}2\sigma^2/(\mu_1-\mu_a)^2$: there is
  $a\in\{2,\dots,K\}$ and a model $\nu^{[a]}$ with $H(\nu^{[a]})\le H(\nu)$ and
  $\max(p_t(\nu),p_t(\nu^{[a]}))\ge\exp(-4t/H(\nu))$ (the inequality sign and any prefactor were lost in
  extraction: to be checked) [KCG16, Theorem 16]; the authors say it "does not really provide a
  lower bound" on the fixed-budget complexity. — *Source:* [KCG16,
  Sections 1.1, 5.1–5.2, Theorems 12–14, 16] (JMLR version). — *Settles:* the fixed-budget exponent
  for two Gaussian arms; for two Bernoulli arms the oracle exponent is known but not attained
  uniformly.
- **K106.** [published] **The $\log K$ lower bound.** Distributions on $[0,1]$, $H$ the sum of inverse
  squared gaps, $\mathcal B_a$ the problems with $H\le a$. If $T\ge a^2\cdot 4\log(6TK)/(60)^2$, for any
  strategy returning $\hat k_T$: $\sup_{G\in\mathcal B_a}P_G(\hat k_T\notin A^\star(G))\ge\frac16\exp(-120T/a)$; if moreover
  $a\ge11K^2$ and $K\ge2$: $\sup_{G\in\mathcal B_a}P_G(\hat k_T\notin A^\star(G))\exp\big(400T/(\log(K)H(G))\big)\ge\frac16$
  [CL16, Theorem 1] (constants checked in a second extraction; the form of the condition on $T$ is
  to be checked). Hence the $\log K$ factor of Successive Rejects' $\exp(-\Theta(T/(H_2\log K)))$ bound
  cannot be removed in the worst case ([Gol26, Section 1.3]: "the Successive Rejects guarantees are on
  the order of minimax optimal"; the Successive Rejects bound itself was not read, see Sources). [Deg23, Section 5.1] notes that this bound holds only for algorithms that
  return the empirical best arm (to be checked against [CL16, Section 4.2]). — *Source:* [CL16,
  Section 4.1, Theorem 1] (JMLR W&CP version). — *Settles:* no algorithm attains
  $\exp(-cT/H)$ uniformly with $c$ independent of $K$.
- **K107.** [published] **Two conjectures on the fixed-budget exponent are false.** [GK16, Section 7]
  conjectured $P(\hat a_t\ne1)\gtrsim\exp(-t/T_\star(\mu))$ with
  $T_\star(\mu)^{-1} = \sup_w\min_a\inf_{\mu_a<m_a<\mu_1}[w_1d(m_a,\mu_1)+w_ad(m_a,\mu_a)]$. [Qin22, Section 4] states
  Conjecture 1 ($\Gamma_{\mathrm{fb}} = \Gamma_{\mathrm{fc}}$, the fixed-confidence complexity) and Conjecture 2
  ($\Gamma_{\mathrm{fb}} = \Gamma_{\mathrm{na}}$, the best static exponent of Glynn–Juneja,
  $\Gamma_{\mathrm{na}}(\mu) = (\sup_w\inf_{\vartheta\in\mathrm{Alt}(\mu)}\sum_iw_i\mathrm{KL}(\vartheta_i,\mu_i))^{-1}$, note the reversed KL),
  and says neither is correct in general for Bernoulli bandits, by [AKKMQ21, Theorem 3.1]: for
  some instance and a subsequence $T_n$, every algorithm has error $\ge\exp(-C\,\Gamma(\theta)T_n/\log k)$.
  [Qin22, Section 3] poses Open problem 1 (an algorithm class $\mathcal A$ and $\Gamma_{\mathrm{fb}}$ with a
  lower bound on $\mathcal A$ attained by one algorithm of $\mathcal A$ on every instance) and Open
  problem 2 (an algorithm other than uniform sampling that is uniformly no worse than uniform
  sampling). — *Source:* [GK16, Section 7]; [Qin22, Sections 3–4] (arXiv 2303.00950 v1, the COLT
  2022 camera-ready); [AKKMQ21, Section 3, Theorem 3.1] (arXiv v5). — *Settles:* neither the
  fixed-confidence complexity nor the static oracle is the fixed-budget exponent; the open problems
  are answered in K108–K111.
- **K108.** [published] **Framework and first impossibilities (Degenne).** Algorithm families
  $A = (A_T)_T$; $h_{\mu,T}(A) := T/\log(1/p_{\mu,T}(A))$; oracle difficulty of a class $\mathcal C$:
  $H_{\mathcal C}(\mu) := \inf_{A\in\mathcal C}\limsup_Th_{\mu,T}(A)$; $\mathcal C$ *admits a complexity* if one $A_{\mathcal C}\in\mathcal C$ has
  $\limsup_Th_{\mu,T}(A_{\mathcal C})\le H_{\mathcal C}(\mu)$ for all $\mu$; difficulty ratio
  $R_{H,\infty}(A,\mu) := \limsup_T h_{\mu,T}(A)/H(\mu)$. Static proportions $\omega$ (exponential families):
  $\lim_T h_{\mu,T} = (\inf_{\lambda\in\mathrm{Alt}(\mu)}\sum_k\omega_k\mathrm{KL}(\lambda_k,\mu_k))^{-1}$ [Deg23, Theorem 1], so
  $H_{\mathcal C_{sp}}(\mu) = (\max_\omega\inf_{\lambda}\sum_k\omega_k\mathrm{KL}(\lambda_k,\mu_k))^{-1}$. Results: static proportions
  $\omega$ have $\sup_\mu R_{H_{\mathcal C_{sp}},\infty}\le(\min_j\omega_j)^{-1}$, so uniform sampling has ratio $\le K$, with
  equality on the Positivity task [Deg23, Theorems 5–6]; for Gaussian arms (known variances) and any
  task with a locally hyperplane boundary, $\inf_A\sup_\mu R_{H_{\mathcal C_{sp}},\infty}\ge1$ [Deg23, Theorem 7], so a
  class containing $\mathcal C_{sp}$ can only have complexity $H_{\mathcal C_{sp}}$; Gaussian BAI with variance 1:
  $\inf_A\sup_\mu R\ge(3/80)\log K$ for any class containing $\mathcal C_{sp}$ [Deg23, Theorem 8] (extended to
  other exponential families on bounded parameter sets with a constant $c$); Bernoulli BAI with
  two arms: $\inf_A\sup_\mu R>1$ [Deg23, Theorem 10] (the instances need $x\le10^{-9}$). Open problems
  stated [Deg23, Sections 4 and 6]: whether an adaptive algorithm can beat static proportions
  everywhere on a general task; whether the ratio to $H_{\mathcal C_{sp}}$ is also of order $\log K$ in
  Bernoulli BAI and whether some problems have a much larger ratio; complexity of thresholding
  bandits; Gaussian BAI for small $K>2$ ("We conjecture that there is none", answered by K109); "is
  there a meaningful class for which there exists a complexity in BAI?", candidate: algorithms
  whose ratio to uniform allocation is at most $n$. — *Source:* [Deg23, abstract, Sections 1.2–6,
  Theorems 1, 5–8, 10] (arXiv v2 = COLT 2023). — *Settles:* no complexity for Gaussian BAI with $K$
  large and for Bernoulli BAI with $K = 2$.
- **K109.** [published] **No complexity for $K\ge3$ in every one-parameter exponential family.** With
  the definitions of K108 and $\mathcal C_{\mathrm{cons}}$ the consistent families: for Gaussian arms of variance 1
  and every $K\ge3$, $\inf_{A\in\mathcal C_{\mathrm{cons}}}\sup_\mu R_{H^\star,\infty}(A,\mu)\ge1+\sum_{k=3}^K(1+\sqrt{k-1})^{-2}>1+\frac18\log K$, $H^\star$ the
  static-oracle hardness [Gol26, Theorem 2]; for every regular one-parameter natural exponential
  family (Definition 2) the same bound $1+\sum_{k=3}^K(1+\sqrt{k-1})^{-2}$ holds [Gol26, Theorem 3]. Hence no
  class containing the static proportions admits a complexity when $K\ge3$; the author presents
  this as answering Qin's Open problem 1 (K107). The paper's Table 1 summarizes: $K=2$ Gaussian has a
  complexity [KCG16], $K=2$ Bernoulli has none [Deg23]. Suggested targets: minimax rates
  (K112) and large-deviation admissibility (K110–K111). — *Source:* [Gol26, abstract, Sections
  1.3–2.2, Theorems 2–3, Section 5] (arXiv v1, July 2026, a preprint not yet refereed). —
  *Settles:* D26 in its "uniformly attained exponent" form: impossible for every $K\ge3$ and every
  regular one-parameter exponential family.
- **K110.** [published] **A/B testing: nothing beats uniform sampling.** Bernoulli arms, $K = 2$. An
  algorithm is *better than uniform* if $\limsup_T T/\log(1/p_{\mu,T})\le1/g(1/2,\mu)$ for every $\mu$ ($g(1/2,\mu)$
  the exponent of uniform sampling). Every better-than-uniform algorithm has
  $\lim_T T/\log(1/p_{\mu,T}) = 1/g(1/2,\mu)$ for every $\mu$ [WAP24, Theorem 2.2]: no algorithm is as good as
  uniform everywhere and strictly better somewhere. Proof route: better than uniform $\Rightarrow$
  consistent and *stable* (allocation tends to $1/2$ near the diagonal $\mu_1=\mu_2$) [WAP24, Theorem
  3.3], and uniform sampling's rate is a lower bound for consistent and stable algorithms [WAP24,
  Theorem 4.1, not read in detail]. For $K = 3$, Successive Rejects is strictly worse than uniform
  sampling asymptotically at $\mu = (0.5,0.3,0.3)$ (rates 71.1 vs 70.36) [WAP24, Theorem 5.2]. —
  *Source:* [WAP24, abstract, Sections 2–3, 5, 6.1] (arXiv v4 = ICML 2024). — *Settles:* Qin's
  Open problem 2 for two Bernoulli arms (negatively).
- **K111.** [published] **For $K\ge3$, adaptive designs strictly dominate uniform sampling.** Gaussian
  arms with common variance $\sigma^2$, unique best arm; criterion: the efficiency exponent
  $e_\pi(\mu) := \liminf_T-\frac1T\log R_{\pi,T}(\mu)$ of the simple regret, which equals that of the error
  probability since $\Delta_{\min}P(\text{error})\le R_{\pi,T}\le\Delta_{\max}P(\text{error})$; uniform allocation has
  $e = \Delta_{\min}^2/(4K\sigma^2)$ [IQW25, Proposition 1]. Batched arm elimination with batch weights
  $(\omega_K,\dots,\omega_2)$ (fixed fractions of $T$, one arm eliminated per batch) satisfies
  $\min_{n\in\{K,\dots,2\}}\omega_n\frac{n-1}{n}>\frac1{2K}\Rightarrow e_{\mathrm{BAE}}(\mu)>e_{\mathrm{Unif}}(\mu)$ for every $\mu$ [IQW25,
  Theorem 5]; two-batch designs satisfying this exist (Example 1). — *Source:* [IQW25, abstract,
  Sections 1–3, Proposition 1, Theorem 5] (arXiv v1). — *Settles:* Qin's Open problem 2
  positively for $K\ge3$ Gaussian arms (contrast with K110 at $K=2$ Bernoulli).
- **K112.** [published] **Minimax-optimal exponent relative to a given hardness.** Bernoulli or
  Gaussian (known variance) arms, a hardness $H(P)$, rate
  $R(\{\pi_T\}) := \inf_PH(P)\liminf_T\frac1T\log(1/P[J(T)\notin I^\star(P)])$. Every algorithm sequence has
  $R\le R^{go} := \sup_{r(\cdot),J(\cdot)}\inf_{Q}\inf_{P:J(Q)\notin I^\star(P)}H(P)\sum_ir_i(Q)D(Q_i\|P_i)$ [KTH22, Theorem 1];
  whether $R^{go}$ is achievable is left open (footnote 10). The batched version $R^{go}_B$ is a lower
  bound for every $B$, $R^{go}_\infty := \lim_BR^{go}_B$ exists, and the "delayed optimal tracking" algorithm
  DOT attains $R^{go}_\infty-\varepsilon$ for every $\varepsilon>0$ [KTH22, Theorem 7, Remark 4]; DOT is "purely
  theoretical", and "the existence of a computationally tractable and provably optimal algorithm is
  an important open question" [KTH22, Remark 5]. — *Source:* [KTH22, abstract, Section 2,
  Theorems 1, 7, Remarks 4–5] (arXiv v3 = NeurIPS 2022). — *Settles:* the minimax (worst-case
  ratio) form of the fixed-budget exponent, by a non-explicit optimization.

### J. Bayesian criteria

- **K113.** [published] **Bayes risk of Lai's rule: first order $(\log N)^2$.** One-parameter exponential
  family, $\theta_j$ known to lie in an open interval $A$ on which $\psi''$ is bounded above and away from 0
  and uniformly continuous (condition (2.1)); horizon $N$ known (horizon-dependent rule). Rule
  $\varphi_N(g)$: sample each population once, then at stage $n+1$ the population with the largest
  $U_{j,T_n(j)}$, where $U_n(g,N):=\inf\lbrace\theta\in A:\theta\ge\hat\theta_n,\ I(\hat\theta_n,\theta)\ge n^{-1}g(n/N)\rbrace$
  ($\hat\theta_n$ the MLE clipped to $A$, $I$ the KL divergence), with $g\in\mathscr C$: $g\ge 0$ on $(0,1]$,
  bounded on $[a,1]$ for all $a>0$, $g(t)\sim\log t^{-1}$ and $g(t)\ge\log t^{-1}+\xi\log\log t^{-1}$ as
  $t\to0$ for some $\xi>-3/2$ ((2.4), (2.5), (2.26)). If the prior $H$ on $A^k$ satisfies
  $E_H|\theta_j|<\infty$, $h_j(\theta;\boldsymbol\theta_j)$ positive and continuous for $\theta\in(\theta_j^\star-\rho,\theta_j^\star+\rho)\cap A$,
  and $\int\sup_{\theta\in(\theta_j^\star-\rho,\theta_j^\star]\cap A}h_j(\theta;\boldsymbol\theta_j)\,dH_j<\infty$ ((3.16)–(3.18)), then
  $\int R_N\,dH\sim\lbrace\tfrac12\sum_{j=1}^k\int h_j(\theta_j^\star;\boldsymbol\theta_j)\,dH_j(\boldsymbol\theta_j)\rbrace(\log N)^2$.
  The proof integrates the uniform first-order count asymptotics
  $\mathbb E_\theta T_N(j)\sim\log(N(\theta^\star-\theta_j)^2)/I(\theta_j,\theta^\star)$ for $\theta^\star-\theta_j\in[b_NN^{-1/2},b_N^{-1}]$, $b_N=(\log N)^{1/2}$
  (Theorem 2, (3.24)); the gaps below $b_NN^{-1/2}$ contribute $O(\log N)$ ((3.25)). — *Source:* [Lai87,
  Section 2 (2.1)–(2.6), (2.26); Section 3, Theorem 3(i) and its proof (3.24)–(3.25)]. — *Settles:* an
  explicit frequentist rule attains the first-order Bayes risk for regular priors; its proof gives no
  second-order term.
- **K114.** [published] **Bayes risk lower bound $(\log N)^2$ for every rule.** Under the assumptions of
  K113 and, in addition, $h_j(\theta;\boldsymbol\theta_j)/h_j(\theta_j^\star;\boldsymbol\theta_j)\to1$ as $\theta\to\theta_j^\star$ uniformly in
  $\boldsymbol\theta_j\in B^{k-1}$ for every compact $B\subset A$ ((3.20)):
  $\inf_\varphi\int R_N\,dH\sim\lbrace\tfrac12\sum_j\int h_j(\theta_j^\star;\boldsymbol\theta_j)\,dH_j\rbrace(\log N)^2$, the infimum over
  all adaptive allocation rules (Theorem 3(ii)). For i.i.d. components with density $q$ on $A$ and
  distribution function $Q$: $\sum_j\int h_j(\theta_j^\star;\boldsymbol\theta_j)\,dH_j=k(k-1)\int_Aq^2Q^{k-2}\,d\lambda$ ((3.23)).
  [K18, Theorem 10] proves the lower bound $\liminf_T R_H(T,A)/\log^2T\ge\tfrac12\sum_a\int h_a(\theta_a^\star)\,dH_{-a}$ for
  product priors with positive marginal densities on the whole natural-parameter interval (no compact
  support), with $\int h_a(\theta_a^\star)dH_{-a}<\infty$; for Bernoulli arms with uniform priors on the means it
  reads $\liminf_T R(T,A)/\log^2T\ge\frac12\frac{K-1}{K+1}$ ($\frac16$ for $K=2$) [K18, Appendix D.4, (31)]: by (31) the
  constant is $\frac{K(K-1)}2B(K,2)=\frac{K-1}{2(K+1)}$. **Misprint in the source:** [K18, Section 5.2] states
  $(K-1)/(K+1)$, without the $\frac12$ that its own Appendix D.4 and Theorem 10 give (checked numerically for
  $K=2,3,5,10$ in `literature/notes/K18.md`); the empirical slopes "close to $(K-1)/(K+1)$" reported there
  for Thompson Sampling, kl-UCB$^+$ and kl-UCB-H$^+$ are thus about twice the lower bound (the published
  version and Figure 4 not checked). — *Source:* [Lai87, Theorem 3(ii),
  Example 2 (3.22)–(3.23)]; [K18, Section 4.3, Theorem 10; Section 5.2; Appendix D.4] (the proof, Appendix
  D.1–D.3, not read).
  — *Settles:* the first-order term of the Bayes-optimal risk for priors with a continuous positive
  density near the ties; the constant depends on the prior only through its density on the tie set.
- **K115.** [published] **Chernoff–Ray boundary: the finite-horizon Bayes rule of the Gaussian
  one-armed bandit to second order.** For $N(\theta,1)$ observations against a known mean 0, normal prior,
  horizon $N$, the Bayes procedure samples $\Pi_1$ until $T^\star=\inf\lbrace n\le N:\hat\theta_n+a_{n,N}\le0\rbrace$; with
  $t=n/N$ and a flat prior on the drift of the limiting Wiener process, Chernoff and Ray (1965) found the
  free boundary $h(t)=\lbrace2t(\log t^{-1}-\tfrac12\log\log t^{-1}-\tfrac12\log16\pi+o(1))\rbrace^{1/2}$ as $t\downarrow0$, i.e.
  $a_{n,N}\approx(2n^{-1}g(n/N))^{1/2}$ with $g(t)=\log t^{-1}-\tfrac12\log\log t^{-1}-\tfrac12\log16\pi+o(1)\in\mathscr C$; Lai's index
  (K113) is the extension of this rule to $k$ unknown arms in an exponential family. — *Source:* [Lai87,
  Section 2, Example 1 (2.28)–(2.34)] (Chernoff–Ray 1965 itself not read: to be checked). — *Settles:* the
  Bayes-optimal one-armed boundary has a $-\tfrac12\log\log$ correction and an explicit constant; no
  statement about the second-order term of the $k$-armed Bayes risk follows from it in [Lai87].
- **K116.** [published] **The order of the Bayes-optimal regret depends on the prior.** Bernoulli arms,
  any prior $Q$ on $[0,1]^k$: $\limsup_n\mathrm{BR}^\star_n(Q)/n^{1/2}=0$; and there is a prior $Q$ with
  $\liminf_n\mathrm{BR}^\star_n(Q)/n^{1/2-\varepsilon}=\infty$ for every $\varepsilon>0$ (it puts mass $\ge c/\log(1/\varepsilon)$ on
  $\lbrace\Delta_{\min}\le\varepsilon\rbrace$). Also $\sup_Q\mathrm{BR}^\star_n(Q)=\Theta(\sqrt{kn})$. — *Source:* [LS, Section 35.1,
  Theorem 35.1 (proof left as Exercise 35.1, not read) and the remark after it; Section 35.7]. — *Settles:*
  no rate holds for all priors; $\log^2$ needs regularity of the prior near the ties (K113–K114).
- **K117.** [published] **Structured prior with $O(\log T)$ Bayes risk.** Arms $\ell=1,\dots,m$ with mean
  $\eta_\ell+u_\ell Z$, $Z$ a scalar with a prior (Assumption 3.1 of the source). If $Z$ has a density bounded
  by $A$, the greedy policy has $\mathrm{Risk}(T,\mathrm{Greedy})\le d_1E|Z|+d_2\ln T$ for all $T\ge1$ ($d_1,d_2$ depend on
  $A$ and the model parameters, not on $m$), and there is a two-armed instance with
  $\mathrm{Risk}(T,\pi)\ge d_3\ln T$ for every policy and $T\ge2$. Lai's $\log^2$ bound does not apply because the
  conditional law of one mean given another is degenerate. — *Source:* [MRT09, Theorem 3.2 and the
  discussion after it] (proof not read). — *Settles:* the first-order rate $\log T$ instead of $\log^2T$
  comes from the prior's dependence structure (a structured class), not from the K-armed product setting.
- **K118.** [published] **Thompson sampling: prior-free $\sqrt{nK}$ and bounded prior-dependent regret.**
  (i) For every prior on reward distributions on $[0,1]$, Thompson sampling has
  $\mathrm{BR}_n\le14\sqrt{nK}$; some priors force $\mathrm{BR}_n\ge\tfrac1{20}\sqrt{nK}$ for every algorithm. (ii) In the
  setting where $\mu^\star$ and a lower bound $\varepsilon$ on the gaps are known (prior uniform on the possible
  parameters, Gaussian model, sub-Gaussian rewards), Thompson sampling (two arms: Figure 1 of the source;
  $K$ arms: Figure 3) has regret bounded uniformly in $n$ (Theorems 2–3; exact constants to be checked,
  the PDF text extraction garbled them). The authors call the generalisation to arbitrary priors "a
  challenging open problem". — *Source:* [BL13, Section 1, Theorem 1 and the remark after it, Theorems
  2–3 (statements only)]. — *Settles:* the minimax order of the Bayesian regret of TS, and that TS can
  exploit an informative prior to get $O(1)$ regret.
- **K119.** [published] **Posterior sampling via UCB sequences.** For any upper confidence bound
  sequence $(U_t)$ (functions of the history), the Bayesian regret of posterior sampling (Thompson
  sampling) equals $\sum_t\mathbb E[U_t(A_t)-f(A_t)]+\sum_t\mathbb E[f(A_t^\star)-U_t(A_t^\star)]$, because $A_t$ and $A_t^\star$ have the
  same conditional law given $H_t$ (Proposition 1). Consequence for $K$ arms with rewards in $[0,1]$:
  $\mathrm{BayesRegret}(T,\mathrm{PS})\le2\min\lbrace K,T\rbrace+4\sqrt{KT(2+6\log T)}$ (Proposition 2). — *Source:* [RV14,
  Section 4, Propositions 1–2]. — *Settles:* any UCB analysis transfers to a Bayesian regret bound for TS
  (at the $\sqrt{T}$ scale; prior-free).
- **K120.** [published] **Information ratio.** $\Gamma_t:=\mathbb E_t[R(Y_{t,A^\star})-R(Y_{t,A_t})]^2/I_t(A^\star;(A_t,Y_{t,A_t}))$
  (posterior quantities at time $t$). If $\Gamma_t\le\bar\Gamma$ a.s. for $t\le T$, Thompson sampling has
  $\mathbb E\,\mathrm{Regret}(T,\mathrm{TS})\le\sqrt{\bar\Gamma H(\alpha_1)T}$, $H(\alpha_1)$ the entropy of the prior law of the optimal
  action (Proposition 1); with rewards in $[0,1]$, $\Gamma_t\le|\mathcal A|/2$ (Proposition 3), hence
  $\le\sqrt{\tfrac12|\mathcal A|H(\alpha_1)T}$; under full information $\Gamma_t\le1/2$ (Proposition 4). [LS, Theorem 36.5]: for
  Bayesian $k$-armed adversarial bandits, $\mathrm{BR}_n(\mathrm{TS})\le\sqrt{kn\log(k)/2}$. — *Source:* [RV16, Section 5
  (definition, Proposition 1), Section 6.3 (Proposition 3)]; [LS, Section 36.4, Theorem 36.5 (statement)].
  — *Settles:* the information-ratio method gives $\sqrt{T}$-scale, prior-entropy-dependent bounds; it
  says nothing on the $\log^2T$ regime of K113–K114.
- **K121.** [published] **Gittins index theorem and its limits.** For $k$ independent Markov reward
  chains (e.g. Bernoulli arms with independent Beta priors, the state being the posterior), infinite
  horizon and geometric discount $\gamma\in(0,1)$, the policy playing $\arg\max_ig(S_i(t))$ (Gittins index,
  ties arbitrary) maximises the expected discounted reward [LS, Theorem 35.9, under Assumption 35.6].
  The theorem holds only for geometric discounting; for other discount sequences one can construct
  chains whose optimal policy is not an index policy [LS, Section 35.6, Note 6, citing Berry–Fristedt
  1985, Ch. 6]. In the undiscounted finite-horizon problem the finite-horizon Gittins index strategy is
  not Bayes-optimal: explicit Gaussian counterexample with $d=2$, $n=2$ [L16, Appendix A]. Computing the
  Bayes-optimal policy without discounting is believed intractable, but no lower bound on its
  computational complexity is known [LS, Section 35.6, Note 2]. — *Source:* [LS, Section 35.4.2
  (Theorem 35.9, statement), Section 35.6 Notes 2, 6, 7]; [L16, Section 1 and Appendix A]; original
  [Gittins 1979] not read. — *Settles:* Bayes optimality of index rules is specific to geometric
  discounting; at finite horizon, Gittins-type rules are heuristics.
- **K122.** [published] **Finite-horizon Gittins index, Gaussian.** Gaussian arms $N(\mu_i,1)$, horizon
  $n$; FH Gittins index $\gamma(\nu,\sigma^2,m)$ for posterior mean $\nu$, variance $\sigma^2$, $m=n-t+1$ rounds left
  [L16, (5)], with two-sided bounds asymptotically exact (Theorem 1). (i) With a flat prior (Algorithm 1),
  $R_\mu(n)\le c\sum_{i:\Delta_i>0}(\log(n)/\Delta_i+\Delta_i)$ and $R_\mu(n)\le c'(\sqrt{dn\log n}+\sum_i\Delta_i)$ (Theorem 5).
  (ii) For any Gaussian prior with positive variances, $\limsup_n R_\mu(n)/\log n\le c\sum_{i:\Delta_i>0}\Delta_i^{-1}$, $c$ universal
  (Theorem 12). (iii) For $d=2$ the Bayes-optimal policy satisfies the same guarantees (Theorem 13 and
  Appendix A). Open problems stated: the leading constant does not match the optimal rate (the failure
  probability seems to be $O(\log(n)/n)$); Bernoulli/bounded rewards; finite-time effect of a misspecified
  prior; anytime versions. — *Source:* [L16, Abstract, Sections 2–3 (Theorems 1, 5, 12 statements),
  Section 4, Appendix A (Theorem 13 statement)]. — *Settles:* FH Gittins is order-optimal (frequentist)
  for Gaussian arms; its asymptotic optimality (exact constant) is open.
- **K123.** [published] **Bayes-UCB and approximations of the Bayes-optimal and FH-Gittins rules.** One-
  parameter exponential family, means in $[\mu_0^-,\mu_0^+]$ (Assumption 2), product prior with positive
  densities: Bayes-UCB with index $q_a(t)=Q(1-1/(t(\log t)^c);\pi_{a,N_a(t),\tilde\mu_a(t)})$ (posterior quantile,
  clipped mean $\tilde\mu_a$) has $\mathbb E N_a(T)\le\frac{1+\varepsilon}{d(\mu_a,\mu^\star)}\log T+o_\varepsilon(\log T)$ (Theorem 3), so it is
  asymptotically optimal whatever the positive-density prior. Approximations of the Bayes-optimal
  solution and of the FH-Gittins index justify kl-UCB$^+$ and kl-UCB-H$^+$ (Theorem 8, $c\ge7$;
  Sections 4.3–4.4). Open problems stated: (a) FH-Gittins asymptotic optimality (Section 4.2,
  Conclusion); (b) Bayes risk (Section 5.2, Bernoulli, uniform prior, simulations to $T=20000$):
  Thompson sampling, kl-UCB$^+$ and kl-UCB-H$^+$ have slope close to $(K-1)/(K+1)$ in $\log^2T$, kl-UCB and
  Bayes-UCB a strictly larger one; conjecture that the first three are asymptotically Bayes-optimal; the
  second-order term $C(K)$ grows significantly with $K$; (c) "quantify the impact of the prior on
  second-order terms in the regret" (Conclusion). As of that paper, no $\log^2T$ Bayes risk upper bound
  for exponential families after [Lai87]. — *Source:* [K18, Section 3 (index (8), Theorem 3 statement),
  Sections 4.2–4.4, 5.2, 6]. — *Settles:* first-order Bayes optimality of TS is only conjectured; the
  second-order term of the Bayes risk is open.
- **K124.** [published] **Optimistic Gittins indices.** Bernoulli arms, flat Beta prior, discount
  $\gamma_t=1-1/t$, one-step look-ahead optimistic approximation of the Gittins index ([GF16, Section 3,
  Examples 3.1–3.2]): for every $\varepsilon>0$ and $\theta\in[0,1]^A$ there are $T^\star(\varepsilon,\theta)$, $C(\varepsilon,\theta)$ with
  $\mathrm{Regret}(\mathrm{OG},T,\theta)\le\sum_{i\ne i^\star}(1+\varepsilon)^{2}\frac{\Delta_i}{d(\theta_i,\theta^\star)}\log T+C(\varepsilon,\theta)$ for $T\ge T^\star$ (power of
  $1+\varepsilon$ to be checked: garbled extraction). The authors suspect the extension to all look-aheads and
  to exponential families. — *Source:* [GF16, Abstract, Section 3, Section 4 Theorem 1 (statement)]. —
  *Settles:* a Gittins-type index with increasing discount is asymptotically optimal (frequentist, hence
  pointwise Lai–Robbins); its Bayes risk at the $\log^2$ scale is not studied.
- **K125.** [published] **Finite-time $\log^2n$ Bayes regret bounds.** $K$-armed Gaussian bandit, prior
  $N(\mu_0,\sigma_0^2I_K)$, noise $\sigma$; BayesUCB: $U_{t,a}=\hat\mu_{t,a}+\sqrt{2\hat\sigma^2_{t,a}\log(1/\delta)}$ (posterior mean and
  variance). Theorem 1: $R(n)\le\mathbb E\sum_{a\ne A^\star}(8\sigma^2\log(1/\delta)/\Delta^\varepsilon_a-\sigma^2\Delta^\varepsilon_a/\sigma_0^2)+C$, $\Delta^\varepsilon_a=\max\lbrace\Delta_a,\varepsilon\rbrace$
  (gap-dependent, $O(c_\Delta\log n)$; exact form of the summand to be checked, the PDF text extraction
  garbled it). Corollary 2 (for $\sigma_0^2$ large enough): $R(n)\le8\sigma^2\log(1/\delta)\log n\cdot
  (\text{a prior-dependent integral close to }\sum_a\int h_a(\theta^\star_a)h_{-a}(\theta_{-a})\,d\theta_{-a})+C$, i.e.
  $O(c_h\log^2n)$ with $\delta=1/n$; UCB1 has the same bound without the prior-variance gain (Theorem 4);
  Bernoulli/Beta version (Theorem 5); the authors say it matches Lai's lower bound (K114) "up to constant
  factors". Open problem stated: finite-time logarithmic Bayes regret lower bounds "do not exist"; the
  extension to Thompson sampling is non-trivial. — *Source:* [AKKC23 (arXiv v3), Sections 3.1–3.2,
  Theorem 1, Corollary 2, Lemma 3, Theorems 4–5 (statements), Section 5.1]. — *Settles:* the order
  $\log^2n$ in finite time for BayesUCB, with a constant ($8\sigma^2$ in front of $\log^2 n$) not matching
  Lai's $\tfrac12$.
- **K126.** [published] **Diffusion limit: Bayes risk at gaps of order $n^{-1/2}$.** Known horizon $n$,
  arm means $\mu_k/\sqrt n$, known variances, regret payoff scaled by $n^{-1/2}$, prior $m_0$ on $(\mu_k)$: the
  minimal asymptotic Bayes risk is $V^\star(0)$, the (viscosity) solution of the HJB equation
  $\partial_tV+\mu_{\max}(s)+\min_k\lbrace-\mu_k(s)+L_k[V](s)\rbrace=0$, $V=0$ at $t=1$ ((2.7); Gaussian rewards); the same
  limit holds for parametric and non-parametric rewards (Theorem 6(i)); a discretised policy is within
  $Ct^{1/4}$ (Theorems 4, 6(ii)). Numerically (one-armed bandit, Gaussian priors) the Bayes risk of
  Thompson sampling is "generally twice as high" as the optimum. — *Source:* [Adu25 (arXiv v16),
  Abstract, Sections 2.1–2.3, Theorems 4 and 6 (statements)]. — *Settles:* in the local regime the
  Bayes-optimal finite-horizon risk is a PDE value, and TS is off by a constant factor there; nothing on
  the fixed-prior $\log^2$ regime.

### K. Non-stationary stochastic rewards

- **K127.** [published] **Discounted and sliding-window UCB** (abrupt changes, rewards in $[0,B]$).
  D-UCB plays $\arg\max_i \bar X_t(\gamma,i)+c_t(\gamma,i)$ with
  $\bar X_t(\gamma,i) = N_t(\gamma,i)^{-1}\sum_{s\le t}\gamma^{t-s}X_s(i)\mathbb 1\{I_s=i\}$,
  $N_t(\gamma,i)=\sum_{s\le t}\gamma^{t-s}\mathbb 1\{I_s=i\}$,
  $c_t(\gamma,i) = 2B\sqrt{\xi\log n_t(\gamma)/N_t(\gamma,i)}$, $n_t(\gamma)=\sum_i N_t(\gamma,i)$;
  SW-UCB uses the last $\tau$ plays only, with $c_t(\tau,i) = B\sqrt{\xi\log(t\wedge\tau)/N_t(\tau,i)}$.
  With $\Upsilon_T$ breakpoints and $\Delta\mu_T(i)$ the smallest gap of arm $i$ over the rounds where
  it is not optimal, the expected number of suboptimal plays of $i$ is bounded by explicit
  $B(\gamma)T(1-\gamma)\log\frac1{1-\gamma} + C(\gamma)\frac{\Upsilon_T}{1-\gamma}\log\frac1{1-\gamma}$
  (D-UCB, $\xi>1/2$) and $C(\tau)\frac{T\log\tau}{\tau} + \tau\Upsilon_T + \log^2\tau$ (SW-UCB), with
  $B(\gamma), C(\tau)$ of order $B^2\xi/(\Delta\mu_T(i))^2$. Tuned with $\Upsilon_T$ and $T$ known
  ($\gamma = 1-(4B)^{-1}\sqrt{\Upsilon_T/T}$, $\tau = 2B\sqrt{T\log T/\Upsilon_T}$), this gives
  $O(\sqrt{T\Upsilon_T}\log T)$ for D-UCB and $O(\sqrt{T\Upsilon_T\log T})$ for SW-UCB. No tuning
  without knowledge of $\Upsilon_T$ is given; [LS, Section 31.3, note 2] adds that no choice of
  $\gamma$ or $\tau$ gives $O(\sqrt{n\log n})$ minimax regret (stated without proof). — *Source:*
  [GM11, Algorithms 2–3, Theorems 1 and 7, Remarks 3 and 9] (arXiv v1 numbering); [LS, Section 31.3,
  note 2]. — *Settles:* the forgetting approach reaches $\sqrt{\Upsilon_T T}$ up to logs only when
  the number of changes is known.

- **K128.** [published] **Fixed-gap lower bound with two breakpoints (Garivier–Moulines).** Rewards
  in $[0,B]$, laws $P_1,\dots,P_K$ with $\mu(1)>\mu(i)$; $Q$ a law with mean $\nu>\mu(1)$,
  $\delta := \nu-\mu(1)$, $\alpha := \mathrm{KL}(P_K,Q)$. $\mathbb P^*_\pi$ is the uniform mixture over
  $j$ of the instance where arm $K$ has law $Q$ on the $j$-th of $\lceil T/\tau\rceil$ epochs of length
  $\tau$ (so at most two breakpoints, $\tau$ chosen from $\pi$ and $T$). For every (deterministic, and
  by Remark 15 randomized) policy with $64/(9\alpha)\le\mathbb E_\pi N_T(K)\le T/(4\alpha)$:
  $\mathbb E^*_\pi R_T \ge C(\mu)\,T/\mathbb E_\pi R_T$ with $C(\mu) = 32\delta(\mu(1)-\mu(K))/(27\alpha)$,
  hence $\max\{\mathbb E_\pi R_T,\mathbb E^*_\pi R_T\}\ge\sqrt{C(\mu)T}$ (Corollary 14; the square
  root is lost in the extracted text and restored from the proof). Remark 16: a policy with
  $\mathbb E N_T(K) = \Theta(\log T)$ in the stationary case (UCB) has
  $\mathbb E^*R_T\ge cT/\log T$. Remark 17: the laws stay at a distance independent of $T$, so here
  "minimax regret and fixed-game minimal regret appear to have the same order". — *Source:* [GM11,
  Section 4, Theorem 13, Corollary 14, Remarks 15–17] (arXiv v1 numbering; Theorem 3 in the ALT
  version, not read). — *Settles:* with abrupt changes, the regret is $\Omega(\sqrt T)$ even with
  gaps and change sizes bounded below; the constant $C(\mu)$ is explicit but not shown tight.

- **K129.** [published] **Logarithmic regret is incompatible with robustness to two changes
  (Lattimore–Szepesvári).** Gaussian rewards $X_t=\mu_{A_t}(t)+\eta_t$, $\eta_t$ standard Gaussian,
  $k=2$. Let $\mu$ be stationary with $\Delta=\mu_1-\mu_2\in(0,1)$ and $\pi$ a policy with
  $R_n(\mu)=o(n)$. For all $n$ large enough there is a bandit $\mu'$ with at most two change points
  and $\min_t|\mu'_1(t)-\mu'_2(t)|\ge\Delta$ such that $R_n(\mu')\ge n/(22R_n(\mu))$. Consequences
  stated by the authors: $R_n(\mu) = O(\log n)$ forces $\Omega(n/\log n)$ on some two-change bandit;
  $R_n(\mu)=o(n^{1/2})$ forces $\omega(n^{1/2})$. The same section states (without proof) that a
  policy knowing the change locations, restarting UCB on each of the $m$ blocks, gets
  $O(m + \frac{mk}{\Delta_{\min}}\log\frac nm)$ (eq. (31.4)), and that this "restarting oracle" bound
  cannot be achieved without that knowledge. — *Source:* [LS, Section 31.2, eq. (31.4), Theorem 31.2
  and its proof]. — *Settles:* the problem-dependent $\log$ rate of the stationary case does not
  survive unknown abrupt changes: $R_n(\mu)\cdot\sup R_n(\mu')\ge n/22$.

- **K130.** [published] **Variation budget (Besbes–Gur–Zeevi).** Means $\mu\in[0,1]^{K\times T}$ with
  temporal variation $\mathcal V(\mu;T) := \sum_{t=1}^{T-1}\sup_k|\mu^k_t-\mu^k_{t+1}|\le V_T$
  (class $\mathcal L(V_T)$), non-adaptive choice of the sequence, dynamic regret. (i) Bernoulli
  rewards, $T\ge2$, $V_T\in[K^{-1},K^{-1}T]$: every policy has
  $\sup_{\mathcal L(V_T)}R\ge C K^{1/3}V_T^{1/3}T^{2/3}$, $C$ absolute. (ii) **Rexp3** (Exp3 restarted
  on batches of size $\Delta = \lceil(K\log K)^{1/3}(T/V_T)^{2/3}\rceil$ with
  $\gamma = \min\{1,\sqrt{K\log K/((e-1)\Delta)}\}$) has worst-case regret
  $\le\bar C(K\log K)^{1/3}V_T^{1/3}T^{2/3}$; Exp3.S with tuned parameters is near-rate optimal
  (Theorem 3). With a misspecified input $V_T$ and actual variation $\mathcal V(\mu;T)$, Rexp3's bound
  becomes $\bar C(K\log K)^{1/3}T^{2/3}\max\{V_T^{1/3},\mathcal V(\mu;T)/V_T^{2/3}\}$ (eq. (3)). Open
  problem stated by the authors (Section 5): adaptive policies without prior knowledge of $V_T$. —
  *Source:* [BGZ19, Section 2 (eq. (1)), Theorems 1–3, Section 5 and eq. (3)]. — *Settles:* the
  minimax rate $(KV_T)^{1/3}T^{2/3}$ up to $\log K$ with known budget; the open problem is answered
  up to logs by K132 and K138 (and stated in K131).

- **K131.** [published] **AdSwitch (Auer–Gajane–Ortner): optimal $\sqrt{KLT}$ without knowing $L$.**
  Rewards in $[0,1]$, $L := \#\{t\le T: \exists a,\ \mu_{t-1}(a)\neq\mu_t(a)\}$ (with $\mu_0:=0$),
  horizon known (doubling trick otherwise). AdSwitch (elimination with a randomized schedule of
  re-tests of evicted arms) has expected dynamic regret $\le C\sqrt{KLT\log T}$, without knowledge of
  $L$; the conclusion states (without a separate theorem) that it is also optimal in terms of total
  variation. Footnote 2 states that the $\tilde O(\sqrt{KLT})$ bound "cannot be improved even if the
  gap between the mean reward of the best arm and the mean rewards of the other arms is lower bounded
  by a constant, say 1/4". Open problems stated: the same without knowing $L$ in the adversarial
  setting (Remark 2, Section 5). — *Source:* [AGO19, Section 1.1 with footnote 2, Section 2,
  Theorem 1, Remark 2, Section 5]. — *Settles:* adaptivity to an unknown number of changes at the
  minimax rate, stochastic rewards.

- **K132.** [published] **MASTER (Wei–Luo), black-box reduction.** Any base algorithm satisfying their
  Assumption 1 (an optimistic estimate $f_t$ with $f_t\ge\min_{\tau\le t}f_\tau-\Delta_{[1,t]}$ and
  $\frac1t\sum_{\tau\le t}(f_\tau-R_\tau)\le\rho(t)+\Delta_{[1,t]}$ whenever $\Delta_{[1,t]}\le\rho(t)$,
  with $\rho(t)=C(t)/t$) is turned into an algorithm with dynamic regret, with high probability and
  without knowing $L$ or $\Delta$, $\tilde O\big(\min\{\sqrt{LT},\ \Delta^{1/3}T^{2/3}+\sqrt T\}\big)$
  when $C(t) = c_1\sqrt t + c_2$ (constants $c_1,c_2$ in the bound); here $L$ counts changes and
  $\Delta=\sum_t\Delta(t)$ is the total amount of change. For multi-armed bandits (base UCB1) this
  recovers [AGO19] and the variation rate (Table 1). — *Source:* [WL21, Assumption 1, Theorem 2,
  Table 1]. — *Settles:* simultaneous adaptivity to $L$ and to the variation, without prior knowledge.

- **K133.** [published] **MASTER's detection tests are inactive at practical horizons.** Under
  [WL21, Assumption 1], MASTER's two non-stationarity tests can be crossed only if
  $\delta\ge T\exp(-\sqrt T/(54(\log_2T+1)))$; since $\delta<1$, this needs $T\ge 1.24\cdot10^9$
  (Theorem 1), and with the functions proposed in [WL21] for a two-armed bandit, $T\ge 1.43\cdot10^{11}$
  (Remark 1); below that, MASTER behaves like random restarting. A random-restart algorithm with
  geometric restarts (rate $\eta_R = \eta/\mathrm{poly}\log T$, change points geometric with
  $\eta = \Theta(T^{-\xi})$) and a base algorithm with polylogarithmic regret is order optimal for
  piecewise-stationary bandits (Theorem 2). — *Source:* [GHV25, Theorem 1, Lemma 2, Remark 1,
  Theorem 2] (arXiv v2). — *Settles:* order-optimal prior-free guarantees can be vacuous for every
  realistic $T$; constants matter in this area.

- **K134.** [published] **M-UCB (monitored UCB, Cao–Wen–Kveton–Xie).** $M$ stationary segments,
  rewards in $[0,1]$. M-UCB: with $A = (t-\tau)\bmod\lfloor K/\gamma\rfloor$, play arm $A$ if $A\le K$
  (uniform exploration, fraction $\approx\gamma$), otherwise UCB1 on the data since the last
  detection $\tau$, index $\frac1{n_k}\sum_n Z_{k,n}+\sqrt{2\log(t-\tau)/n_k}$; after each pull with
  $n_k\ge w$, a two-window mean-difference test on the last $w$ rewards of that arm (threshold $b$)
  triggers a global restart. Under Assumption 1 (segments longer than $L=w\lceil K/\gamma\rceil$, and
  at every change some arm moves by at least $\sqrt{2\log(2KT^2)/w}+\sqrt{2\log(2T)/w}$), Theorem 1
  bounds the regret by the sum over segments of a UCB1 problem-dependent term
  $\tilde C_i = 8\sum_{k:\Delta^{(i)}_k>0}\frac{\log T}{\Delta^{(i)}_k} + (1+\frac{\pi^2}3+K)\sum_k\Delta^{(i)}_k$,
  plus $\gamma T$, plus detection-delay and false-alarm terms. With $\delta$ a known lower bound on
  the change sizes and $\gamma$ tuned with $M$ (Corollary 1): $O(\sqrt{MKT\log T})$. — *Source:*
  [CWKX19, Algorithm 2, Assumption 1, Theorem 1, Corollary 1]. — *Settles:* change detection plus
  forced exploration reaches the minimax order, given $M$ and a lower bound on change sizes.

- **K135.** [published] **GLR-klUCB (Besson–Kaufmann–Maillard–Seznec): problem-dependent bound
  without knowing $\Upsilon_T$.** Rewards in $[0,1]$; kl-UCB combined with the Bernoulli GLR
  change-point test (no lower bound on change sizes needed), forced exploration at an increasing rate
  $\alpha_k$ after the $k$-th detection, global or local restarts. Under Assumption 4 (consecutive
  breakpoints separated by at least twice a detection delay $d^{(k)}$ of order
  $\frac{A}{\alpha_k(\Delta^{c,(k)})^2}\beta(\cdot,\delta)$, with $\Delta^{c,(k)}$ the largest change of
  a mean at breakpoint $k$), Theorem 5 bounds the regret (global restart) by
  $(A+1)\Upsilon_T\delta T + A\delta T + \alpha_{\Upsilon_T+1}T + \sum_{k}\sum_{a:\Delta^{(k)}_a>0}\big[\min\{\Delta^{(k)}_a(\tau^{(k+1)}-\tau^{(k)}),\ \Delta^{(k)}_a d^{(k)}\} + \frac{\Delta^{(k)}_a\ln(\tau^{(k+1)}-\tau^{(k)})}{\mathrm{kl}(\mu^{(k)}_a,\mu^{(k)}_{*})}\big] + O(\ln T)$
  (bracket reconstructed from the garbled extraction and the proof of Corollary 6). With
  $\alpha_k=\alpha_0\sqrt{kA\ln T/T}$, $\delta = T^{-\gamma}$, $\gamma\in(1/2,1]$ (Corollary 6):
  $R_T = O\big((1+\gamma)\frac{\sqrt{\Upsilon_TAT\ln T}}{(\Delta^{change})^2} + \sum_k\sum_a\frac{\Delta^{(k)}_a\ln T}{\mathrm{kl}(\mu^{(k)}_a,\mu^{(k)}_*)}\big)$,
  hence $O(\sqrt{\Upsilon_TAT\ln T}/(\Delta^{change})^2)$, without knowledge of $\Upsilon_T$. The
  authors note that the $(\Delta^{change})^{-2}$ factor "may come from a limitation of the current
  analysis", which requires every breakpoint to be detected; footnote 3 reports a mistake in the
  analysis of CUSUM-UCB [Liu–Lee–Shroff 2018] (Hoeffding applied with a random number of
  observations). — *Source:* [BKMS22, Section 1, Assumption 4, Theorem 5, Corollary 6 and its proof
  (Section 5.2), footnote 3, Appendix D (Theorem 12, local restart)] (arXiv v2). — *Settles:* a
  per-segment Lai–Robbins (kl) term plus a $\sqrt T$ detection term, with unoptimised constants.

- **K136.** [published] **Minimax lower bounds with $N$ changes.** (i) Gaussian rewards of variance
  $\sigma^2$, $A$ arms, at most $N_T$ changes, $T$ divisible by $N_T+1$: for every algorithm there is
  an instance with $R_T\ge\frac{\sigma}{27}\sqrt{(A-1)T(N_T+1)}$ [HGBV25, Theorem 2]. (ii) Bernoulli
  rewards, $K\ge3$ arms, $N$ segments, $T\ge M_1N(K-1)^2/K$ with $M_1=1/\log(4/3)$: worst-case regret
  $\ge M_2\sqrt{NKT}$ for a numerical $M_2$ (given in the theorem as a function of $\log(4/3)$; garbled
  in the extraction) [ZWVL20, Theorem 5.1]. Both constructions fix the change times in advance
  (equal-length segments; only which arm becomes best is hidden), so the bounds hold even for a
  learner told the change times ([HGBV25, Section II] says so for (i)). Upper bounds $\tilde O(\sqrt{KNT})$ without
  knowledge of $N$: K131, K132, K135, K137. — *Source:* [HGBV25, Section II, Theorem 2, Appendix A];
  [ZWVL20, Section 5, Theorem 5.1]. — *Settles:* the minimax order $\sqrt{KNT}$ up to logs; the
  constant is open.

- **K137.** [published] **Detection-augmented bandits (DAB) and an "instance-dependent" lower bound
  with an open conjecture (Huang–Gerogiannis–Bose–Veeravalli).** (i) Theorem 1: Gaussian rewards of
  variance $\sigma^2$, $A$ arms; if a procedure has $R_T\le cT^p$ ($p\in[0,1)$) on every PS-MAB with at
  most $N_T$ changes, then on the instance with means $(\Delta,0,\dots,0)$ (in the proof this
  instance is stationary; the class requires gaps $\ge\Delta$)
  $R_T\ge\frac{\sigma^2}{2\Delta}(N_T+1)(A-1)\big[\log\frac{\Delta}{8c}+(1-p)\log T-\log(N_T+1)\big]$,
  i.e. $\Omega(AN_T\log(T/N_T))$ (the $\log\frac\Delta{8c}$ term is read from eq. (38) of the
  proof). The authors write that they "suspect that the instance-dependent bound is loose and
  unachievable; settling this conjecture remains an open question", and that known algorithms reach
  $\sqrt{N_TAT\log T}$ but not this bound. (ii) Theorem 3 (modular upper bound): any stationary
  algorithm $\mathcal B$ and any change detector $\mathcal D$ with false-alarm and missed-detection
  levels $\delta_F,\delta_D$, combined with forced exploration $\alpha_k$ (samples not passed to
  $\mathcal B$) and global restarts, give under a separation condition (10)
  $R_T\le CTA(N_T+1)\delta_F + CTN_T\delta_D + (N_T+1)R_{\mathcal B}(T/(N_T+1)) + C\sum_kd_k + C[\bar\alpha T+(N_T+1)A]$;
  with GLR or GSR detectors and $\alpha_k\simeq\sqrt{Ak\log T/T}$ this is
  $O(\sqrt{AN_TT\log T})$ without knowing $N_T$. — *Source:* [HGBV25, Section II (eq. (2), Theorems
  1–2 and the paragraph after them), Theorem 3, Section III.C, Section VI, Appendix A (eqs.
  (30)–(39))] (arXiv v3, preprint submitted to IEEE TIT). — *Settles:* nothing on the exact constant;
  states the open question of the right instance-dependent bound (see the status of D29 below).

- **K138.** [published] **Significant shifts (Suk–Kpotufe).** Rewards in $[0,1]$, gap
  $\delta_t(a) := \max_{a'}\mu_t(a')-\mu_t(a)$. Arm $a$ has significant regret on $[s_1,s_2]$ if
  $\sum_{t=s_1}^{s_2}\delta_t(a)\ge\sqrt{K(s_2-s_1)}$; a significant shift $\tau_{i+1}$ is the first time
  every arm has had significant regret on some subinterval of $[\tau_i,\tau]$ (Definition 1);
  $\tilde L$ such shifts, $\tilde L\le S\le L$ ($S$ best-arm switches). The META procedure has
  $R\le C\log^3(T)\sum_{i=0}^{\tilde L}\sqrt{K(\tau_{i+1}-\tau_i)}$ (Theorem 1), hence
  $\le C\log^3(T)\sqrt{(\tilde L+1)KT}$ (Corollary 1) and $\le C\log^3(T)(\sqrt{KT}+(KV)^{1/3}T^{2/3})$
  with $V := \sum_{t\ge2}\max_a|\mu_t(a)-\mu_{t-1}(a)|$ (Corollary 2), without knowledge of
  $\tilde L$, $V$ (doubling trick for $T$, Proposition 2). An oracle playing uniformly the arms still
  safe gets $\log(K)\sum_i\sqrt{K(\tau_{i+1}-\tau_i)}$ (Proposition 1). Open problem stated: adaptive
  switching regret $\sqrt{ST}$ for all $S$ in general [Foster et al. 2020] (footnote 1 and Section
  1.1). — *Source:* [SK22, Definition 1, Proposition 1, Theorem 1, Corollaries 1–2, Proposition 2,
  Section 1]. — *Settles:* the minimax-type rate need only count shifts that leave no safe arm.

- **K139.** [published] **ArmSwitch: regret in the number of best-arm switches (Abbasi-Yadkori–György–Lazić).**
  $K$-armed non-stationary stochastic bandit, horizon $N$, $S$ changes of the identity of the optimal
  arm (the means may change much more often). ArmSwitch with $\delta=1/N$ has
  $\mathbb E R_N\le\mathrm{Const}\sqrt{K(S+1)N}\cdot\mathrm{polylog}(KN)$ ($\sqrt{K(S+1)N\log^2(KN)}$ as read
  in the extracted text; abstract: $\tilde O(\sqrt{KN(S+1)})$), without knowledge of $S$. — *Source:*
  [AGL23, Abstract, Section 3.3, Theorem 3.1] (arXiv v3). — *Settles:* the $\sqrt{KST}$ rate in
  terms of best-arm switches, prior-free.

- **K140.** [published] **Smooth non-stationarity and gap-dependent rates in safe environments (Suk).**
  (i) Hölder gap environments $\Sigma(\beta,\lambda)$: for each arm, $\delta_t(a) = f(t/T)$ with $f$
  $(\beta,\lambda)$-Hölder (Definition 2). For every algorithm some environment in $\Sigma(\beta,\lambda)$
  has $R\ge\Omega(\min\{\sqrt{KT}+T^{\frac{\beta+1}{2\beta+1}}\lambda^{\frac1{2\beta+1}}K^{\frac\beta{2\beta+1}},\ T\})$
  (Theorem 1; [Jia et al. 2023, Theorem 3.4] for integer $\beta$, $K=2$, $\lambda=1$), matched up to
  logs by META without knowing $\beta,\lambda$ (Theorem 2, Corollary 3). (ii) Gap-dependent rates: the
  abstract states that faster gap-dependent rates "are long known to be impossible in general
  (Garivier and Moulines, 2011)". In safe environments (Definition 5: some arm never accumulates
  significant regret against any shrinking arm set), randomized successive elimination attains, with
  probability $\ge1-1/T^2$, $C_5\log T + \sum_{i}\sum_{t\in[t_{i-1},t_i)}\mathbb E_{a\sim\mathrm{Unif}(S_t)}\delta_t(a)$
  (eviction times $t_i$, safe sets $S_t$; Theorem 7); this rate is at most
  $C_3^2\sum_{\ell=1}^L\sum_{a:\delta_\ell(a)>0}\log(T)/\delta_\ell(a)$ (the "restarting oracle"
  rate, Theorem 5) and at most $C_5\sqrt{KT\log T}$ (Theorem 6), and is minimax over environments
  where it is $\le R$ (Theorem 8). An environment in $\Sigma(\beta,\lambda)$ is safe when the maximal
  derivatives satisfy $\max_n\lambda_n\le K/T$; for $\lambda>K/T$ the minimax regret is
  $\Omega(\sqrt{KT})$ (Theorem 9). — *Source:* [Suk24, Abstract, Definitions 2, 4, 5, Theorems 1–2,
  5–9, Section 6.4] (arXiv v2, preprint). — *Settles:* logarithmic (even faster) problem-dependent
  rates are reachable only in environments without a significant shift.

- **K141.** [published] **Satisficing regret: $\Theta(L\log T)$ with $L\ge2$ segments.** Threshold
  $S$, satisficing regret $\mathbb E\sum_t(S-\mu_t(a_t))_+$, 1-sub-Gaussian noise, realizability (each
  segment has an arm with mean $>S$). On the class $\mathcal E_{L,\Delta}$ (two arms, unit-variance
  Gaussian, segment means $(S+\Delta,S-\Delta)$ or $(S-\Delta,S+\Delta)$): $\inf_\pi\sup R^S_T\gtrsim L\log(\Delta^2T/L)/\Delta$
  for $L\ge3$, $\Delta^2T\ge L$ (Theorem 1) and $L\ge2$, $\Delta^2T\ge13L$ (Theorem 2), by a Fano method
  with a post-interaction reference; their Algorithm 1 has
  $R^S_T\lesssim\sum_{\ell}\sum_{a:\mu_{a,\ell}<S}(\frac1{\Delta_{a,\ell}}+\frac{\Delta_{a,\ell}}{(\Delta^*_\ell)^2})\log T$
  (Theorem 3), whereas $L=1$ allows $\Theta(1)$. Constants are not tracked ($\lesssim$). — *Source:*
  [ZZX26, Abstract, Section 2 (eq. (2), Assumption 1), Theorems 1–3] (arXiv v2). — *Settles:* under
  a satisficing criterion, piecewise stationarity costs exactly order $L\log T$ (a $\log T$
  problem-dependent regime, unlike the dynamic regret of K128–K129).

### L. Best of both worlds and corruption

- **K142.** [published] **SAO** (Bubeck–Slivkins), $K$ arms, rewards in $[0,1]$, horizon $n$ known.
  In expectation: adversarial regret $\mathbb E[R_n]\le O(\sqrt{nK}\,\log^{3/2}(n)\log K)$ and
  stochastic pseudo-regret $\mathbb E[\bar R_n]\le O((K/\Delta)\log^2(n)\log K)$, $\Delta$ the
  minimal gap [BS12, Theorem 1.1]; high-probability versions with explicit constants (for
  $\beta = 10Kn^3/\delta$: $\bar R_n\le 260K(1+\log K)\log^2(\beta)/\Delta$) [BS12, Theorem 4.2];
  for $K=2$ and an oblivious adversary, $O(\sqrt n\log^2 n)$ and $O(\log^3(n)/\Delta)$
  [BS12, Theorem 3.1]. The paper has no lower bound for the combined problem; it asks whether the
  polylog factors can be removed in both regimes at once, and says a lower bound would show that the
  stochastic/adversarial trade-off differs from the explore/exploit one [BS12, Section 1 (open
  questions)]. — *Source:* [BS12, Theorems 1.1, 3.1, 4.2 and the open questions] (arXiv v1).
  — *Settles:* first algorithm with polylogarithmic stochastic and $\tilde O(\sqrt{nK})$ adversarial
  regret simultaneously; constants and log powers far from optimal.

- **K143.** [published] **Impossibility for high-probability or adaptive-adversary regret**
  (Auer–Chiang). Let $\alpha<1$, $\epsilon>0$, $\beta<2$, $C>0$, and let a player have pseudo-regret
  $\overline R_{\mathrm{sto}}(n)\le C(\log n)^\beta$ on every stochastic two-armed problem with gap
  $\Delta = 1/8$. Then for $n$ large enough there is an oblivious adversarial two-armed problem on
  which $R_{\mathrm{obl}}(n)\ge n^\alpha/8-4\sqrt{n\log n}$ with probability at least
  $1/(16n^\epsilon)-2/n^2$, and an adaptive adversarial problem with
  $\mathbb E[R_{\mathrm{ada}}(n)]\ge n^{\alpha-\epsilon}/128-3\sqrt{n\log n}$ [AC16, Theorem 2].
  Their algorithm SAPO (horizon $n$ known) gets, with probability $1-\delta$,
  $T_i(n)\le C_{\mathrm{sto}}\log(n/\delta)/\Delta_i^2$ on stochastic problems (under a condition
  on the gaps) and adversarial pseudo-regret $C_{\mathrm{adv}}K\sqrt{n\log(n/\delta)}+\delta n$
  [AC16, Theorem 3]. — *Source:* [AC16, Theorems 2–3] (arXiv v1, COLT 2016). — *Settles:*
  best-of-both-worlds with $\log n$ (even $(\log n)^{2-}$) stochastic regret is possible only for
  **pseudo-regret** (oblivious adversary in expectation); every D30-type result must be stated for
  that criterion.

- **K144.** [published] **Tsallis-INF** (Zimmert–Seldin): online mirror descent / FTRL on the simplex
  with the $\tfrac12$-Tsallis regulariser, anytime, no knowledge of the regime. With reduced-variance
  (RV) loss estimators and $\eta_t = 4\sqrt{1/t}$: in every adversarial problem,
  $\mathrm{Reg}_T\le 2\sqrt{KT}+10K\log(T)+16$ (pseudo-regret); and if the pseudo-regret satisfies the
  $(\Delta,C,T)$ **self-bounding constraint**
  $\mathrm{Reg}_T\ge\mathbb E[\sum_{t\le T}\sum_{i\ne i^\star}w_{t,i}\Delta_i]-C$ with a vector
  $\Delta\in[0,1]^K$ having a **unique** zero entry $i^\star$, then
  $\mathrm{Reg}_T\le\sum_{i\ne i^\star}\frac{\log(T)+3}{\Delta_i}+28K\log(T)+\frac{2}{\Delta_{\min}}+\frac32\sqrt K+32+C$,
  and for $C$ above a threshold
  $\mathrm{Reg}_T\le 2\sqrt{(\sum_{i\ne i^\star}\frac{\log(T)+3}{\Delta_i}+\frac2{\Delta_{\min}})C}+28K\log(T)+\frac32\sqrt K+32$
  [ZS21, Theorem 1 (RV case); the large-$C$ display is partly garbled in the text extraction, the placement of $C$ under the root is read from the dimension and from Corollary 8]. Stochastic and stochastically constrained adversarial losses
  (fixed gaps, unique best arm) satisfy the constraint with $C=0$ [ZS21, Section 2]. The stochastic
  leading term $\sum_i\log T/\Delta_i$ is compared with Bernoulli losses of means $\frac12+\Delta_i$,
  for which the Lai–Robbins constant satisfies
  $\lim_{\|\Delta\|\to0}(\sum_i 1/\Delta_i)^{-1}\liminf_t \mathbb E[\mathrm{Reg}_t]/\log t\ge\frac12$:
  "optimal within a multiplicative factor of 2" [ZS21, Section 4.1 and Appendix A]. The adversarial
  constant 2 is within a factor less than 15 of the minimax lower bound [ZS21, Section 4.1].
  — *Source:* [ZS21, Theorem 1, Section 2, Section 4.1, Appendix A] (arXiv v6). — *Settles:* order
  optimality in both regimes for pseudo-regret; the stochastic constant is $\sum_i 1/\Delta_i$ (no
  divergence), i.e. a factor 2 above the Lai–Robbins constant only for Bernoulli means near $\frac12$.

- **K145.** [published, open problems stated by the authors] [ZS21] leaves open (i) "whether it is
  possible to close the remaining factor 2 gap between the upper and lower gap-dependent asymptotic
  regret bounds, either by improving the upper bound in the stochastic regime or deriving a tighter
  lower bound for the adversarial regime with a self-bounding constraint" [ZS21, Conclusion], already announced as "close the gap or prove that it is impossible to do so without
  compromising on the adversarial guarantees" [ZS21, Section 4.1]; (ii) removing the uniqueness of
  the best arm (conjectured to be an artefact) [ZS21, Remark 2]; (iii) logarithmic regret in the
  intermediate regimes of Seldin–Slivkins (2014) [ZS21, Section 5.2 and conclusion].
  *Reviewer's remark (not in the source):* against the $\mathcal K_{\inf}$ constant on
  $\mathcal P[0,1]$ (K1) the gap is not a constant factor: by Pinsker
  $\Delta_a/\mathcal K_{\inf}(\nu_a,\mu^\star)\le 1/(2\Delta_a)$, and for Bernoulli means close to 0
  (e.g. $\mu_a=\Delta$, $\mu^\star=2\Delta$) the ratio $(1/\Delta_a)/(\Delta_a/\mathrm{kl}(\mu_a,\mu^\star))$
  tends to $+\infty$ as $\Delta\to0$. — *Source:* [ZS21, Section 4.1, Remark 2, Section 5.2, Conclusion]
  (arXiv v6). — *Settles:* the exact-constant question (D30) is open in the authors' own terms.

- **K146.** [published] **Refined Tsallis-INF analysis** (Masoudian–Seldin). Same algorithm (RV
  estimators, $\eta_t = 4/\sqrt t$): adversarial pseudo-regret
  $\le 2\sqrt{(K-1)T}+\frac12\sqrt T+14K\log(T)+\frac34\sqrt K+15$; under the $(\Delta,C,T)$
  self-bounding constraint with a unique best arm,
  $\mathrm{Reg}_T\le\sum_{i\ne i^\star}\frac1{\Delta_i}\log_+\!\big(\frac{T(K-1)}{(\sum_{i\ne i^\star}1/\Delta_i)^2}\big)+C+\dots$,
  and for large $C$ a term of order
  $\sqrt{C\sum_{i\ne i^\star}\frac1{\Delta_i}\log_+\frac{(K-1)T}{C\sum_{i\ne i^\star}1/\Delta_i}}$
  [MS21, Theorem 3 (equations (5)–(7))]; a general version for any algorithm satisfying a
  stability–penalty condition [MS21, Theorem 4]. — *Source:* [MS21, Abstract, Theorems 3–4]
  (arXiv v2 = COLT 2021). — *Settles:* the leading stochastic term of Tsallis-INF is
  $\sum_i\frac1{\Delta_i}\log\frac{T(K-1)}{(\sum_i 1/\Delta_i)^2}$ (a refinement of $\log T$ inside,
  not of the constant 1 in front).

- **K147.** [published] **Linear bandits, best of three worlds** (Lee–Luo–Wei–Zhang–Zhang). Finite
  action set $\mathcal X\subset\mathbb R^d$, losses $\langle x,\ell_t\rangle+\epsilon_t(x)\in[-1,1]$,
  unique optimal action; $c(\mathcal X,\theta)$ the value of
  $\inf_{N\ge0}\sum_{x\ne x^\star}N_x\Delta_x$ s.t. $\|x\|^2_{H(N)^{-1}}\le\Delta_x^2/2$ (the Gaussian
  Graves–Lai programme). Algorithm 1 (parameter-free, $C$ unknown) has, w.p. $1-\delta$ in the
  corrupted setting,
  $\mathrm{Reg}(T)=O\big(c(\mathcal X,\theta)\log T\log\frac{T|\mathcal X|}{\delta}+M^\star\log^{3/2}\frac1\delta+C+d\sqrt{\frac{C}{\Delta_{\min}}\log\frac{C|\mathcal X|}{\Delta_{\min}\delta}}\big)$
  [LLWZ21, Theorem 1] and $O(d\sqrt T\log(T|\mathcal X|/\delta)+C)$ [LLWZ21, Theorem 2]; Algorithm 2
  (BOTW) keeps $O(c(\mathcal X,\theta)\log T\log\frac{T|\mathcal X|}{\delta}+\dots)$ stochastically
  [LLWZ21, Theorem 6] and has adversarial regret $O(\sqrt{C_1T\log T}+\sqrt{C_1L_0})$ w.h.p.
  [LLWZ21, Theorem 7]. The dominant stochastic term is thus $c(\mathcal X,\theta)\log^2T$ with an
  unspecified constant ("nearly instance-optimal"). — *Source:* [LLWZ21, Section 3, Theorems 1, 2,
  6, 7] (arXiv v3 = ICML 2021). — *Settles:* instance-dependent (Graves–Lai-type) structure with
  adversarial robustness is achievable up to a $\log T$ factor and constants, with additive $C$.

- **K148.** [published] **The $\log^2T$ is unavoidable for high-probability robustness**
  (linear bandits with Bernoulli-type noise, $\|\theta\|\le\frac14$, $\|x\|\le1$). For any
  $\gamma\in(0,1)$: if an algorithm has pseudo-regret at most
  $c_{\mathrm{reg}}\,c(\mathcal X,\theta)\frac{1-\gamma}{\log(4/\Delta_{\min})}(\log T)^2$ with
  $c_{\mathrm{reg}}=\gamma/256$ in stochastic environments for all large $T$, then there is an
  adversarial environment where, with probability at least $\frac14T^{-\gamma/4}$, its regret is at
  least $\frac16T^\gamma\Delta_{\min}$ [LLWZ21, Theorem 27, Appendix D]. — *Source:* [LLWZ21,
  Appendix D, Theorem 27] (arXiv v3). — *Settles:* with a **high-probability** adversarial guarantee
  even an $O(c\log^2T)$ stochastic bound with a small constant is impossible; it says nothing about
  expected pseudo-regret (compare K143).

- **K149.** [published] **Corruption model and multi-layer elimination** (Lykouris–Mirrokni–Paes
  Leme). Rewards are drawn stochastically, then altered by an adaptive adversary;
  $C:=\sum_t\max_a|r^t(a)-r^t_S(a)|$ (the corrupting adversary does not see the arm drawn at round $t$, as described by [WZLL24, Section 2] and [Ito21, Section 2]).
  Known $C$: active arm elimination with widened intervals [LMP18, Theorem 1]. Unknown $C$:
  Multi-layer Active Arm Elimination Race has, w.p. $1-\delta$, regret
  $O\big(\sum_{a\ne a^\star}\frac{K C\log(KT/\delta)+\log T}{\Delta(a)}\log(KT/\delta)\big)$
  [LMP18, Theorem 3]. Lower bounds (two arms): if an algorithm has stochastic pseudo-regret
  $\le c\log(T)/\Delta$, then for any $\epsilon,\epsilon'\in(0,1)$ there are $C$ with
  $T^\epsilon<C<T^{\epsilon'}$ and a $C$-corrupted instance on which, with constant probability,
  the regret is $\Omega(C)$ [LMP18, Theorem 4]; with $c\log^{1+\alpha}(T)/\Delta$, $\alpha<1$,
  $\mathbb E[\mathrm{Reg}^+]=\Omega(T^{\epsilon-\delta})$ for all $\delta>0$ [LMP18, Theorem 5].
  — *Source:* [LMP18, Section 1 (model), Theorems 1, 3, 4, 5] (arXiv v1 = STOC 2018).
  — *Settles:* the corrupted-stochastic model; an algorithm with logarithmic stochastic regret must
  pay linearly in $C$.

- **K150.** [published] **BARBAR** (Gupta–Koren–Talwar), same corruption model, rewards in $[0,1]$,
  unique best arm, $C$ unknown, horizon $T$ and $\delta$ as parameters: w.p. $1-\delta$ the regret is
  $O\big(KC+\sum_{i\ne i^\star}\frac{\log T}{\Delta_i}\log\big(\frac K\delta\log T\big)\big)$
  [GKT19, Theorem 1], hence expected regret
  $O(K\,\mathbb E[C]+\sum_{i\ne i^\star}\frac1{\Delta_i}\log^2(KT))$; an example shows the $KC$ of
  the analysis is attained [GKT19, Section 4 and Appendix B]. **Lower bound:** for every algorithm
  and every $C\le T/2$, even with $C$ known, pseudo-regret (against the uncorrupted means)
  $\Omega(C)$ (two deterministic arms swapped with probability $\frac12$ during the first $2C$ steps)
  [GKT19, Section 5.1]. Open questions stated: close the gap between $\Omega(C)$ and $O(KC)$, and
  improve $\log^2T$ to $\log T$ [GKT19, Section 5.3]. — *Source:* [GKT19, Theorem 1, Sections 5.1,
  5.3] (arXiv v2 = COLT 2019). — *Settles:* additive (not multiplicative) dependence on $C$ for
  pseudo-regret against the true means; $\Omega(C)$ for every algorithm.

- **K151.** [published] **Corruptions inside the self-bounding regime** (Zimmert–Seldin). A
  stochastically constrained adversary with unique best arm, adaptively corrupted with total
  corruption at most $C$, satisfies the $(\Delta,2C,T)$ self-bounding constraint, because the
  pseudo-regret on the corrupted losses is at least
  $\sum_t\sum_{i\ne i^\star}\Delta_i\mathbb E[w_{t,i}]-2C$ [ZS21, Section 5.1, equation (5)]; hence
  Tsallis-INF has
  $\mathrm{Reg}_T=O\big(\sum_{i\ne i^\star}\frac{\log T}{\Delta_i}+\sqrt{\sum_{i\ne i^\star}\frac{\log T}{\Delta_i}\,C}\big)$
  [ZS21, Corollary 8], uniqueness being required before corruption only [ZS21, Remark 9]. By the
  same equation (5), the pseudo-regret against the uncorrupted means is at most $\mathrm{Reg}_T+2C$,
  i.e. $O(\sum_i\log T/\Delta_i+C)$ (combination of the two displays, made by the reviewer; [HC25,
  Section 2] states the same conversion "$R = \tilde R + O(C)$"). — *Source:* [ZS21, Section 5.1,
  equation (5), Corollary 8, Remark 9] (arXiv v6). — *Settles:* order $\sum_i\log T/\Delta_i+C$ for
  true-mean pseudo-regret, with the stochastic constant of K144 (not Lai–Robbins).

- **K152.** [published] **Optimal robustness is $\sqrt{CR}$ for regret on the corrupted losses**
  (Ito). In the adversarial regime with a $(i^\star,\Delta,C,T)$ self-bounding constraint (single
  gap $\Delta$), for experts: decreasing Hedge and algorithms with second-order bounds get
  $O(\frac{\log N}\Delta+\sqrt{\frac{C\log N}\Delta})$ [Ito21, Theorems 3–4], matching the lower
  bound [Ito21, Theorem 5]. For bandits: for any $\Delta\in(0,1/4)$, $N\ge4$, $T\ge4\log N$, $C\ge0$
  and any algorithm, there is an environment in that regime with
  $\bar R_{Ti^\star}=\Omega(\min\{\frac N\Delta+\sqrt{\frac{CN}\Delta},\sqrt{NT}\})$ [Ito21,
  Theorem 6], so Tsallis-INF ($O(\frac{N\log T}\Delta+\sqrt{\frac{CN\log T}\Delta})$) is tight up
  to a log factor [Ito21, Table 1]; whether $O(R+\sqrt{CR})$ holds for other problems is left open
  [Ito21, Section 6]. — *Source:* [Ito21, Abstract, Table 1, Section 3 (Definition 1), Theorems 5–6,
  Section 6] (arXiv v1). — *Settles:* the $C$-dependence is $\Theta(\sqrt{CR})$, not $\Theta(C)$,
  when the regret is measured on the corrupted losses (contrast K150).

- **K153.** [published] **Attacks (adversary sees the arm) cost $KC$** (Wang–Zuo–Liu–Lui–Hajiesmaili).
  Model: the learner pulls $I_t$, the adversary sees $I_t$ and the realised reward and replaces it;
  $C=\sum_t|X_{I_t,t}-\tilde X_{I_t,t}|$. For $T>KC$ and any algorithm there is an attack of budget
  $C$ forcing $\Omega(KC)$ regret [WZLL24, Theorem 1]; for consistent algorithms and a universal
  $\xi>0$, $\liminf_T(\bar R_T-\xi KC)/\log T\ge\sum_{k\ne k^\star}\frac1{2\Delta_k}$, and
  $\bar R_T=\Omega(\sqrt{KT}+KC)$ gap-free [WZLL24, Proposition 2]; with $C$ known, SE-WR has
  pseudo-regret $O(\sum_{k\ne k^\star}\frac{\log T}{\Delta_k}+KC)$ [WZLL24, Theorem 6]. — *Source:*
  [WZLL24, Section 2, Theorem 1, Proposition 2, Theorem 6] (arXiv v1; ICLR 2025 per the authors'
  camera-ready, not read). — *Settles:* the order of the $C$ term depends on the information of the
  adversary: $C$ (corruption) versus $KC$ (attack).

- **K154.** [published] **Exact first-order constant under stochastic (Huber) corruption**
  (Agrawal–Mathieu–Basu–Maillard). At each pull the learner observes, with probability $1-\varepsilon$,
  a sample of the arm's law and otherwise a sample of an arbitrary (possibly unbounded) law,
  $\varepsilon\in(0,\frac12)$ known. With
  $\mathrm{KL}^\varepsilon_{\inf}(\eta,x;\mathcal L):=\min_{H,H',\kappa}\{\mathrm{KL}(\eta\odot_\varepsilon H,\kappa\odot_\varepsilon H'):\kappa\in\mathcal L,\ m(\kappa)\ge x\}$
  ($\eta\odot_\varepsilon H := (1-\varepsilon)\eta+\varepsilon H$; non-strict inequality, to be
  translated), every algorithm uniformly good against all corruption sequences satisfies
  $\liminf_T\frac1{\log T}\sup_{\mathbf H}\mathbb E[N_a(T)]\ge1/\mathrm{KL}^\varepsilon_{\inf}(\mu_a,m^\star(\mu);\mathcal L)$
  [AMBM24, Definition 1, Theorem 1]. For unit-variance Gaussian arms, logarithmic regret requires
  the means to be separated by more than $\Delta_{\min}:=2\Phi^{-1}(\frac1{2(1-\varepsilon)})$
  [AMBM24, Lemma 2, Definition 3]; the median-based index policy CRIMED
  ($I_a(n)=N_a(n)\,\mathrm{kl}^\varepsilon_{\mathcal G}(\mathrm{Med}(\hat\mu_a(n))-\Delta_{\min},\mathrm{Med}_\star(n))+\log N_a(n)$,
  pull the argmin, after $N_{\min}=o(\log T)$ forced pulls; horizon-dependent) satisfies
  $\mathbb E[N_a(T)]\le N_{\min}+\frac{\log T}{\mathrm{kl}^\varepsilon_{\mathcal G}(m(\mu_a),m^\star(\mu))-2\delta(\Delta_a+\delta+\Delta_{\min})}+O((\log T)^{0.99})$
  with $\delta^2=(\log(1+\log(1+\log T)))^{-1}$ [AMBM24, Algorithm 1, Theorem 2], hence
  $\limsup_T\mathbb E[N_a(T)]/\log T\le1/\mathrm{kl}^\varepsilon_{\mathcal G}$ when every
  $\Delta_a>\Delta_{\min}$ [AMBM24, Corollary 4]. — *Source:* [AMBM24, Sections 2–3, Theorems 1–2,
  Corollary 4, Lemma 2] (arXiv v1 = ALT 2024). — *Settles:* in the proportion-$\varepsilon$
  corruption model the first-order constant is known exactly for Gaussian arms (the corruption
  changes the constant, it is not an additive cost).

- **K155.** [published] **BARBAT** (Hu–Chen): epoch lengths $N_m=K\lambda_m2^{2(m-1)}$ in place of
  BARBAR's; for the pseudo-regret against the true means,
  $R(T)=O\big(C+\sum_{\Delta_k>0}\frac{\log(T)\log(KT)}{\Delta_k}+\frac{K\log(1/\Delta)\log(K/\Delta)}{\Delta}\big)$
  [HC25, Theorem 1], i.e. $\Omega(C)$ (K150) is matched up to a logarithmic factor on the stochastic
  term, without FTRL and without uniqueness of the best arm [HC25, Abstract, Table 1]. — *Source:*
  [HC25, Abstract, Section 2, Theorem 1, Table 1] (arXiv v2, NeurIPS 2025 per arXiv comments).
  — *Settles:* the $K$ factor of BARBAR on $C$ is removable for elimination-type algorithms.

- **K156.** [published] **"Asymptotically optimal" in the BOBW literature means order optimal.**
  TS-Prod (linearised $\tfrac12$-Tsallis FTRL, incentive-compatible) has adversarial regret
  $O(\sqrt{KT})$ and stochastic regret
  $O(\sum_{i\ne i^\star}\frac{\log T}{\Delta_i}+\frac{K\log^2(1/\Delta_{\min})}{\Delta_{\min}}+K^{3/2})$,
  losses i.i.d. in $[0,1]$ with a unique best arm, described as "asymptotically optimal" [ZM24,
  Section 5, Theorems 3–4]; similarly the 2026 first-order algorithm of [Zha26, Theorem 4.1]
  claims $O(\sum_{i\ne i^\star}\log T/\Delta_i)$. Neither states a leading constant. — *Source:*
  [ZM24, Section 5, Theorems 3–4] (arXiv v1); [Zha26, Abstract, Section 4] (arXiv v1, 29 Oct 2026).
  — *Settles:* no paper found (searches 2023–2026) claims the Lai–Robbins or $\mathcal K_{\inf}$
  constant together with $O(\sqrt{KT})$ adversarial regret; such claims must be checked for the
  constant, not the order.

## The owner's dead ends

None yet (to be written by the owner).

## Open problems stated in the literature

Each entry quotes the source's question in our words; the status is as far as this agent read on
2026-11-14 (later work may have answered it: search before writing).

- **K57.** [published] [L18, Section 2]: is there an index strategy (index of an arm from its own
  samples and $t$, or $n-t$) that is minimax optimal, sub-UCB and asymptotically optimal?
  [L18, Section 6]: generalize ADA-UCB's results to broader noise models (exponential families;
  unknown variance). Open as far as read (roadmap D4).
- **K58.** [published] [MG17, Section 6]: (a) an anytime variant of kl-UCB++ — answered for $[0,1]$
  rewards by the anytime KL-UCB-switch (K21); (b) adding finite-time instance near-optimality in
  the sense of Lattimore (2015) — open as far as read (D4, D5); (c) general bounded laws — answered by
  KL-UCB-switch (K21).
- **K59.** [published] [CGMMS13, Sections 6.2 and 8]: finite-time optimal bounds for empirical
  KL-UCB on general bounded laws — answered by [AJK21, Proposition 4] (K10) and by the KL-UCB
  analysis of [GHMS22] (K21).
- **K60.** [published] [HT15, Section 9]: can the moment-generating-function assumption of IMED be
  weakened to finite moments $\mathbb E[X^{2+p}]$? Conjectured yes; open as far as read (D9).
- **K61.** [published] [HT14, Section 5]: does Thompson sampling with non-informative priors fail in
  other multi-parameter models; can the technique be generalized? Open as far as read; later work
  exists (not read): search first (D10c).
- **K62.** [published] [L17, Section 4]: the optimal constants for bounded kurtosis (lower and upper
  bounds); a non-parametric Thompson sampling for this class. Open as far as read (D7, D8, D10).
- **K63.** [published] [LS, Section 16.4]: "plenty of open questions" on asymptotically optimal
  strategies for non-parametric classes; the semi-bounded case is "murky"; bounded kurtosis only up
  to constants. [LS, Exercise 19.5, remark]: simultaneous near-minimax and asymptotic optimality is
  settled for finite-armed stochastic bandits (only there).
- **K64.** [published] [LS, Section 25.3, Note 1]: a practical asymptotically optimal algorithm for
  linear bandits, also near-minimax — addressed for finite linear bandits under $x^\star\ne 0$ by K31,
  and for regular structures by K28; practicality in finite time remains open (D15, D16).
- **K65.** [published] [LS, Section 36.5, Note 2]: characterize the conditions under which Thompson
  sampling is close to optimal. Open (D6, D10).
- **K66.** [published] [JZ20, Section 6 and appendix "Future work"]: (a) an algorithm asymptotically
  optimal and no worse than UCB for every finite class (answered for one class $\mathcal F^{code}$ in
  its appendix, open in general); (b) asymptotic optimality with the standard worst-case regret for
  linear bandits; (c) the optimal number of pulls of non-informative arms; (d) avoiding forced
  sampling for linear and Lipschitz structures (D14, D16).
- **K67.** [published] [DSK20, end of Section 3]: characterize the problems on which
  structure-adaptive algorithms adapt at small horizons ("the most obvious open problem for structured
  bandits"); [DSK20, Section 4]: structure-adapted concentration inequalities (D16).
- **K68.** [published] [KLVS21, after Theorem 5]: is the assumption $x^\star\ne 0$ necessary for the
  asymptotic optimality of IDS? (D16).
- **K69.** [published] [JXSXG21, Section 7]: is MOTS (clipped Gaussian) both minimax and
  asymptotically optimal? (D6).
- **K70.** [published] [AMS09, Section 1]: the conjecture that knowing the horizon significantly
  reduces the risk — answered by [SA11] (K33).
- **K71.** [published] [CHK18, title and Section 1]: the open problem of [BK96] (an asymptotically
  optimal policy for normal populations with unknown means and variances) — answered by [HT14,
  Theorem 1] (K14) and [CHK18, Theorem 4] (K15).

## Conjectures

None of the owner yet. Conjectures of the literature are listed with the open problems (K60, K70).

## Directions judged uninteresting

None yet (to be written by the owner).
