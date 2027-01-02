# Roadmap: transfer learning in bandits from historical data

| | |
|---|---|
| Status | **paused** by its owner, 2027-01-02 (no new papers; Lean formalisation and revisions of existing papers continue) |
| Owner | Adrien Prevost (GitHub: prevostad) |
| Written | 2026-11-13, with AI assistance (Claude); migrated from `programmes/TransferBandits/PROGRAMME.md` by Claude on 2026-11-14; direction D8 added on 2026-11-14 at the owner's request |
| KNOWN.md | [KNOWN.md](KNOWN.md): reviewed by the owner on 2026-11-14 (published results only) |
| Domain | `stochastic-bandits` (see roadmaps/README.md, "Domains") |
| Parent | [StochasticBandits](../StochasticBandits/ROADMAP.md): a sub-roadmap, for navigation only (owner, 2026-11-30); it keeps its own conventions, KNOWN.md and setting paper |
| arXiv class | `math.ST` (secondary `stat.ML`) |

## Motivation

Before a bandit is deployed, there are often historical observations of the same arms, collected
by an earlier decision process whose policy is unknown and whose environment may have drifted.
How much can these data reduce the regret, which algorithms exploit them optimally, and what
happens when the assumed bound on the drift is wrong?

## Pinned conventions

- **Target.** $K$ arms with reward distributions $\nu_k$ on $[0,1]$, means $\mu_k$; arm 1 optimal
  in examples, $\mu^\star := \max_k \mu_k$; regret and counts $N_k(T)$ as in LML.
- **Source.** Before the game, for each arm $k$ the learner receives the first $N'_k$ observations
  of an i.i.d. sequence from an unknown $\nu'_k$ with mean $\mu'_k$. The sizes $N'_k$ are chosen by
  an arbitrary, possibly data-dependent strategy, so they may be random.
- **Drift.** Known constants $L_k$ with $\mu_k - \mu'_k < L_k$ (one-sided condition; the two-sided
  condition $|\mu_k - \mu'_k| < L_k$ reduces to it, see below). Direction D8 replaces it by a
  condition $d(\nu_k,\nu'_k)<L_k$ between laws; a paper of D8 states its $d$.
- **Consistency** is the notion of arXiv:2610.21582; a paper that uses another notion says so.
- **Asymptotics** are in the horizon $T$, with the source sizes possibly depending on $T$
  (for example $\mathbb E N'_k / \log T \to$ a limit); each paper states its regime.
- **Lean.** Same conventions as the BatchedBandits roadmap (LMLExplore's Bandits roadmap). The
  source is modelled as reward stacks read before round 0, so that LML's chain rule for the KL
  divergence of histories applies to the pair (source, online game).

## Definitions

| Object | Convention | Planned Lean name |
|---|---|---|
| source data | per arm, a size $N'_k$ (random, chosen by a strategy) and the first $N'_k$ values of an i.i.d. stack from $\nu'_k$, read before round 0 | `Incognita.TransferBandits.Source` |
| transfer learner | an LML algorithm whose initial state is the source data | `Incognita.TransferBandits.TransferAlgorithm` |
| drift condition | $\mu_k - \mu'_k < L_k$ for every arm | `Incognita.TransferBandits.DriftBound` |
| consistency | the notion of arXiv:2610.21582, copied from the paper | `Incognita.TransferBandits.IsConsistent` |

## What is known

**Published.**

- A. Prevost, T. Mathieu, O.-A. Maillard, *Asymptotically Optimal Problem-Dependent Bandit
  Policies for Transfer Learning*, ACML 2025 (PMLR 304; arXiv:2509.19098): Gaussian rewards,
  deterministic source sizes; problem-dependent lower bound and an asymptotically optimal policy.
- A. Prevost, T. Mathieu, W. Radji, O.-A. Maillard, *Transfer Learning in Bandits from Unknown
  Adaptive Policies: Problem-Dependent Lower and Upper Bounds* (arXiv:2610.21582, 2026):
  rewards in $[0,1]$, random source sizes as above. An asymptotic problem-dependent lower bound;
  the algorithm KL-UCB-Transfer, which combines source and online data and has logarithmic regret
  with an improved leading constant whenever $\mu'_a < \mu^\star - L_a$, and the KL-UCB guarantee
  otherwise; its regret matches the lower bound when the source sizes concentrate. The lower
  inequalities $\mu'_k - L_k < \mu_k$ play no role (reduction to the one-sided condition, with the
  same bounds). Under misspecification of the condition, three regimes: improvement, degraded
  logarithmic bound, loss of guarantee.

Nothing of this is formalised yet.

## Known results to formalise

F0, the setting paper, is the only known result written as a paper of its own; the other items,
kept for their numbers, are served or closed (owner, 2026-12-07; `roadmaps/README.md`, item 6).

- **F0. The setting** (kind `definitions`): the Definitions above.
- **F1.** The lower bound and the upper bound of KL-UCB-Transfer from arXiv:2610.21582, with the
  reduction from two-sided to one-sided drift. Start with the elementary lemmas they rest on
  (inequalities on positive parts such as $(a_+ - b_+) \le (a-b)_+$, the decomposition of the KL
  divergence of the history into a source phase and an online phase).
- **F2.** *Closed (2026-12-07, owner): no new papers of known results (owner, 2026-12-07). The owner's published result (K1): a paper that uses it cites it.* The Gaussian results of the ACML paper, if they are not special cases of F1 (check first).
- **F3.** *Closed (2026-12-07, owner): no new papers of known results (owner, 2026-12-07); LMLExplore has KL-UCB for rewards in $[0,1]$ with the Bernoulli divergence (`LMLExplore.Bandits.klucb`), and $\mathcal K_{\inf}$ on $[0,1]$ is in the library (P000).* KL-UCB itself on $[0,1]$ if it is not in LMLExplore at the pinned version (check its
  `KLUCB` module and the Bandits roadmap, Layer 3, and follow its names).

## Open directions

- **D1. Random source sizes: is the quantity of the upper bound the right one?** Notation of P008:
  $\mathcal K_a:=\mathcal K_{\inf}(\nu_a,\mu^\star)$, $\mathcal K'_a:=\mathcal K_{\inf}(\nu'_a,\mu^\star-L_a)$ (K2 and
  K3 write $\mu_1$ for $\mu^\star$), and $N'_a$ the source size of arm $a$ at horizon $T$. Let $a$ be a suboptimal
  arm with $\mu'_a<\mu^\star-L_a$. The lower bound (K2, and P008 for every source strategy with
  $\mathbb E N'_k<\infty$) sees the sizes only through their mean:
  $\liminf_T\mathbb E[N_a(T)]/\ln T\ge\liminf_T(1-\mathcal K'_a\,\mathbb E[N'_a]/\ln T)_+/\mathcal K_a$, while
  KL-UCB-Transfer has $\mathbb E[N_a(T)]\le\mathbb E[(\ln T-N'_a\mathcal K'_a)_+]/\mathcal K_a+o(\ln T)$ (K3), larger
  by Jensen's inequality when $N'_a$ fluctuates on the scale $\ln T$. **Conjecture of the owner (2026-12-05): K2 is
  not tight, and the quantity of K3 is the right one**: every learner of the consistency class of K2 (or of one of
  the four drift sets of P008; the paper says which, and adds a hypothesis such as that of K7(a) if one is
  needed), every pair $(\nu,\nu')$ of the class and every source strategy with $\mathbb E N'_k<\infty$ for every
  arm satisfy
  $\liminf_T\mathbb E[N_a(T)]/\ln T\ge\liminf_T\mathbb E[(1-\mathcal K'_aN'_a/\ln T)_+]/\mathcal K_a$.
  K7(a) is an instance, for a learner whose restriction to "no source data" is consistent (automatic
  in the classes of P008, which allow the size rule $N'\equiv0$): with $N'_a=T$ with probability
  $\varepsilon\in(0,1)$ and $N'_a=0$ otherwise, the right-hand side is $(1-\varepsilon)/\mathcal K_a$,
  while the bound of P008 gives $0$ (K2 does not apply: $\mathbb E[N'_a]/\ln T\to\infty$). In this
  order: (a) sizes drawn independently of the source data (the size rule uses only its
  randomisation, as in K7(a)); (b) sizes that depend on the source values (P008, open question
  `oq:fluctuations`: a change of measure conditional on the source data sees the fluctuations, but under the
  alternative the size rule changes the law of the sizes). Answer: the inequality with a proof, for a stated class
  of size rules (with K3, KL-UCB-Transfer is then asymptotically optimal for them); or a learner of the class whose
  $\liminf_T\mathbb E[N_a(T)]/\ln T$ is below the right-hand side for some instance and some size rule, which
  refutes the conjecture.
- **D2. Boundary.** The case $\mu'_a = \mu^\star - L_a$ with $\mathbb E N'_a / \log T \to \infty$.
- **D3. Intermediate severe regime.** Source sizes of the optimal arm of order $\log T$.
- **D4. Several sources.** Optimal and robust aggregation of several sources with different drifts.
- **D5. Unknown drift.** Adaptivity to $L_k$: what is the price of not knowing it, and is there a
  learner that is never worse than KL-UCB and matches the known-$L$ bound when $L$ is right? A
  learner consistent for every $L$ gains nothing (KNOWN K7(b)): the question is about weaker
  requirements, for example a learner consistent for one fixed $L$ that also adapts to a smaller
  true drift.
- **D6. Other models.** One-parameter exponential families, Gaussians with unknown variance.
- **D7. Non-asymptotic bounds** with explicit dependence on the source sizes.
- **D8. Drift measured between laws, not between means.** Replace the drift condition by
  $d(\nu_k,\nu'_k) < L_k$ for a pseudo-distance (or a divergence) $d$ between laws on $[0,1]$
  fixed by the paper, for example the Wasserstein distance $W_1$, the total variation, the
  Kolmogorov distance, the Hellinger distance or $\mathrm{KL}(\nu'_k,\nu_k)$. The mean condition is
  the case $d(\nu,\nu') := |m(\nu)-m(\nu')|$ (or its one-sided version). Questions. (a) The lower
  bound: an alternative must now move the target law $\nu_a$ to some $Q$ with $m(Q)>\mu^\star$
  **and** the source law $\nu'_a$ to some $Q'$ with $d(Q,Q')<L_a$, so the cost
  $\mathbb E[N_a(T)]\,\mathrm{KL}(\nu_a,Q)+\mathbb E[N'_a]\,\mathrm{KL}(\nu'_a,Q')$ couples the two
  divergences through $d$. Identify the resulting constant (an infimum over pairs $(Q,Q')$), say
  when it splits into an online term and a source term as in the mean case (K2, K3), and compare it
  with the mean case: for instance $|m(Q)-m(Q')|\le W_1(Q,Q')$, so a $W_1$ condition with bound $L$
  restricts the pairs at least as much as the mean condition with the same $L$. (b) An algorithm
  that attains it, for example a KL-UCB-Transfer (K8) whose index uses the empirical source law
  through $d$, not only its mean, with its cost per round. (c) Which pseudo-distances give an
  improvement over KL-UCB where the mean condition gives none, and what misspecification does
  (as in K5). Answer: matching lower and upper bounds for one pseudo-distance, with a check that
  $d(\nu,\nu')=|m(\nu)-m(\nu')|$ gives back K2–K4.

## What would be an important result

A matching lower bound for random source sizes (D1), an adaptive learner (D5), the optimal
constant and an optimal algorithm when the drift is measured between laws (D8), or a formal
counterexample showing that a natural algorithm is not optimal in one of the regimes.

## Out of scope

Transfer between different action sets or contextual models, representation transfer,
meta-learning over many tasks, offline-only policy evaluation.

## Acceptance criteria for papers

1. The Main result states the source model (sizes deterministic or random, how they may depend on
   $T$), the drift condition, the consistency class and the criterion.
2. Closest known names the known result it extends and why it is not a corollary.
3. Sanity checks give one explicit (target, source, size strategy) satisfying all hypotheses.
4. A lower bound states its class of learners explicitly; an upper bound defines its algorithm
   completely.
