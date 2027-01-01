# Dossier of P021-price-of-unknown-drift, version 1

## Roadmap correspondence

- **D5 (unknown drift).** The roadmap asks: what is the price of not knowing $L_k$; is there a learner never
  worse than KL-UCB that matches the known-$L$ bound when $L$ is right; weaker requirements than consistency
  for every $L$, for example a learner consistent for one $L$ that adapts to a smaller drift.
  - Price: `thm:main`, for every graded requirement (profile). With the profile $0$ up to $L$ and $b$ beyond,
    the constant is $\max(1-b,1-cK')/\mathcal K_a$ (`cor:levels`).
  - "Never worse than KL-UCB and matching the known-$L$ bound": in probability and at first order, yes up to the
    fraction $1-b$ (Interpretation after `thm:main`). In expectation no, for any gain: `prop:paid`, `thm:exponent`.
    The limit $b\to1$ approaches the known-$L$ constant at the price $T^{b}$.
  - Consistent for $L$ and adaptive to $\ell<L$: `cor:levels`, paragraph "Adaptation to a smaller drift".
  - Worst case over the instances: `thm:worst`, `cor:worst`. One learner for both criteria: `thm:both`.
  - Price of an unknown horizon: `thm:logsize`, `cor:logsize`(iii).
- **D4 (several sources).** `thm:main` holds for $M$ independent sources with different drifts, and `cor:count` gives
  the exact cost of robustness to $q$ corrupted sources. Served in part: independent sources only.
- **D3 (source of the optimal arm of order $\log T$).** `thm:logsize` gives the exact regret exponent for $N'_{1,i}(T)=\lfloor c_i\log T\rfloor$, $M$ sources and
  any profile, for Robust-Transfer and for its version at level $\log T$, and proves that they are the least possible when $T$ is unknown, respectively known, among the learners with the
  exact constants. `cor:logsize` makes it explicit for a trusted bound $L$ (index: the larger of the empirical mean and the KL-UCB-Transfer index at level $\log t$), which is the severely misspecified regime of K5. Served in part:
  deterministic sizes only (`oq:bandit-source`).
- Not given: dependent sources; random logarithmic sizes in `thm:logsize`; a finite-time bound with the exact constant (D7); other models (D6).
- Acceptance criteria. (1) Source model, drift condition, class and criterion: Definitions `def:model`, `def:size-rule`,
  `def:drift`, `def:profile`, before `thm:main`. (2) Closest known: below, and Section `sec:related`. (3) Explicit
  (target, source, size strategy): Example `ex:constants`. (4) Class of learners in the lower bound: `def:profile`; for
  `prop:paid` and `thm:worst`(i)–(ii), every learner; for `thm:logsize`(iii)–(iv), property `eq:has`. Algorithms: Algorithm 1, Definitions `def:robust-T` and `def:handicap`.
- Conventions: the drift condition is put on the best arm only and there is no restriction on the instances. The
  drift is one-sided, except in Section `sec:worst`, where it is two-sided (declared there).

## Closest known

- **K2, K3, K8 (known $L$).** One source, $\beta=0$ up to $L$ and $1$ beyond: the constant of `thm:main` is theirs.
  Attempt to derive `thm:main` from them: KL-UCB-Transfer run at level $(1-b)\log t$ without source, and at level
  $\log t$ with source, gives two indices, and their maximum is the right index for a two-step profile. The upper bound for
  that profile then follows from the method of K3, though not from its statement. It fails for a general profile and for several sources (the infimum over
  explanations is not a maximum of two known indices), and the lower bound is not covered: K2 assumes consistency, and its
  alternative has drift at most $L$.
- **K5 (misspecified $L$).** Gives the regret of KL-UCB-Transfer when the best arm violates $L$: logarithmic for a small
  violation, no guarantee beyond. It does not treat another learner, nor a lower bound. `cor:logsize` gives the exact exponent in the severe regime, and $0$ under its mild condition $\mu'_1\ge\mu_{(2)}-L$ (consistent with K5).
  Attempt to derive `cor:logsize` from K5: its bound is infinite there, and it contains no estimate of the probability that the source is atypical.
- **K6 and INC-P016, `thm:several` (several sources, known bounds).** Constant $(1-\sum_iy_i)_+/\mathcal K_a$; this is
  `cor:count` with $q=0$. Attempt: apply it to each subset of $M-q$ sources. The lower bound does follow for each subset if the class is
  restricted to instances where the other sources are arbitrary, which is the argument of `prop:exchange` with $\beta=0$; the
  uniformity over random and unbounded sizes needs `lem:finite`. The upper bound (one learner that ignores which sources are corrupted) does not follow.
- **K7(b) (consistent for every $L$).** It is `thm:main` with $\beta\equiv0$.
- **INC-P016, `lem:change`, `lem:source-lr`, `lem:lln`.** The proof of `prop:exchange` is that of its exchange
  proposition, with $\log T$ replaced by $(1-\beta)\log T$. The other steps of (i) (a family of alternatives indexed by $s$, jumps, unbounded sizes) are not there.
- **[SAE13, Theorem 6].** A policy with regret $o(T^a)$ for $a>\alpha$ on all instances pulls $a$ at least $(1-\alpha)\log T/\mathcal K$ times. It is
  the lower bound for a constant profile without source. With source data, the exponent must vary with the instance for the source to matter: with a constant profile, $D_a=(1-\alpha)/\mathcal K_a$ for all $c$.
- **[CL24, Theorem 1].** Two Gaussian arms with gap $T^{-\beta}$; asymptotic statement of the type of `thm:worst`(i) at one drift level. `thm:worst`(i) is
  a finite-time form for every $V$, by the same method. The upper bound (iii) is not there: MIN-UCB needs a valid bound. CL24, Theorem 3 (factor $1-p$ for a class of exponent $p$) has a known bound $V$.
- **[L15, Theorems 1 and 2].** Worst-case regrets that differ with the identity of the best arm, without source. Attempt to derive `thm:worst`(iii): run
  Unbalanced MOSS with the favourite of the source as the special arm, $B_1=T^{\alpha}$. Corollary 3(2) there, $R_{\mu,i^*}\le\min_i(n\Delta_i+252B_i)$, applied to the
  favourite, gives $252T^\alpha+T(2V+2\sqrt{\log T/n})$, and the other part of the bound is $252\,B_{i^*}$. So the **bound (iii) alone can be derived from [L15]**, even without the logarithm.
  `thm:both` cannot: Unbalanced MOSS does not have the constants $(1-b)/\mathcal K_a$.
- **[GHMS22, Theorems 1 and 2].** Optimal constant and optimal worst case by one algorithm, without source data. The switch of indices in `eq:B` is theirs (with a threshold $(\log T)^2$ instead of a power of $T$).
  Attempt to derive `thm:both`: run KL-UCB-Switch. It has the constant $1/\mathcal K_a$ and ignores the source; the level $(1-b)\log T$, the handicap and the source term are needed.
- **[FG24, Theorem 1].** Tail exponents of optimal algorithms for exponential families, without source data. The ratio of divergences is the same as in
  `thm:exponent`. A tail exponent $r$ at level $\log T$ becomes $(1-b)r$ at level $(1-b)\log T$, which suggests $\Gamma$; laws on $[0,1]$, the source and the matching upper bound on the expected regret are treated here.
- **[ZZX25, Theorem 5].** Upper bound in a contextual pricing model, rates only.

## Sanity checks

- No source data ($c=0$): $D_a=(1-\beta_a(0))/\mathcal K_a$; with $\beta\equiv0$, the bound of Burnetas and Katehakis.
- $\beta\equiv1$: $D_a=0$, every learner is in the class. $\beta\equiv b$: $D_a=(1-b)/\mathcal K_a$ whatever the source (take $s=0$).
- $\mu'_{a,i}\ge\mu^\star$ for every $i$: the source says nothing against $a$, and $D_a=(1-\beta_a(0))/\mathcal K_a$.
- Several best arms: (ii) needs one best arm $j$ with $\beta_j(\delta_j)<1$; the class only involves instances with a single best arm.
- $\mu^\star=1$ is excluded. $\mu^\star=0$ has no suboptimal arm.
- $\mathcal K_{\inf}(\nu'_{a,i},s)<\infty$ for $s<1$, so no infinite divergence occurs.
- K2, K3, K5, K6, K7: see above, all consistent.
- Explicit example satisfying all the hypotheses: `ex:constants`.
- Numerical checks (`notebook/checks.py`, 2027-01-01): the formula of `cor:count` against a grid search over $s$ for 60 random
  choices with $M=2$ (equal); $r$ for Bernoulli laws against the closed form (error below $10^{-13}$); $\mathrm{kl}(\frac12-u,\frac12+u)\le16u^2$; the moment of
  `lem:moment` by Monte Carlo (about $1.3$, bounds from $79$ to $2038$: true and very loose).
- `notebook/check_logsize.py`: `cor:logsize`(ii) against a brute-force double supremum of `thm:logsize` (gap $1.4\cdot10^{-3}$, the grid step); an exact binomial computation of the
  sum of the probabilities of underestimation due to the source alone, $y=0.5$, $\mu'_1=0.3$, $c=4$: $0.735$ at $\log T=20$, $0.795$ at $\log T=2500$, for a predicted exponent $0.796$.
- `thm:logsize` when $c\to\infty$: the exponents of the right panel of Figure `fig:theory` tend to $\Gamma_+$ of `thm:exponent` ($0.13$ and $0.57$).
- `thm:worst`: `notebook/worst_case.py`, simulated worst regrets have the predicted shape in $V$ (product of the worst regrets without drift and with large drifts: between $0.2\,T$ and $0.4\,T$).
- `thm:logsize` and `cor:logsize`(iii): `notebook/check_horizon.py`, brute force over $u$ and $P'$ (no violation; equality case within the grid step), also with two sources.
- `thm:logsize` when $c\to\infty$ and `thm:exponent`: $u(1-(1-b)r)$ is largest at $u\in\{0,1\}$, so the horizon does not matter for large sources, as the corollary says.
- `thm:both` at $b\to1$: constant $0$ and worst regret $T$, consistent with `cor:perfect`. At $b=\frac12$: half of the exploration, and $\sqrt T$ in the worst case.

## Weak points

1. `lem:finite`, Steps 1 and 3: the alternative keeps the law of the sources with many samples, and its drift in these coordinates is slightly above
   $\bar\delta_{a,i}$. Assumption `ass:regular`(B) is used on both sides of this point, uniformly in the other coordinates.
2. `thm:logsize`: in the proof of (iv), Step 1, the passage from a horizon $t=\lceil T^u\rceil$ with the sizes $N'(T)$ to a source strategy indexed by $t$; in the proof of (i)–(ii), Step 2, the shift of $s$ by
   $\varepsilon$ that avoids any continuity of the profile. Also `lem:low`, Step 2: the minimum over $q\ge0$ and the equality $q^\star(x-m(P^\star))=0$; then the use of the hypothesis at $P^\star$, with the boundary case $m(P^\star)=x$ treated apart.
3. `thm:exponent`(ii) uses the upper side of `thm:main`(ii) for sizes that need not be size rules. This is what the proof of
   `thm:main`(ii) gives (Step 4), and it is said at the start of Appendix `sec:proof-upper`, but the statement assumes a size rule.
4. `thm:worst`(iii), Step 2: the handicap must be used for the arms that the source excludes, for every gap at once (inequality $(h+\frac34\Delta_k)^2\ge3h\Delta_k$); `thm:both`, Step 3: the handicap cancels because the best arm has it too.

Hypothesis to watch: `thm:logsize` needs a size rule for the sizes of the other arms. Without it, take for $N'_2(T)$ the number of ones among $(\log T)^2$ hidden source samples of arm 1:
the learner then knows $\mu'_1$ almost exactly, satisfies `eq:has`, and the term $c\,\mathrm{KL}(P',\nu'_1)$ disappears from the exponent, so (iii) is false.

## Searches

All on 2027-01-01.

- "multi-armed bandit biased offline data unknown bias bound adaptivity impossibility robustness trade-off regret": CL24; ZZX25; arXiv:2612.40103 (linear bandits, known bound; excerpt only).
- "transfer learning stochastic bandits unknown source-target discrepancy adaptive price of not knowing drift consistent policy lower bound log T polynomial regret": PMRM26, PMM25 (known $L$).
- "learning-augmented bandits consistency robustness tradeoff predictions historical data stochastic bandits exact constant Pareto frontier": arXiv:2203.04274 (linear bandits with a hint, rates; excerpt only).
- "bandits multiple offline sources some corrupted robust aggregation warm start at most q biased sources regret asymptotically optimal": nothing with $q$ corrupted sources.
- "offline-to-online bandit unknown bias never worse than UCB without prior data, trade-off, instance-dependent regret 2026 arXiv": CL24, SLS25, arXiv:2604.24016 (linear contextual; excerpt only).
- "alpha-consistent policies nested classes bandit side information regret exponent": SAE13; arXiv:2011.05032 (excerpt only).
- "Cheung Lyu unknown bias offline data bandit follow-up without knowing bias bound": no follow-up without a bias bound.
- "Pareto regret frontier bandits Lattimore 2015 unbalanced MOSS regret one arm trade-off product lower bound": L15 (read); Conservative Bandits (arXiv:1602.04282; excerpt only).
- "multi-armed bandits biased offline data unknown bias bound Pareto optimal trade-off robustness consistency minimax regret lower bound warm start": CL24, ZZX25; no Pareto frontier for an unknown bias in $K$-armed bandits.
- "bandits with advice or predictions of best arm consistency robustness trade-off regret T^alpha T^(1-alpha) unreliable historical data": SJ12; nothing with this trade-off.

## Reading notes

- CL24 and ZZX25 are quoted from the parts marked in `literature/index.md`; the PDF text of CL24, §3, was read again for the gap $T^{-\beta}$ of Theorem 1.
- L15: the proofs of its upper bounds were not read, and no proof of P021 uses them.
