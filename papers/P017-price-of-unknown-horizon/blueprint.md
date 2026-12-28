# Blueprint of P017-price-of-unknown-horizon

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 31 results to freeze (theorems, propositions and lemmas, cited results excepted), the
lemmas of its appendices included. They do not fit in one statements pull request (AGENTS.md §6.1, at
most about 800 lines of Lean each). The first one adds the definitions of the anytime game and of the
posterior states, with their checks, and freezes nothing. The second one freezes 8 results (18
statements): the theorems `thm:main`, `thm:lower`, `thm:attain` and `thm:strict`, the three propositions,
and `lem:scaling`. The 23 others are in "Plan of the next pull requests"; these pull requests also define
the objects marked *planned* below.

All the names without a namespace are in `Incognita.StochasticBandits.LimitGame`.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:regret | definition | Learning.Algorithm, Learning.trajMeasure, Bandits.regret, Incognita.StochasticBandits.worstCaseRegret, Incognita.StochasticBandits.minimaxRegret | the first three are reused (LML), as in P001; `worstCaseRegret` is new (`Incognita/StochasticBandits/WorstCaseRegret.lean`), `minimaxRegret` is P001's; modelling decisions 1 and 11 |
| def:regular | definition | Incognita.StochasticBandits.RegularR1, Incognita.StochasticBandits.RegularR2, Incognita.StochasticBandits.IsRegular | reused from P001: "rich" is `RegularR2`, "regular" is `IsRegular` |
| def:limit | definition | Incognita.StochasticBandits.LimitGame.IsLimitPolicy, Incognita.StochasticBandits.LimitGame.OmegaHalfLine, Incognita.StochasticBandits.LimitGame.halfLineAllocations, Incognita.StochasticBandits.LimitGame.halfLineFiltration, Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy | $\mathcal W$ is reused from P001; $\mathcal W_\infty$ is new (`Incognita/StochasticBandits/AnytimeGame.lean`); modelling decision 2 |
| def:risk | definition | Incognita.StochasticBandits.LimitGame.likelihoodAt, Incognita.StochasticBandits.LimitGame.lossAt, Incognita.StochasticBandits.LimitGame.riskAt, Incognita.StochasticBandits.LimitGame.value | the first three are new (`AnytimeGame.lean`); $V_K$ is reused from P001; modelling decision 3 |
| def:anytime | definition | Incognita.StochasticBandits.LimitGame.anytimeValue, Incognita.StochasticBandits.LimitGame.windowValue | new (`AnytimeGame.lean`); modelling decision 4 |
| prop:known-average | definition | Incognita.StochasticBandits.LimitGame.anytimeValueOn, Incognita.StochasticBandits.LimitGame.valueOn | the two values restricted to a set of instances; the first one is new (`AnytimeGame.lean`), the second one is reused from P001 |
| def:rescaled | definition | Incognita.StochasticBandits.LimitGame.rescaleMap, Incognita.StochasticBandits.LimitGame.unitToHalfLine, Incognita.StochasticBandits.LimitGame.unitDilation, Incognita.StochasticBandits.LimitGame.rescaleHalfLine, Incognita.StochasticBandits.LimitGame.rescaleUnit | new (`AnytimeGame.lean`); modelling decision 5 |
| prop:selfsimilar | definition | Incognita.StochasticBandits.LimitGame.halfLineDilation, Incognita.StochasticBandits.LimitGame.selfScale | new (`AnytimeGame.lean`): the law in (i); modelling decision 6 |
| def:translation | definition | Incognita.StochasticBandits.LimitGame.shiftMap, Incognita.StochasticBandits.LimitGame.translate | reused from P001 |
| def:spread | definition | - | one difference, written out in the statement that uses it, as in P001 |
| def:invariant | definition | Incognita.StochasticBandits.LimitGame.IsInvariantPolicy, Incognita.StochasticBandits.LimitGame.invariantFiltration, Incognita.StochasticBandits.LimitGame.empiricalMean, Incognita.StochasticBandits.LimitGame.invariantLikelihood | new (`Incognita/StochasticBandits/PosteriorStates.lean`); modelling decision 7 |
| def:bayes | definition | Incognita.StochasticBandits.LimitGame.IsExchangeablePrior, Incognita.StochasticBandits.LimitGame.invariantBayesValue, Incognita.StochasticBandits.LimitGame.scaledPrior | new (`PosteriorStates.lean`); modelling decision 8 |
| ass:good | assumption | - | no definition yet: Open problems |
| def:state | definition | Incognita.StochasticBandits.LimitGame.stateSpace, Incognita.StochasticBandits.LimitGame.pathState, Incognita.StochasticBandits.LimitGame.clockMean, Incognita.StochasticBandits.LimitGame.stateLikelihood, Incognita.StochasticBandits.LimitGame.postMean, Incognita.StochasticBandits.LimitGame.postDispersion | new (`PosteriorStates.lean`); modelling decision 9 |
| def:leaders | definition | Incognita.StochasticBandits.LimitGame.leaders | new (`PosteriorStates.lean`); a tie is `(leaders ρ s).Nontrivial`; modelling decision 9 |
| def:excursion | definition | Incognita.StochasticBandits.LimitGame.oneLeaderTimes | new (`PosteriorStates.lean`): the set $\mathcal O$; modelling decision 10 |
| def:local, def:spider | definition | - | *planned*, fourth pull request |
| def:vectors, def:windows | definition | - | *planned*, fourth pull request for the vectors (used by `lem:affine`), sixth one for the windows |
| def:policy, def:extended | definition | - | *planned*, fifth pull request |
| ass:blocks, def:virtual, def:blockpolicy | definition | - | *planned*, fifth pull request |
| thm:main | frozen | Incognita.Statements.P017.main_lower, Incognita.Statements.P017.main_upper, Incognita.Statements.P017.main_price, Incognita.Statements.P017.strict | (i), (ii), the display and the ratio of (iii), the first claim of (iii) |
| thm:lower | frozen | Incognita.Statements.P017.lower_window |  |
| thm:attain | frozen | Incognita.Statements.P017.attain_upper, Incognita.Statements.P017.attain_exact | `eq:attain`, `eq:exact` |
| thm:strict | frozen | Incognita.Statements.P017.strict |  |
| prop:value | frozen | Incognita.Statements.P017.value_attained, Incognita.Statements.P017.value_window, Incognita.Statements.P017.value_bounds, Incognita.Statements.P017.value_mono | (i), (ii), (iii), (iv) |
| prop:selfsimilar | frozen | Incognita.Statements.P017.selfsimilar_policy, Incognita.Statements.P017.selfsimilar_value | (i)-(iii), "Moreover"; modelling decision 6 |
| prop:known-average | frozen | Incognita.Statements.P017.known_average | modelling decision 13 |
| lem:scaling | frozen | Incognita.Statements.P017.scaling_rescale, Incognita.Statements.P017.scaling_extend, Incognita.Statements.P017.scaling_translate, Incognita.Statements.P017.scaling_compact | (i), (ii), (iii), (iv) |
| lem:scaling | proved | Incognita.P017.scaling_rescale | (i), in `Incognita/P017/ScalingRescale.lean`, as in the paper: `Incognita.P017.isLimitPolicy_map_rescaleMap` (the martingale conditions through a monotone change of time), then `isLimitPolicy_rescaleHalfLine`, `isLimitPolicy_rescaleUnit` and the risks `riskAt_eq_mul_risk_rescaleHalfLine`, `riskAt_eq_mul_risk_rescaleUnit`. The same file proves the converse used by (iv) and by `prop:value`(iv), `Incognita.P017.isHalfLinePolicy_of_rescaleHalfLine`: a law on $[0,\infty)$ whose rescaled restrictions to all the $[0,n]$ are in $\mathcal W$ is in $\mathcal W_\infty$ |
| lem:scaling | proved | Incognita.P017.scaling_translate | (iii), in `Incognita/P017/ScalingTranslate.lean`, as in the paper: $\ell_{-c\mathbf 1}(1)$ is replaced by $\ell_{-c\mathbf 1}(t)$ against the $\mathcal F_t$-measurable functions (`Incognita.P017.lintegral_likelihood_mul`), then `rescaleMap_shiftMap`, `likelihood_rescaleMap` and the identity $\ell_{-c\mathbf 1}(t)\cdot(\ell_{g+c\mathbf 1}(t)\circ\Phi_c)=\ell_g(t)$ (`likelihoodAt_mul_likelihoodAt_shiftMap`), which holds arm by arm |
| lem:scaling | proved | Incognita.P017.scaling_compact | (iv), in `Incognita/P017/ScalingCompact.lean`. Prokhorov's theorem is applied once, on the paths on $[0,\infty)$, in place of the paper's diagonal extraction and Kolmogorov extension (for convenience). A set of paths whose restrictions to every $[0,n]$ are in compact sets is compact (`Incognita.P017.isCompact_iInter_preimage_rescaleMap`), so $\mathcal W_\infty$ is tight because $\mathcal W$ is (`Incognita.P017.exists_isCompact_measure_compl_le_halfLine`); the limit is in $\mathcal W_\infty$ by `isHalfLinePolicy_of_rescaleHalfLine` and the closedness of $\mathcal W$ |
| prop:value | proved | Incognita.P017.value_attained | (i), in `Incognita/P017/ValueAttained.lean`, as in the paper; one lemma (`Incognita.P017.exists_iSup_eq_iInf`, a minimising sequence) serves $W_K$, by `scaling_compact`, and $W_K^\eta$, by `Incognita.P017.exists_tendsto_riskAt_unit` |
| prop:value | proved | Incognita.P017.value_mono | (iv), in `Incognita/P017/ValueMono.lean`: P001's duplication of an arm at each time $t$, which commutes with the change of unit (`Incognita.P017.rescaleHalfLine_map_dup`); any policy on $K+1$ arms and an infimum, so no minimiser is needed |

### Checks of the definitions

They are in `Incognita/StochasticBandits/AnytimeGameChecks.lean` and
`Incognita/StochasticBandits/PosteriorStatesChecks.lean`; those of `worstCaseRegret` are in its own file.

| Definition | Checks |
|---|---|
| `halfLineAllocations` | witness `halfLineArm_mem_halfLineAllocations`; exclusion `zero_not_mem_halfLineAllocations`; `measurableSet_setOf_mem_halfLineAllocations` |
| `IsHalfLinePolicy` | witnesses `isHalfLinePolicy_halfLineArmPolicy` (one arm is always pulled, for any Brownian motion) and `exists_isHalfLinePolicy` (from Wiener measure, so $\mathcal W_\infty$ is not empty); exclusion `not_isHalfLinePolicy_dirac` |
| `likelihoodAt`, `lossAt`, `riskAt` | `riskAt_one` (at $t=1$ on $[0,1]$ it is P001's `risk`, by definition), `riskAt_zero`, `riskAt_halfLineArmPolicy` (the regret $t(\max_ih_i-h_{k_0})$ of always pulling $k_0$) |
| `windowValue` | `windowValue_one` ($W_K^1=V_K$), `windowValue_anti` |
| `anytimeValueOn` | `anytimeValueOn_univ` (it is $W_K$ for all the instances), `anytimeValueOn_mono`, `anytimeValueOn_singleton_zero` |
| `rescaleMap` and the laws made from it | `measurable_rescaleMap` (none of them is a junk value), `riskAt_map_rescaleMap` and `riskAt_rescaleHalfLine` (the change of unit in the risk), `selfScale_one`, `rescaleUnit_one` |
| `IsInvariantPolicy` | witness `exists_isInvariantPolicy`, from P001's `prop:four`(c) |
| `invariantFiltration` | `measurable_clock_invariantFiltration`, `measurable_pathState_invariantFiltration`, `measurable_invariantLikelihood_invariantFiltration` (the clocks, $\mathrm{st}(u)$ and $\Lambda_g(u)$ are $\mathcal J$-adapted); `inf_iInf_invariants_le_invariantFiltration` (relation to Mathlib's `MeasurableSpace.invariants`); exclusion `not_measurableSet_invariantFiltration` |
| `empiricalMean`, `invariantLikelihood` | `empiricalMean_shiftMap`, `invariantLikelihood_shiftMap` (what $\Phi_c$ does to them) |
| `pathState`, `stateSpace`, `stateLikelihood`, `clockMean` | `pathState_shiftMap`, `pathState_mem_stateSpace`, `stateLikelihood_pathState` (the sentence after Definition `def:state`: $\Lambda_g(\mathrm{st}(u))$ is $\Lambda_g(u)$), `stateLikelihood_perm`, `clockMean_perm` |
| `IsExchangeablePrior`, `scaledPrior` | witness `isExchangeablePrior_dirac_zero`; exclusion `not_isExchangeablePrior_dirac`; `scaledPrior_one`, `IsExchangeablePrior.scaledPrior` |
| `invariantBayesValue` | `bayesValue_le_invariantBayesValue` |
| `postMean`, `postDispersion`, `leaders` | `postMean_perm`, `postDispersion_perm` (relabelling), `leaders_nonempty`, `leaders_eq_univ` (arms with the same data are all leaders), `coe_leaders_neg_postMean` (they are LMLExplore's `leaders` for the losses $-m_k$) |
| `oneLeaderTimes` | exclusion `oneLeaderTimes_eq_empty` (the zero prior) |
| `worstCaseRegret` | `iInf_worstCaseRegret` (its infimum over the policies is P001's `minimaxRegret`, by definition), `worstCaseRegret_le_iff` (a bound on it is a bound for every instance); exclusion `worstCaseRegret_gaussian_ne_zero` |

The witnesses of the frozen statements, `Incognita.P017.<name>_satisfiable`, are in
`Incognita/P017/Witnesses.lean`. `non_vacuity` is empty in the catalogue entries of the definitions of
`PosteriorStates.lean`: no frozen statement uses them yet.

## Modelling decisions

1. **Policies.** A policy is a learner `Algorithm Unit α ℝ` of LML, defined for all rounds: it draws each
   arm from a kernel, which contains the external randomization, as in P001. An anytime policy is one
   learner; a policy that depends on $T$ is a family of learners. The arms are a finite type `α` with
   $K$ elements, and "for every $K\ge2$" is `[Nontrivial α]`.
2. **Limit policies on $[0,\infty)$.** The paper says "in the same way", so `IsHalfLinePolicy` has the four
   fields of P001's `IsLimitPolicy`, with `ℝ≥0` in place of $[0,1]$: the brackets are written by the
   martingales $X_k$ and $X_kX_j-\mathbf 1(k=j)\tau_k$. They are true martingales since
   $\tau_k(t)\le t$. The filtration is the natural one, without completion. The two structures are kept
   apart, because P001's frozen statements are about `IsLimitPolicy`.
3. **Risk at time $t$.** `likelihoodAt`, `lossAt` and `riskAt` are stated for paths indexed by any
   topological space `T`, so that one definition serves $\mathcal W$ and $\mathcal W_\infty$. The risk is in
   `ℝ≥0∞`, as P001's. On a law that is not carried by the clocks the integrand may be negative, and its
   negative part is then lost; the statements only use limit policies.
4. **Values.** They are infima in `ℝ≥0∞`; that the minima are attained is Proposition `prop:value`(i), to
   freeze. The ratio $r_t/\sqrt t$ is `riskAt Q h t / ENNReal.ofReal √t`, used for $t>0$ only. In
   `windowValue α η`, `η` is a real number; for $\eta>1$ the supremum is over no time and the value
   is 0, so the statements must say $\eta\in(0,1]$.
5. **Change of unit.** One map `rescaleMap r f` covers the three changes of unit of the paper. `rescaleHalfLine`
   and `rescaleUnit` are the two cases of Definition `def:rescaled`, which writes $Q^{[t]}$ for both. At $t=0$
   they are not rescalings; the statements must say $t>0$.
6. **Self-similarity.** Property (i) of Proposition `prop:selfsimilar` is `selfScale α t Q = Q` for every
   `t > 0`. Properties (ii) and (iii) are in words in the paper. They will be written on the restrictions,
   with P001's `translate` and `relabel`: `translate α c (rescaleHalfLine α t Q) = rescaleHalfLine α t Q`
   for all $t>0$ and $c$, and the same with `relabel α e`. This is the meaning given by the proof (the
   translation needs a likelihood at a finite time), and it determines the law on $[0,\infty)$.
7. **Invariant events.** `invariantFiltration α` is a `Filtration` indexed by $[0,1]$. The paper defines
   $\mathcal J_u$ for $u>0$ only; at $u=0$ the Lean σ-algebra exists and no statement uses it. The
   paper's events are subsets of $\Omega=C_0([0,1],\mathbb R^K)\times\mathcal A$, a part of the Lean type
   `Omega α`, so the condition $\Phi_c^{-1}(F)=F$ is asked at the points of $\Omega$ only ($X(0)=0$ and
   $\tau$ a clock). Asked on the whole type, it would give a smaller σ-algebra, for which $\Lambda_g(u)$ and
   $\mathrm{st}(u)$ are not measurable: they are not invariant where $\sum_k\tau_k(u)\ne u$. Mathlib's
   `MeasurableSpace.invariants` is that smaller σ-algebra for one map; its events that are in $\mathcal F_u$ and
   invariant by every $\Phi_c$ are in $\mathcal J_u$.
   $\bar X(u)$ and $\Lambda_g(u)$ contain $1/u$ and are used for $u>0$.
8. **Priors.** A measure on $\mathsf S=\{\sum_kg_k=0\}$ is a measure on `α → ℝ` carried by $\mathsf S$, so that
   it can be used in P001's `risk`. `IsExchangeablePrior` does not say that the mass is 1 or finite, because the limit
   prior of Lemma `lem:prior` may have a smaller mass; the statements say what they need.
   The invariance by the permutations is membership in LMLExplore's `ProbabilityTheory.exchangeableLaws`; the
   only new condition is that the measure is carried by $\mathsf S$. Tau Ceti's `ExchangeableFamily` is about a
   family of random variables, not a measure.
9. **States.** A state is a pair of vectors, and `stateSpace α` is the set of the states. The functions
   $\Lambda_g$, $m_k$, $q_k$ and $\mathcal L$ are defined for all pairs, and the statements
   assume `s ∈ stateSpace α`. The paper fixes the prior $\rho$ after Lemma `lem:prior`; here it is an
   argument. $m_k$ and $q_k$ are Bochner integrals, equal to 0 if the integral does not converge:
   Lemma `lem:gauss` excludes this for a finite prior on $\mathsf S$ and a state. The leaders are the set of
   LMLExplore's `LMLExplore.OnlineLearning.leaders` (a `Finset` of minimisers) for the losses $-m_k(|a|,s)$.
10. **Excursions.** The paper defines them when $\mathcal O$ is open, as its connected components. No
    definition is needed beyond $\mathcal O$: the component of `u ∈ oneLeaderTimes ρ ω` is Mathlib's
    `connectedComponentIn (oneLeaderTimes ρ ω) u`.
11. **Regret of a class.** $\sup_{\nu\in\mathcal C^K}\mathrm R_T(\pi,\nu)$ is
    `worstCaseRegret alg (productClass fun _ ↦ C) T`, with the conventions of P001's `minimaxRegret`,
    which is its infimum over `alg`. An anytime policy is an `alg` chosen before $T$. The infimum over the
    policies that know $T$ is `minimaxRegret`.
12. **Upper limits.** They are Mathlib's `Filter.limsup` of sequences in `ℝ≥0∞`. This is a complete
    lattice, so the value is the usual upper limit and never a junk value (the roadmap forbids `limsup`
    for real sequences only; P012's frozen statements use it in the same way). The strict inequality and
    the ratio of `thm:main`(iii) and the infimum of `eq:exact` are then written as in the paper. A bound
    $x\ge L-\varepsilon$ is written `L ≤ x + ε`.
13. **The myopic policy.** "Pulls arm $1$ when $X_1>X_2$" is said on the clocks: almost surely, on every
    open interval of times where $X_1>X_2$ the clock $\tau_2$ is constant. The statement is one existence
    claim with this property and the two others (the policy beats every policy, it attains both values).
    For the known horizon, the policy on $[0,1]$ is `rescaleHalfLine (Fin 2) 1 Qm`, the restriction of
    $Q^{\mathrm m}$.

## Back-translations

The frozen statements, read from Lean alone. In all of them but `known_average`, the arms are a finite set
of $K\ge2$ elements. $\mathcal W$ and $\mathcal W_\infty$ are the limit policies on $[0,1]$ and $[0,\infty)$;
$V$, $W$ and $W^\eta$ are `value`, `anytimeValue` and `windowValue`; all the values, risks and regrets are in
$[0,\infty]$. $S_T(\pi)$ is the supremum, over the Markov kernels $\nu$ with all their laws in $\mathcal C$, of
the expected regret of the learner $\pi$ in the first $T$ rounds. "None" means no difference but those of
form, listed in the docstrings.

- `main_lower`: if $\mathcal C$ satisfies (R2) with $\bar\sigma$, every learner $\pi$ has
  $\limsup_TS_T(\pi)/\sqrt T\ge\bar\sigma^+W$. Differences with `thm:main`(i): $\bar\sigma>0$ is not assumed.
- `main_upper`: if $\mathcal C$ is regular with $\bar\sigma$ and $\varepsilon>0$, there are a learner $\pi$ and a
  real $B$ with $S_T(\pi)\le(\bar\sigma W+\varepsilon)\sqrt T+B^+$ for every $T\ge1$. Differences with
  `thm:main`(ii): none.
- `main_price`: if $\mathcal C$ is regular and $\pi$ is a learner, the minimax regret divided by $\sqrt T$
  converges to some $L\in[0,\infty]$, $L<\limsup_TS_T(\pi)/\sqrt T$, and
  $W/V\le(\limsup_TS_T(\pi)/\sqrt T)/L$. Differences with `thm:main`(iii): none; the first claim $W>V$ is
  `strict`.
- `strict`: $V<W$. This is `thm:strict`. Differences: none.
- `lower_window`: if $\mathcal C$ satisfies (R2) with $\bar\sigma$ and $\varepsilon>0$, there are $\eta\in(0,1)$ and
  $T_0$ such that, for every $T\ge T_0$ and every learner $\pi$, some integer $n\in[\eta T,T]$ has
  $\bar\sigma^+W\le S_n(\pi)/\sqrt n+\varepsilon$. Differences with `thm:lower`: $\bar\sigma>0$ is not assumed.
- `attain_upper`: let $\bar\sigma>0$ and let $\mathcal C$ be a set of probabilities with means in $[a,b]$,
  variances at most $\bar\sigma^2$ and centred moment generating functions at most
  $e^{\lambda^2\sigma_{\mathrm p}^2/2}$. For every $\varepsilon>0$ there are $\pi$ and $B$ as in `main_upper`. This is the
  first claim of `thm:attain`. Differences: none ($\bar\sigma>0$ is the convention of `def:regular`).
- `attain_exact`: if $\mathcal C$ is regular with $\bar\sigma$, the infimum over the learners $\pi$ of
  $\limsup_TS_T(\pi)/\sqrt T$ is $\bar\sigma W$. This is the second claim of `thm:attain`. Differences: none.
- `value_attained`: some $Q\in\mathcal W_\infty$ has $\sup_{t>0}\sup_hr_t(Q,h)/\sqrt t=W$, and for every
  $\eta\in(0,1]$ some $Q\in\mathcal W$ has $\sup_{t\in[\eta,1]}\sup_hr_t(Q,h)/\sqrt t=W^\eta$. This is
  `prop:value`(i). Differences: none.
- `value_window`: $W^1=V$, $\eta\mapsto W^\eta$ is nonincreasing on $(0,1]$, and it tends to $W$ as
  $\eta\to0^+$. This is `prop:value`(ii). Differences: none.
- `value_bounds`: $0<V\le W\le\varphi^{5/2}V<\infty$ and $\varphi^{5/2}<3.34$, with $\varphi$ the golden ratio.
  This is `prop:value`(iii). Differences: none.
- `value_mono`: $W$ for the arms `α` is at most $W$ for `α` and one more arm. This is `prop:value`(iv).
  Differences: none.
- `selfsimilar_policy`: some $Q\in\mathcal W_\infty$ has $\sup_{t>0}\sup_hr_t(Q,h)/\sqrt t=W$, is equal to its
  image by the change of the unit of time by $t$ for every $t>0$, and, for every $t>0$, its restriction to
  $[0,t]$ brought to $[0,1]$ is unchanged by every translation and every relabelling of the arms.
  Differences with `prop:selfsimilar`(i)-(iii): (ii) and (iii), in words in the paper, are said on these
  restrictions.
- `selfsimilar_value`: $W$ is the least element of the set of the numbers $\sup_hr_1(Q,h)$, for the
  $Q\in\mathcal W_\infty$ that are equal to their image by every change of the unit of time. This is the last
  sentence of `prop:selfsimilar`. Differences: none.
- `known_average`: with two arms, some $Q^{\mathrm m}\in\mathcal W_\infty$ has all these properties. Almost surely
  the clock of an arm does not move on an open interval where its reward path is below that of the other
  arm. For every $t>0$, $d\in\mathbb R$ and $Q\in\mathcal W_\infty$, $r_t(Q^{\mathrm m},(d,-d))$ is at most the
  larger of $r_t(Q,(d,-d))$ and $r_t(Q,(-d,d))$. Restricted to the instances $(d,-d)$, the known-horizon value
  is finite and equal to the anytime value; $Q^{\mathrm m}$ attains the second one, and its restriction to
  $[0,1]$ is in $\mathcal W$ and attains the first one. Differences with `prop:known-average`: none.
- `scaling_rescale`: for $Q\in\mathcal W_\infty$ and $t>0$, and for $Q\in\mathcal W$ and $t\in(0,1]$,
  $Q^{[t]}\in\mathcal W$ and $r_t(Q,h)=\sqrt t\,r_1(Q^{[t]},\sqrt t\,h)$ for every $h$. This is `lem:scaling`(i).
  Differences: none.
- `scaling_extend`: for $Q\in\mathcal W$ and $L>0$, some $Q'\in\mathcal W_\infty$ has $Q'^{[L]}=Q$. This is
  `lem:scaling`(ii). Differences: none.
- `scaling_translate`: let $t\in(0,1]$. The map $Q\mapsto Q^{[t]}$ is a map of probabilities, continuous on
  $\mathcal W$ for the weak topology. For $Q\in\mathcal W$ and $c\in\mathbb R$,
  $(\mathsf T_cQ)^{[t]}=\mathsf T_{c\sqrt t}Q^{[t]}$; and if $\mathsf T_cQ=Q$, then
  $\int\ell_{g+c\mathbf 1}(t)\,\psi\,dQ=\int\ell_g(t)\,(\psi\circ\Phi_c)\,dQ$ for every $g$ and every
  $\mathcal F_t$-measurable $\psi$ with values in $[0,\infty]$. This is `lem:scaling`(iii). Differences: none.
- `scaling_compact`: a sequence in $\mathcal W_\infty$ has a subsequence, and there is $Q\in\mathcal W_\infty$, with
  $r_t(Q_n,h)\to r_t(Q,h)$ along it for all $t>0$ and $h$. This is `lem:scaling`(iv). Differences: none.

## Plan of the next pull requests

1. Third pull request, the limits of policies (3 results): Lemmas `lem:local`, `lem:transfer` and
   `lem:pulled`. The first two wait for the new version of the paper that answers the erratum E1
   (`errata.md`: the sign of $c$). One structure should hold the conclusion of `lem:local` (`ν₀`, `D`, `s`,
   `c`, the densities `p`), so that `lem:transfer` can assume it; its witness is $\nu_0=\mathcal N(0,1)$,
   $s(z)=z$, $c=1$, for which the difference in (c) is $0$. In (c) the logarithm of a density equal to $0$ is
   $-\infty$ in the paper and $0$ in Lean: the event must contain the paths that meet a zero of the density.
   `lem:pulled` waits for the proof of `value_bounds` (open problem 2).
2. Fourth pull request, the likelihood without the average mean, the priors and the local game (9 results),
   with the definitions of `def:local`, `def:spider` and `def:vectors`: Lemmas `lem:flat`, `lem:invariant`,
   `lem:escape`, `lem:prior`, `lem:gauss`, `lem:informative`, `lem:spider`, `lem:optspider` and `lem:affine`.
3. Fifth pull request, the policies (4 results), with the definitions of `def:extended`, `def:policy`,
   `def:virtual` and `def:blockpolicy`: Theorem `thm:upper`, Lemmas `lem:fresh`, `lem:virtual` and `lem:run`.
4. Sixth pull request, the lemmas on a policy that is good at all times (7 results), with the definition of
   `def:windows`: Lemmas `lem:window`, `lem:follow`, `lem:blowup`, `lem:oneleader`, `lem:excursions`,
   `lem:ends` and `lem:minimal`. They wait for an answer to the first open problem.

Points to settle there:

* The integrals $\int_0^r\langle Y,v_j\rangle\,d\omega_j$ of the local game are integrals against the
  Stieltjes measure of a clock (Mathlib's `StieltjesFunction` accepts $[0,1]$ as a domain).
* Lemmas `lem:gauss`, `lem:informative` and `lem:affine` are stated in the paper under Assumption `ass:good`, but
  their proofs use only properties of the prior: finite and carried by $\mathsf S$, and, for the last two,
  exchangeable with (`eq:nondeg`). The paper says so itself for `lem:informative`. Lemma `lem:prior` uses only
  $V_K>V_{K-1}$. With these hypotheses the four statements imply the printed ones and have witnesses.

## Open problems

1. **The hypothesis of seven lemmas cannot hold.** Assumption `ass:good` asks for an invariant policy $Q$ with
   $r_t(Q,h)\le V_K\sqrt t$ for all $t\in(0,1]$ and all $h$. Such a policy gives $W_K^\eta\le V_K$ for every
   $\eta$, hence $W_K\le V_K$ (Proposition `prop:value`(ii)), against Theorem `thm:strict`. This is not an
   error: the proof of Theorem `thm:strict` is by contradiction, and the paper announces that the assumption is
   contradictory. But the lemmas `lem:window`, `lem:follow`, `lem:blowup`, `lem:oneleader`,
   `lem:excursions`, `lem:ends` and `lem:minimal`, stated under it, are then true for a reason that has nothing
   to do with their content, and no witness `_satisfiable` can exist (AGENTS.md §6.4 requires one). Replacing
   the assumption by what the proofs use, that $Q$ is Bayes optimal for $\rho^n_t$ up to $\frac1n$ at
   every time $t$, does not seem to help: the same argument would then contradict it. The owner has to
   decide whether these seven lemmas are frozen without a witness, or are steps of the proof of
   Theorem `thm:strict` that are not frozen.
2. **The witness of `lem:pulled`.** The lemma assumes a policy $Q\in\mathcal W$ with $r_u(Q,h)\le V\sqrt u$ for
   all $u\in(0,1]$ and $h$. A witness is a policy that is good at all small times, which is the content of
   $W_K<\infty$ (Proposition `prop:value`(iii), proved by restarts at geometric times). The simple policies of
   the library are not good at all times. Once `value_bounds`, `value_attained` and `scaling_rescale` are
   proved, the restriction to $[0,1]$ of a minimiser for $W_K$ is the witness; the lemma is frozen then.
