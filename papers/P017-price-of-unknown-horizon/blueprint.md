# Blueprint of P017-price-of-unknown-horizon

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 31 results to freeze (theorems, propositions and lemmas, cited results excepted), the
lemmas of its appendices included. They do not fit in one statements pull request (AGENTS.md §6.1, at
most about 800 lines of Lean each). The first one adds the definitions of the anytime game and of the
posterior states, with their checks, and freezes nothing. The next ones are described in "Plan of the
next pull requests"; they also define the objects marked *planned* below.

All the names without a namespace are in `Incognita.StochasticBandits.LimitGame`.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:regret | definition | Learning.Algorithm, Learning.trajMeasure, Bandits.regret | reused (LML), as in P001; modelling decision 1 |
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
| def:local, def:spider | definition | - | *planned*, third pull request |
| def:vectors, def:windows | definition | - | *planned*, third pull request for the vectors (used by `lem:affine`), fifth one for the windows |
| def:policy, def:extended | definition | - | *planned*, fourth pull request |
| ass:blocks, def:virtual, def:blockpolicy | definition | - | *planned*, fourth pull request |

### Checks of the definitions

They are in `Incognita/StochasticBandits/AnytimeGameChecks.lean` and
`Incognita/StochasticBandits/PosteriorStatesChecks.lean`.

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

`non_vacuity` is empty in the catalogue entries: no frozen statement uses the definitions yet. The
pull requests that freeze the statements fill it.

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

## Back-translations

No frozen statement yet.

## Plan of the next pull requests

1. The main statements and the results that only need the anytime game and P001 (11 results): Theorems
   `thm:main`, `thm:lower`, `thm:attain` and `thm:strict`, Propositions `prop:value`, `prop:selfsimilar` and
   `prop:known-average`, Lemmas `lem:scaling`, `lem:local`, `lem:transfer` and `lem:pulled`. They may need two
   pull requests.
2. The likelihood without the average mean, the priors and the local game (9 results), with the definitions of
   `def:local`, `def:spider` and `def:vectors`: Lemmas `lem:flat`, `lem:invariant`, `lem:escape`, `lem:prior`,
   `lem:gauss`, `lem:informative`, `lem:spider`, `lem:optspider` and `lem:affine`.
3. The policies (4 results), with the definitions of `def:extended`, `def:policy`, `def:virtual` and
   `def:blockpolicy`: Theorem `thm:upper`, Lemmas `lem:fresh`, `lem:virtual` and `lem:run`.
4. The lemmas on a policy that is good at all times (7 results), with the definition of `def:windows`: Lemmas
   `lem:window`, `lem:follow`, `lem:blowup`, `lem:oneleader`, `lem:excursions`, `lem:ends` and `lem:minimal`.
   They wait for an answer to the first open problem.

Points to settle there:

* An upper limit at least $L$ is written `∀ c < L, ∃ᶠ T in atTop, c < …`, in `ℝ≥0∞`. The strict inequality
  and the ratio of Theorem `thm:main`(iii) must both be frozen.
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
