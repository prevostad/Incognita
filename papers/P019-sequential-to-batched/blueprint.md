# Blueprint of P019-sequential-to-batched

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 27 results to freeze (theorems, propositions, corollaries and lemmas, the cited results
excepted) and 21 definitions. They do not fit in one pull request (AGENTS.md §6.1), so the statements
are split. The first pull request (this table's first version) adds the definitions that do not
depend on the algorithm (classes, boxes, regular pairs, best constants, guards, fragile classes, long
batches), the parameters and the duels, and the tool for the learners' internal randomisation. It
freezes no statement. What the next ones add is in "Plan of the next pull requests" below.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:instance | definition | Incognita.BatchedBandits.IsLawClass, Incognita.StochasticBandits.productClass, Bandits.gap, LMLExplore.Bandits.dInf | `IsLawClass` is new (`Incognita/BatchedBandits/Box.lean`), the others are reused; modelling decisions 1 and 2 |
| def:learner | definition | Learning.Algorithm, Learning.trajMeasure, Learning.pullCount, Learning.Algorithm.mixture | LML's learners, as in P006; `mixture` is new (`Incognita/ForLML/SequentialLearning/AlgorithmMixture.lean`); modelling decision 3 |
| def:box | definition | Incognita.BatchedBandits.pairBandit, Incognita.BatchedBandits.IsLogarithmicBox, Incognita.BatchedBandits.boxRate, Incognita.BatchedBandits.IsOptimalBox, Incognita.BatchedBandits.boxConstant | new (`Box.lean`); modelling decisions 4 and 5 |
| def:grid | definition | Incognita.BatchedBandits.Grid, Incognita.BatchedBandits.Grid.ratio, Incognita.BatchedBandits.Grid.batchOf, Incognita.BatchedBandits.Grid.HasLongBatches | reused from P006, except `HasLongBatches` (new, `GridClasses.lean`); modelling decision 6 |
| def:infomodel | definition | Incognita.BatchedBandits.IsBatched, Incognita.BatchedBandits.InfoModel, Incognita.BatchedBandits.IsConsistentAtBatchEnds | reused from P006; modelling decision 3 for the variable $U$ |
| def:regular | definition | Incognita.BatchedBandits.IsRegularPair | new (`Box.lean`) |
| def:between | definition | Incognita.BatchedBandits.sequentialConstant, Incognita.BatchedBandits.IsLogarithmicOnGrid, Incognita.BatchedBandits.gridConstant | new (`Box.lean`); modelling decision 5 |
| def:guard | definition | Incognita.BatchedBandits.TwoSampleStatistic, Incognita.BatchedBandits.TwoSampleStatistic.Detects, Incognita.BatchedBandits.IsGuard, Incognita.BatchedBandits.IsStrongGuard | new (`Box.lean`); modelling decision 7 |
| def:fragile | definition | Incognita.BatchedBandits.IsFragile | new (`Box.lean`); modelling decision 8 |
| def:params | definition | Incognita.BatchedBandits.Lift.beta, Incognita.BatchedBandits.Lift.duelLength, Incognita.BatchedBandits.Lift.eta, Incognita.BatchedBandits.Lift.numDuels, Incognita.BatchedBandits.Lift.numMeanDuels, Incognita.BatchedBandits.Lift.maxSamples | new (`Incognita/BatchedBandits/Duels.lean`) |
| def:duel | definition | Incognita.BatchedBandits.duelArray, Incognita.BatchedBandits.duelCost, Incognita.BatchedBandits.chainRead, Incognita.BatchedBandits.chainCost, Incognita.BatchedBandits.chainVerdict | new (`Duels.lean`); modelling decision 9. The sums $S_j(c,d)$ and $\bar\Xi_j(c,d)$ come with `Lift` in the next pull request |

### Checks of the definitions

| Definition | Checks |
|---|---|
| `IsLawClass` | witness `isLawClass_gaussianLaws`; exclusion `not_isLawClass_of_zero_mem` |
| `Algorithm.mixture` | `lintegral_hist_mixture` (Kuhn's theorem: it gives the histories the law of the randomised learner, in every environment), `isBatched_mixture`, `infoModel_mixture` |
| `pairBandit` | `pairBandit_zero`, `pairBandit_one`, `pairBandit_mem_productClass` |
| `IsLogarithmicBox` | witness `isLogarithmicBox_of_forall_integral_eq` (all the laws of the class have the same mean, a degenerate case); exclusion `not_isLogarithmicBox_const` (the box that always pulls the first arm) |
| `boxRate`, `IsOptimalBox`, `boxConstant` | `boxConstant_le_of_isOptimalBox` (the remark after Definition `def:box`: $C_a\le1/\mathcal K_a$ for an optimal box) |
| `Grid.HasLongBatches` | `HasLongBatches.tendsto_length_div_log` (it implies the condition of P014's `gridClass`); witness `hasLongBatches_doublyExp`; exclusion `not_hasLongBatches_sequential` |
| `IsRegularPair` | exclusion `not_isRegularPair_singleton` (a simple case of "In a finite class, no pair is regular") |
| `sequentialConstant`, `gridConstant` | `sequentialConstant_eq_top`, `gridConstant_eq_top` (the convention $\inf\emptyset=\infty$) |
| `IsGuard` | exclusion `not_isGuard_zero` (the zero statistic is not a guard) |
| `IsFragile` | exclusion `not_isFragile_singleton` |
| `Lift.beta` to `Lift.maxSamples` | `Lift.three_le_duelLength` ($T_j\ge3$, in Lemma `lem:params`), `Lift.parameters_one` (the level 1) |
| `chainRead`, `chainCost` | `chainRead_fst`, `chainRead_fst_add_snd` (Lemma `lem:chain`(ii)), `duelCost_le`; the measurability lemmas `measurable_duelCost` to `measurable_chainVerdict` |

There is no witness yet, in Lean, of an optimal box, of a regular pair, of a guard or of a fragile
class. The pull requests that freeze statements with these hypotheses must add them, in
`Incognita/P019/Witnesses.lean`. `non_vacuity` is empty in the catalogue entries: no frozen statement
uses these definitions yet.

## Modelling decisions

1. **Classes.** A class $\mathcal F$ is a set `F : Set (Measure ℝ)` with `IsLawClass F`, a hypothesis of
   the statements. The instances of elements of $\mathcal F$ are the kernels `ν` in
   `productClass fun _ ↦ F` (`Incognita.StochasticBandits`), and $\mathcal K(P,u)$ is LMLExplore's
   `dInf F P u`, in `ℝ≥0∞`, with $\inf\emptyset=\infty$.
2. **Arms and rounds.** The arms are a finite type `α`; where the paper uses their order, it is an
   explicit equivalence `e : Fin K ≃ α`, as for P000's `hy` and P014's `twoAhead`. LML numbers the
   rounds from 0: the paper's round $t$ is the round `n = t - 1`.
3. **Internal randomisation.** The paper's learner has a variable $U$, uniform and drawn once. An LML
   `Algorithm` draws each action from a kernel of the history. A randomised learner is a measurable
   family `alg u` with a law `P` of `u`; `Algorithm.mixture P alg hm` is one LML algorithm with the
   same law of the histories in every environment (`Learning.lintegral_hist_mixture`), and it stays
   batched (`isBatched_mixture`) and in $\mathcal M_k$ (`infoModel_mixture`). So the statements quantify
   over LML algorithms with P006's `IsBatched`, `InfoModel` and `IsConsistentAtBatchEnds`: this
   covers the paper's learners. The existence theorem `Learning.exists_algorithm_lintegral_hist_eq`
   was already in the library; its proof is now split into the definition and its properties, and its
   statement is unchanged.
4. **Boxes.** A box is an `Algorithm Unit (Fin 2) ℝ`. The paper's arm $1$ is `0` and its arm $2$ is
   `1`. The supremum over $T\ge2$ of Definition `def:box` is finite if and only if the expected count is
   at most $C\log T$ for one real $C$: this is the form of `IsLogarithmicBox`.
5. **Rates.** $C_\varpi(P,Q)$, $\mathfrak c(P,Q)$ and $\mathfrak c_g(P,Q)$ are in `ℝ≥0∞`: the `limsup` is taken
   on `ENNReal.ofReal` of nonnegative real quotients, so it has no junk value, and $1/0=\infty$,
   $1/\infty=0$ hold as in the paper. $C_a$ is a supremum over the arms of gap $0$, a maximum for finitely
   many arms. The infima are over sets of learners, with value `∞` on the empty set.
6. **Grids.** "Bounded ratios" is `∃ X, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X`, as in P014 (the first ratios are
   finite), and "limit $x$" is `Tendsto g.ratio atTop (𝓝 x)`. `HasLongBatches` is
   $B_\ell\ge(\log t_\ell)^{5/4}$ for $\ell$ large. P014's `gridClass K X` asks for $B_\ell/\log t_\ell\to\infty$
   only: the class $\mathcal G_X$ of this paper (Definition `def:price`) is smaller, and it needs its own
   Lean name.
7. **Guards.** A function of two finite samples is `TwoSampleStatistic`: one function with values in
   `ℝ≥0` for each pair of sizes, with its measurability. (G1) is written with product measures of the
   two samples, and `Detects Ψ P Q c` keeps the constant `c` visible: Definition `def:bad` uses it, and a
   guard is strong if some `c` is larger than $\mathcal K(P,m(Q))$. In (G2) the positive version of the
   density is a measurable `f > 0` with `R' = R.withDensity f`, and the event on $Z_1,\dots,Z_{n'}$ is a
   measurable set of samples, which does not depend on `n` or `y`. A learner without a guard has the
   statistic `0` and confidences equal to `0`.
8. **Fragile classes.** The quotients $\mathrm{KL}(P_i,P^\pm)/\mathcal K(P_i,m(Q))$ are in `ℝ≥0∞`. The
   sequence is indexed from 0.
9. **Duels.** The stacks are sequences indexed from 0. A duel is a run of the box in LML's array model
   (`Bandits.ArrayModel`), with a sequence of seeds in $[0,1]$, on the unread part of the two stacks
   (`duelArray`). The array model gives the box the law of `trajMeasure`, and the paper's variable
   $U_{j,c,d,\kappa}$ "contains as many independent uniform variables as needed". A chain is a function of
   the seeds and of the two stacks only, as the paper stresses after Definition `def:duel`. Duels are
   numbered from 0.

## Back-translations

No statement is frozen yet. The new definitions, read back from Lean alone:

- `IsLogarithmicBox F box`: for all probability measures `P, Q` in `F` with mean of `P` smaller than
  the mean of `Q`, there is a real `C` such that, for every `T ≥ 2`, the expected number of pulls of
  the arm `0` in `T` rounds on the instance `(P, Q)` is at most `C log T`; and the same holds, with
  another `C`, for the arm `1` on the instance `(Q, P)`.
- `boxRate box P Q`: the limsup in `T` of the expected number of pulls of the arm `0` on `(P, Q)`
  divided by `log T`. `IsOptimalBox F box`: the box is logarithmic, and this rate is at most
  `1 / dInf F P m(Q)` whenever `m(P) < m(Q)`. `boxConstant box ν a`: the largest rate at
  `(ν a, ν o)` over the arms `o` of gap 0.
- `IsRegularPair F P u`: `P ∈ F`, `m(P) < u`, `dInf F P u < ∞` and, for every `ε > 0`, there are two
  laws of `F`, one with mean below `u` and one above, and a probability measure `G`, such that the
  divergences from `P` to the two laws are at most `dInf F P u + ε` and those from `G` are at most `ε`.
- `sequentialConstant F P Q`: the infimum of `boxRate box P Q` over the logarithmic boxes.
  `IsLogarithmicOnGrid F g π`: `π` is batched on `g` and, for every two-armed instance of laws of `F`
  and every arm of positive gap, its expected count up to `t_ℓ` is `O(log t_ℓ)`. `gridConstant F g P Q`:
  the infimum over these `π` of the limsup of the expected count of the arm `0` at `t_ℓ` over
  `log t_ℓ`.
- `IsGuard F Ψ`: `dInf F P m(Q) < ∞` whenever `m(P) < m(Q)` in `F`; for these `P, Q` there are `c > 0`
  and `C > 0` such that independent samples of sizes `1 ≤ n ≤ n'` satisfy `Ψ < c n` with probability
  at most `C exp(-n^{1/C})`; and for `R, Q ∈ F` with `m(R) > m(Q)` there are `R' ∈ F` with
  `m(R') > m(Q)`, `R' = f R` with `f > 0`, and `0 < η ≤ 1/4` such that, for every `n' ≥ 1`, on a set of
  samples `z` of `Q`-probability at least `1 - e^{-η n'}/η`, every `y` of size `n ≥ 1` satisfies
  `∏ f(y_i) ≥ η exp(η Ψ(y; z))` or `Ψ(y; z) = 0`. `IsStrongGuard`: moreover `c` can be larger than
  `dInf F P m(Q)`.
- `IsFragile F`: there are `Q, P⁻, P⁺ ∈ F` with `m(P⁻) < m(Q) < m(P⁺)`, a probability measure with finite
  divergences to `P⁻` and `P⁺`, and a sequence `P_i ∈ F` with `m(P_i) < m(Q)` and finite
  `dInf F P_i m(Q)` that tends to infinity, such that both quotients of the divergence from `P_i` to `P^±`
  by `dInf F P_i m(Q)` have a limsup at most 1.
- `chainCost box T w x y κ`: the number of pulls of the arm `0` when the box plays `T` rounds with the
  seeds `w κ`, the two arms reading the stacks `x` and `y` from the first element that the previous
  duels did not read. `chainVerdict` is `1` if this number is at most `T / 2`, and `0` otherwise.

## Plan of the next pull requests

Drafts of the next definitions, which compile and have no `sorry`, are in `Exploration/P019/`
(outside the library, to be moved to `Incognita/BatchedBandits/` with `git mv`):

- `Lift.lean`: Definitions `def:schedule` (`LiftSchedule`, `LiftSchedule.IsSchedule`,
  `LiftSchedule.IsAdmissible`) and `def:lift` (`Lift.leader`, `Lift.testSize`, `Lift.IsRejected`,
  `Lift.IsAvailable`, `Lift.target`, `Lift.next`, and the learner `lift`), with `isBatched_lift`;
- `LiftLevels.lean`: Definitions `def:levels` and `def:guardlevels` (`liftThree`, `liftZero`,
  `liftZeroGuard`, `liftTwoGuard`, `liftZeroFactor`, `liftTwoFactor`), with the schedule of $\mathsf{Lift}_3$
  checked (`isSchedule_threeEnds`).

Order:

1. these two files, with checks for the other schedules, and their catalogue entries;
2. the remaining definitions: `def:cost`, `def:bad`, `def:pairbox`, `def:unlift`, `def:price`,
   `def:medians`; the classes and the boxes of Corollary `cor:families`; the witnesses;
3. `thm:main`, `cor:equiv`, `thm:lower`, `cor:families`, `thm:schedule`, `prop:regular`;
4. `prop:pair`, `thm:between`, `thm:exact`, `prop:guards`, `cor:ends`, `thm:price`, `prop:free`;
5. the lemmas on the tests and on `Lift`: `lem:params`, `lem:chain`, `lem:votes`, `lem:oneduel`,
   `lem:errors`, `lem:gain`, `lem:service`, `lem:leader`, `lem:plan`, `lem:levels`;
6. the lemmas of the lower bounds and of the reductions: `lem:lln`, `lem:boxlower`, `lem:pairbox`,
   `lem:unlift`.

Decisions already taken in the drafts:

- `lift` computes the chains on the rewards observed before the last decision end, completed by `0`
  (`Lift.histStack`). The paper stops the duels when they ask for an unavailable sample. In both
  cases the conditions $\sigma_k(c,d)\le N_c(s_k)$ and $J_i\bar\Xi_i(c,\hat b_k)\le N_c(s_k)$ decide: if the
  number of rewards read is at most the number available, no completed value was read. The proof
  that both rules take the same decisions is not written in Lean.
- the size of a test is in `ℕ∞`, `⊤` if no `n` satisfies the guard's inequality;
- `lift` is a mixture (decision 3) over the seeds of all the chains.

## Open problems

- The witnesses listed after the table of checks (an optimal box, a regular pair, a guard, a fragile
  class) are missing. An optimal box is the largest one: Corollary `cor:families` takes IMED, KL-UCB
  and the policies of two papers, whose bounds are cited results.
- No node read so far was found ambiguous or false. The proofs of the lower bounds and the explicit
  guards of Proposition `prop:guards` were not read in full for this pull request.
