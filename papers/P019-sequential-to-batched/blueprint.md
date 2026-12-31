# Blueprint of P019-sequential-to-batched

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 27 results to freeze (theorems, propositions, corollaries and lemmas, the cited results
excepted) and 21 definitions. They do not fit in one pull request (AGENTS.md §6.1), so the statements
are split. The first pull request (#708) adds the definitions that do not depend on the algorithm
(classes, boxes, regular pairs, best constants, guards, fragile classes, long batches), the parameters
and the duels, and the tool for the learners' internal randomisation. The second one adds the
algorithm: the schedules, the learner `Lift` and its six versions, the mean costs and the failures of
the tests, and the worst-case factor. Neither freezes a statement. What the next ones add is in "Plan
of the next pull requests" below.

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
| def:duel | definition | Incognita.BatchedBandits.duelArray, Incognita.BatchedBandits.duelCost, Incognita.BatchedBandits.chainRead, Incognita.BatchedBandits.chainCost, Incognita.BatchedBandits.chainVerdict | new (`Duels.lean`); modelling decision 9 |
| def:duel (variables of a level and a pair) | definition | Incognita.BatchedBandits.Lift.Seed, Incognita.BatchedBandits.Lift.seedLaw, Incognita.BatchedBandits.Lift.duelPulls, Incognita.BatchedBandits.Lift.worseVotes, Incognita.BatchedBandits.Lift.testCost, Incognita.BatchedBandits.Lift.meanCost | new (`Incognita/BatchedBandits/Lift.lean`): $\Xi_{j,\kappa}$, the sums of the $Z_{j,\kappa}$, $S_j$ and $\bar\Xi_j$ |
| def:schedule | definition | Incognita.BatchedBandits.LiftSchedule, Incognita.BatchedBandits.LiftSchedule.IsSchedule, Incognita.BatchedBandits.LiftSchedule.IsAdmissible | new (`Lift.lean`); modelling decision 10 |
| def:lift | definition | Incognita.BatchedBandits.lift, Incognita.BatchedBandits.Lift.next, Incognita.BatchedBandits.Lift.leader, Incognita.BatchedBandits.Lift.testSize, Incognita.BatchedBandits.Lift.IsRejected, Incognita.BatchedBandits.Lift.IsAvailable, Incognita.BatchedBandits.Lift.target | new (`Lift.lean`); modelling decisions 11 and 12 |
| def:levels | definition | Incognita.BatchedBandits.liftThree, Incognita.BatchedBandits.liftZero, Incognita.BatchedBandits.LiftSchedule.threeEnds, Incognita.BatchedBandits.LiftSchedule.uninformed, Incognita.BatchedBandits.Grid.doubling | new (`Incognita/BatchedBandits/LiftLevels.lean`); modelling decision 13 |
| def:guardlevels | definition | Incognita.BatchedBandits.liftZeroGuard, Incognita.BatchedBandits.liftTwoGuard, Incognita.BatchedBandits.liftZeroFactor, Incognita.BatchedBandits.liftTwoFactor, Incognita.BatchedBandits.LiftSchedule.forecast, Incognita.BatchedBandits.LiftSchedule.twoEnds | new (`LiftLevels.lean`); modelling decision 13 |
| def:cost | definition | Incognita.BatchedBandits.Lift.expectedCost, Incognita.BatchedBandits.Lift.maxExpectedCost | new (`Incognita/BatchedBandits/LiftFailures.lean`) |
| def:bad | definition | Incognita.BatchedBandits.Lift.wrongVote, Incognita.BatchedBandits.Lift.wrongVerdicts, Incognita.BatchedBandits.Lift.atypicalCost, Incognita.BatchedBandits.Lift.guardFailure, Incognita.BatchedBandits.Lift.wrongRejection | new (`LiftFailures.lean`): $\mathcal B^1_j$ to $\mathcal B^4_j$ and $\mathcal R_k$; modelling decision 14 |
| def:price | definition | Incognita.BatchedBandits.longGridClass, Incognita.BatchedBandits.classPriceFactor | new (`GridClasses.lean`), from P014's `worstFactor`; modelling decision 6 |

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
| `LiftSchedule.IsSchedule` | witnesses `isSchedule_threeEnds`, `isSchedule_twoEnds`, `isSchedule_forecast`, `isSchedule_uninformed`: the schedules of the six learners are schedules on every grid |
| `LiftSchedule.period` | `IsSchedule.period_eq_iff` |
| `Lift.Beats`, `Lift.leader` | `Lift.beats_iff_not_beats`, `Lift.leader_mem_wellSampled` |
| `Lift.testSize`, `Lift.IsRejected`, `Lift.target` | `Lift.testSize_le_iff` (the minimum is attained), exclusion `Lift.not_isRejected_leader`, `Lift.target_le_maxSamples` |
| `Lift.next` | `Lift.pullCount'_next_le`, `Lift.isBelowTarget_next`, `Lift.next_of_forall_not` (the three cases of the rule), `Lift.measurable_next`, `Lift.next_congr` |
| `histStack` | `histStack_congr`; `histStack_eq_observedStack` (relation to P018's `observedStack`, in `Incognita/BatchedBandits/RelationsP019.lean`) |
| `lift` and the six learners | `isBatched_lift`, `isBatched_liftThree` to `isBatched_liftTwoFactor`: batched on every grid |
| `Grid.doubling`, `LiftSchedule.uninformedLevel` | `Grid.doublingEnd_one`, `Grid.isFiner_doubling`, `LiftSchedule.uninformedLevel_doubling`, `LiftSchedule.uninformedLevel_mono`; `LiftSchedule.uninformedLevel_eq_levelOn` (relation to P014's `levelOn`) |
| `Lift.expectedCost`, `Lift.maxExpectedCost` | `Lift.expectedCost_mem_Icc`, `Lift.exists_maxExpectedCost_eq` |
| `Lift.wrongRejection` | `Lift.wrongRejection_subset` ($\mathcal R_k\subset\mathcal B^2_{i_k}$), `Lift.wrongRejection_zero` |
| `longGridClass`, `classPriceFactor` | witness `doublyExp_mem_longGridClass`, exclusion `sequential_notMem_longGridClass`; `longGridClass_subset_gridClass`, `classPriceFactor_unitLaws_le` (relations to P014) |

There is no witness yet, in Lean, of an admissible schedule, of an optimal box, of a regular pair, of a guard or of a fragile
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
   only: the class $\mathcal G_X$ of this paper (Definition `def:price`) is smaller, and it has its own
   Lean name, `longGridClass K X`. The factor $\varrho_{\nu,a}(\Pi,X)$ is `classPriceFactor F π ν a X`.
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
10. **Schedules.** `LiftSchedule` holds four sequences, with the paper's indices ($k\ge1$, $t\ge1$);
    `IsSchedule g` holds the conditions of the first list of Definition `def:schedule`, and
    `IsAdmissible K β₀` is (S1)–(S3). (S2) uses $V_j$, hence the arguments `K` and `β₀`. The levels
    keep the paper's rounds: the level of the round `n` is `D.level (n + 1)`.
11. **Unavailable samples.** `lift` computes the chains on the rewards observed up to the last decision
    end, completed by `0` (`histStack`). The paper stops a duel that asks for an unavailable sample,
    and then says that $\tau_k(c,d)\le N_c(s_k)$ and $J_i\bar\Xi_i(c,\hat o_k)\le N_c(s_k)$ are false. In
    both cases these conditions decide: the arm $d$ (or the leader) has enough samples for all the
    duels, so a completed value is read only if the duels need more than $N_c(s_k)$ samples of $c$, and
    then the condition is false. This equivalence is an argument on paper, not a Lean lemma.
    For the whole history, `histStack` is P018's `TransferBandits.observedStack`
    (`histStack_eq_observedStack`); `lift` needs in addition the cutoff at the last decision end.
12. **`Lift` as one algorithm.** `lift` is the mixture (decision 3) over the seeds of all the chains
    of the deterministic learners `Lift.seeded`. The size of a test is in `ℕ∞`, `⊤` if no `n`
    satisfies the inequality of the guard. A target is a real number, as in the paper. A learner
    without a guard has the statistic `0` and the confidences `0`, for which the guard is not read.
13. **The six learners** are families indexed by the grid. The schedules of $\mathtt{Lift}_0^\varepsilon$,
    $\mathtt{Lift}_0^\Psi$ and $\mathtt{Lift}_0^{X,\varepsilon}$ are one definition, `uninformed g y ε φ`, for
    the factors `y`: $\hat x_k$ is the ratio `Grid.ratio` of the doubled grid $(r_k)$, equal to $1$ at
    $k=1$, or the constant $X$. For $t>r_1$ the level $\lambda_t$ is P014's level `levelOn` (the
    one of `Grid.factorLevel`) on $(r_k)$ instead of P014's thinned grid, for the factors
    $\sqrt{1+\varepsilon}\,y_k$, rounded up (`LiftSchedule.uninformedLevel_eq_levelOn`). For
    $t\le r_1$ it is $1$, as in (eq:level), and `levelOn` is
    $\max(1,(1+\varepsilon)y_1^2\log r_1)$: hence a definition of its own.
14. **Failures.** The events are sets of pairs (seeds, stacks), since the paper stresses that they
    depend only on the stacks, on $U$ and on $j$. The constants $c_{c,o}$ of $\mathcal B^4_j$ are an
    argument `b`, which the statements choose by (G1). $\mathcal R_k$ has the arguments $j=i_k$ and
    $\varphi=\varphi_k$. Without a guard $\mathcal B^4_j$ is empty: the statements then leave it out.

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
- `IsAdmissible K β₀ D`: there are integers `A, k₀ ≥ 1` such that, for `k ≥ k₀`, the level at `s_{k+1}`
  is at most `A i_k`, and more than `K V` of the rounds `t` with `s_k < t ≤ s_{k+1}` have a level at
  least `i_{k+1}`, `V` being taken at the level of `s_{k+1}`; and, for every `δ > 0` and `k` large,
  `log s_{k+2} ≤ (1 + δ φ_k) i_k`.
- `lift e box β₀ Ψ D`: seeds are drawn once. At the round `n < s_1` it pulls the first arm with the
  smallest count. Later, `k` being the largest index with `s_k ≤ n`, it computes a target for each arm
  from the counts and the rewards of the rounds before `s_k`; it pulls the least pulled arm among those
  whose count is below their target, and the leader if there is none.
- `Lift.leader`: among the arms with at least `V_j` samples, the first one with the most wins. Between
  two arms, the later one (in the order) wins if more than `2 m_j` of `4 m_j` duels say that the earlier
  one is worse, and the earlier one wins otherwise. Without such an arm it is the first arm.
- `Lift.IsRejected`: the arm `c` is not the leader, and for some other arm `d` with at least `V_j`
  samples, at least `(1 - η_j) m_j` of `m_j` duels say that `c` is worse than `d`, and the size of the
  test is at most the count of `c`. The size is `S_j(c, d)` if `φ = 0`; otherwise it is the smallest
  `n ≥ max(1, S_j(c, d))` with `Ψ(X_c up to n; X_d up to V_j) ≥ φ j`.
- `Lift.target` at the level `i`: `min(V_i, m_i (Ξ̄_i(c, leader) + 2))` if `c` is rejected, the first
  `J_i` duels of the level `i` against the leader read at most `N_c` samples of `c`, and `J_i T_i` is at
  most the count of the leader; `V_i` otherwise.
- `liftThree`: every end is a decision end, and the level is `⌈log t_{ℓ+2}⌉` in batch `ℓ`. `liftTwoFactor`:
  the same with `⌈(1 + ε) X log t_{ℓ+1}⌉`. `liftTwoGuard`: the same with
  `max_{1≤n≤ℓ} ⌈(log t_{n+1})² / log t_n⌉`, a guard and the confidence
  `min(1, √(max(0, log t_{ℓ+2} / i_ℓ - 1)))`.
- `liftZero`: the decision ends are `r_1 = t_1` and `r_{k+1}`, the first end at least `2 r_k`. The level
  is `1` up to `r_1`, then `max(λ_{r_k}, ⌈(1 + ε) y_k² log t⌉)` for `r_k < t ≤ r_{k+1}`, with `y_1 = 1` and
  `y_k = log r_k / log r_{k-1}`; the tests have the level `1` at `r_1` and the level of the round
  `⌊r_k / 2⌋ + 1` at `r_k`, `k ≥ 2`. `liftZeroGuard`: `ε = 0`, a guard and the confidence `1`.
  `liftZeroFactor`: `y_k = X` for all `k`.
- `Lift.wrongVote`: for some arms `c, d` with `m_c < m_d`, `c` wins the vote against `d`.
  `Lift.wrongVerdicts`, `Lift.atypicalCost`, `Lift.guardFailure`, `Lift.wrongRejection`: as in
  Definition `def:bad`, with the constants `b c o` in `guardFailure`.
- `classPriceFactor F π ν a X`: the supremum, over the grids with long batches and
  `limsup x_ℓ ≤ X`, of the limsup of `𝒦_F(ν_a, m⋆) E[N_a(t_ℓ)] / log t_{ℓ+2}`.

## Plan of the next pull requests

1. the remaining definitions: `def:pairbox`, `def:unlift`, `def:medians`; the classes and the boxes of
   Corollary `cor:families`; the witnesses;
2. `thm:main`, `cor:equiv`, `thm:lower`, `cor:families`, `thm:schedule`, `prop:regular`;
3. `prop:pair`, `thm:between`, `thm:exact`, `prop:guards`, `cor:ends`, `thm:price`, `prop:free`;
4. the lemmas on the tests and on `Lift`: `lem:params`, `lem:chain`, `lem:votes`, `lem:oneduel`,
   `lem:errors`, `lem:gain`, `lem:service`, `lem:leader`, `lem:plan`, `lem:levels`;
5. the lemmas of the lower bounds and of the reductions: `lem:lln`, `lem:boxlower`, `lem:pairbox`,
   `lem:unlift`.

The statements of items 2 and 3 that do not use the definitions of item 1 can be frozen first.

A possible witness of an optimal box and of a regular pair: the laws on $[0,1]$ with mean smaller than
$1$. The learner of P000 on a grid whose ratios tend to $1$ attains the sequential constant there
(`Incognita.BatchedBandits.hyAlg_exists_integral_pullCount_le_of_eq_one`), and the class is convex.

## Open problems

- The witnesses listed after the table of checks (an admissible schedule, an optimal box, a regular pair, a guard, a fragile
  class) are missing. An optimal box is the largest one: Corollary `cor:families` takes IMED, KL-UCB
  and the policies of two papers, whose bounds are cited results.
- No node read so far was found ambiguous or false.
