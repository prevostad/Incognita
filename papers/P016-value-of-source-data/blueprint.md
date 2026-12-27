# Blueprint of P016-value-of-source-data

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:laws | definition | reused: `Incognita.TransferBandits.unitBandits` (instances, P003), `LMLExplore.Identification.unitIntervalLaws` (laws of `𝒫`), Mathlib's `InformationTheory.klDiv`, mean `P[id]` | decision 1; `𝒦_inf(P, μ)` is LMLExplore's `kInfUpper`, as in P013 |
| def:distances | definition | reused from P013: `Incognita.TransferBandits.unitIpm`, `unitDistanceClasses` | "`d` is one of them" is `𝓕 ∈ unitDistanceClasses` |
| def:model | definition | `Incognita.TransferBandits.PriorDataAlgorithm`, `priorGame`, `sourceGame`; stack model: `priorStackMeasure`, `priorStackHist`; reused from P003: `SourceSpace`, `sourceMeasure`, `Source`, `sourceLaw`, `onlineCount`, `sourceCount` | decisions 2, 3, 4; `Incognita/TransferBandits/PriorData.lean`, `SourceStrategy.lean` |
| def:size-rule | definition | reused from P003: `Incognita.TransferBandits.IsSizeRule`, `IsSourceStrategy` | decision 4 |
| def:class | definition | `Incognita.TransferBandits.IsConsistentUnder` (`𝒞(I, N')`), `IsConsistentOnAllSizes` (`𝒞_det(I)`), `unitClosedDriftClass` (`Θ`); `Θ^<`: `unitDriftClass` (P013) | decision 5 |
| ass:pair | definition | `Incognita.TransferBandits.SourceAssumption` | decision 5 |
| def:constant | definition | `Incognita.TransferBandits.unitCeiling` (`β`), `unitLimitKinf` (`𝒦^∞_a`), `IsCriticalArm`; reused from P013: `unitProgramme` (`J_a`), `unitArmConstant` (`D_a`) | `Incognita/TransferBandits/CriticalArm.lean` |
| lem:change | frozen | `Incognita.Statements.P016.change_of_measure` | decisions 3, 6; proof: `Incognita.P016.change_of_measure` |
| lem:change | proved | `Incognita.P016.change_of_measure` | in `Incognita/P016/ExchangeRate.lean`. No induction on the rounds: for fixed prior data and randomisation the learner is a prior game of P003, its numbers of pulls are a size rule (`Incognita.P003.priorCounts_isSizeRule`), and the density of the values read is that of [INC-P003, lem:source-law] (`infinitePi_stackHist_change`, `Incognita/P016/StackChangeOfMeasure.lean`). Then an integral over the prior data, with the Lebesgue decomposition of `P`. Hypothesis not used: `KL(ν_a, ν̃_a) > 0` |
| prop:general | frozen | `Incognita.Statements.P016.exchange_rate_prior_data` | decisions 3, 6; proof: `Incognita.P016.exchange_rate_prior_data` |
| prop:general | proved | `Incognita.P016.exchange_rate_prior_data` | in `Incognita/P016/ExchangeRate.lean`, as in the paper |
| lem:source-lr | frozen | `Incognita.Statements.P016.source_likelihood_ratio` | decision 6; proof: `Incognita.P016.source_likelihood_ratio` |
| lem:source-lr | proved | `Incognita.P016.source_likelihood_ratio` | in `Incognita/P016/SourceData.lean`, from [INC-P003, lem:source-law] (`sourceLaw_eq_withDensity_prod`) and the logarithm of a product in `EReal` |
| lem:lln | frozen | `Incognita.Statements.P016.uniform_lln` | proof: `Incognita.P016.uniform_lln` |
| lem:lln | proved | `Incognita.P016.uniform_lln` | in `Incognita/P016/UniformLLN.lean`: the strong law in the form `Incognita.tendsto_infinitePi_exists_lt_sum_llr`, as `s η/(2B) ≤ (η/2) log T` for `s ≤ B log T` |
| prop:exchange | frozen | `Incognita.Statements.P016.exchange_rate_source` | proof: `Incognita.P016.exchange_rate_source` |
| prop:exchange | proved | `Incognita.P016.exchange_rate_source` | in `Incognita/P016/ExchangeRateSource.lean`, as in the paper, with a fixed small `γ > 0` instead of `γ_T → 0` in case (B). The game is brought to the stack model of prop:general by `exists_priorGame_eq_map_priorStackHist` (`Incognita/P016/SourceGameStack.lean`). Instance not used: `[MeasurableSingletonClass ι]` |
| cor:same-laws | frozen | `Incognita.Statements.P016.offline_same_laws` | decision 7; proof: `Incognita.P016.offline_same_laws` |
| cor:same-laws | proved | `Incognita.P016.offline_same_laws` | in `Incognita/P016/SameLaws.lean`, as in the paper; Step 1 (`κ_a > 0`) is `Incognita.P013.kInfUpper_unitIntervalLaws_pos` |
| lem:perturb | frozen | `Incognita.Statements.P016.strict_alternatives` | decision 8; proof: `Incognita.P016.strict_alternatives` |
| lem:perturb | proved | `Incognita.P016.strict_alternatives` | in `Incognita/P016/StrictAlternatives.lean`, as in the paper, with `1 - s = e^{-η}`. Hypotheses not used: those on `P, P'` and the finiteness of the divergences |
| thm:main | frozen | `Incognita.Statements.P016.sample_path_lower_bound` | (i), (ii) and (iii); decision 7; proof: `Incognita.P016.sample_path_lower_bound` |
| thm:main | proved | `Incognita.P016.sample_path_lower_bound` | in `Incognita/P016/SamplePathLowerBound.lean`, as in the paper: Step 1 is `tendsto_bounded`, Step 2 `tendsto_box`, Steps 3 and 4 `tendsto_not_critical`, with the law `Q` of Step 4 from `exists_inner_alternative` (`Incognita/P016/InnerAlternative.lean`), Step 5 `eventually_lintegral_ofReal_le` (`Incognita/P016/SameLaws.lean`) |
| lem:convex | frozen | `Incognita.Statements.P016.constant_convex` | proof: `Incognita.P016.constant_convex` |
| lem:convex | proved | `Incognita.P016.constant_convex` | in `Incognita/P016/ConstantConvex.lean`, as in the paper: joint concavity of the programme (`le_unitProgramme_convexComb`) and `Incognita.P013.one_lt_unitProgramme`. Hypotheses not used: `K ≥ 2`, `𝓕 ∈ unitDistanceClasses`, `L_k > 0`, and `ν'` on `[0, 1]` |
| def:drift | definition | `Incognita.TransferBandits.severalSourceClass`, with the bands `meanBand` (P003), `strictMeanBand`, `oneSidedMeanBand`, `strictOneSidedMeanBand` (P008) | decision 9; `Incognita/TransferBandits/SeveralSources.lean` |
| lem:alt-several | frozen | `Incognita.Statements.P016.several_sources_alternative` | decisions 9, 10; proof: `Incognita.P016.several_sources_alternative` |
| lem:alt-several | proved | `Incognita.P016.several_sources_alternative` | in `Incognita/P016/SeveralSourcesAlternative.lean`, as in the paper. [INC-P008, Lemma `lem:window`] is about LMLExplore's `dInf` (means `> μ`), the statement about its `kInfUpper` (means `≥ μ`); they are equal below `1` (`dInf_unitLaws_eq_kInfUpper`). The window of the source laws has width `L^{(i)}_a`, instead of `η < 2 min_i L^{(i)}_a`. Hypothesis not used: `K ≥ 2` |
| thm:several | frozen | `Incognita.Statements.P016.several_sources_lower_bound` | both claims; decisions 7, 9, 10; proof: `Incognita.P016.several_sources_lower_bound` |
| thm:several | proved | `Incognita.P016.several_sources_lower_bound` | in `Incognita/P016/SeveralSources.lean`, as in the paper: Step 1 is `mul_add_sum_lt_of_lt`, Step 3 `exists_level_of_source`, Steps 2 to 4 `tendsto_several_sources`, Step 5 `eventually_lintegral_ofReal_le` |
| prop:scale | frozen | `Incognita.Statements.P016.learner_rate` | both claims; decisions 7, 11; proof: `Incognita.P016.learner_rate` |
| prop:scale | proved | `Incognita.P016.learner_rate` | in `Incognita/P016/LearnerRate.lean`: Step 1 is `eventually_constant_le`, by contradiction from sizes that break the bound (the paper takes near-maximal sizes), Step 2 `exists_monotone_tendsto_eventually`; `D_a ≥ 1/𝒦^∞_a` is `inv_unitLimitKinf_le` |
| lem:ceiling | frozen | `Incognita.Statements.P016.ceiling_formula` | eq:ceiling and the Lipschitz bound; proof: `Incognita.P016.ceiling_formula` |
| lem:ceiling | proved | `Incognita.P016.ceiling_formula` | in `Incognita/P016/CeilingFormula.lean`. eq:w1-cdf is Tau Ceti's formula for `W₁` on the line. For `TV` and `KS` the law that attains the ceiling is that of [INC-P013, lem:tv-max-mean] (`Incognita.P013.exists_integral_id_eq`), whose mean is read from the clipped mean `integral_max_eq`; for the mean gap and `W₁` it is `(1 - s) P + s δ_1`, with the same mean as the paper's law of `X + u(1 - X)` |
| cor:nobest | frozen | `Incognita.Statements.P016.no_best_learner` | decision 11; proof: `Incognita.P016.no_best_learner` |
| cor:nobest | proved | `Incognita.P016.no_best_learner` | in `Incognita/P016/NoBestLearner.lean`. The bound on `π` is prop:scale, as in the paper. The statement asks only that `π'` exists: instead of Capped-Transfer and thm:tight, it is the learner of `exists_cappedExplore` (`Incognita/P016/CappedExplore.lean`), which explores the arms in the decreasing order of the caps `sourceCeiling`, with cap `2` for the sources of less than `⌊g(T) log T⌋` values, and then follows the empirical means. Only the source of `a` is nonempty (the paper gives the same size to every arm) |
| prop:peek | frozen | `Incognita.Statements.P016.stopping_property_needed` | decision 12; proof: `Incognita.P016.stopping_property_needed` |
| prop:peek | proved | `Incognita.P016.stopping_property_needed` | in `Incognita/P016/StoppingProperty.lean`: the sizes and the decoding are those of the paper, with a slower `n_T` (`2 n_T³ ≤ log T` for large `T`). The learner is that of `exists_cappedExplore` with the decoded caps, instead of the capped UCB index: its choice at a horizon needs only one deviation bound, so lem:cap-event is not used. `K ≥ 2` is used only for a nonempty set of arms |
| def:rounded | definition | `Incognita.TransferBandits.cappedRate` (`δ⁺_t`); reused from P013: `IsBonus`, `IsFastGridSchedule`, `gridIndex` (`U_k(t, ℓ)`), `RoundingSeed`, `seedMeasure` | decision 13; `Incognita/TransferBandits/CappedTransfer.lean` |
| def:tight | definition | `Incognita.TransferBandits.CappedSchedule`, `cappedTransfer`, with `lowerConfidence`, `leader`, `sourceCeiling`, `IsDropped`, `keptPolicyMeasure`, `cappedKernel`, `seededCapped` (alg:tight) | decisions 13, 14, 15; schedules exist for every rate `g`: `exists_cappedSchedule` (the schedule of eq:tau, `Incognita/TransferBandits/CappedTransferChecks.lean`) |
| thm:tight | frozen | `Incognita.Statements.P016.capped_upper_bound` | (i) and (ii); decisions 7, 16; proof: `Incognita.P016.capped_upper_bound` |
| thm:tight | proved | `Incognita.P016.capped_upper_bound` | in `Incognita/P016/CappedUpperBound.lean`, with the steps of the paper. (eq:decomp) is `exists_setLIntegral_onlineCount_le`, (eq:late) is in `exists_setLIntegral_onlineCount_large_le`. The sums of Steps 1 and 4 are one lemma, `exists_forall_lintegral_onlineCount_le` (`Incognita/P016/CappedDecomposition.lean`): on a path, the rounds `t` with `u ≤ t ≤ m u` for some bad round `u` are at most `2 m` times the sum of the bad `u` (atypical samples) and of the `2^j` of the bad blocks (low index), so the sum over `t` is taken before the expectation; `m = 1` gives Step 1, `m = 2K` Step 4. The largest number of pulls is at least `⌊t/K⌋` instead of `3t/(4K)` |
| sec:proof-tight | definition | `Incognita.TransferBandits.TypicalTarget` (`𝒯_t`), `TypicalSamples` (`𝒢_t`), `cappedIndex` (`U_k(t)`), `HasLowOptimalIndex` (`𝓛_t`) | decision 19; `Incognita/TransferBandits/CappedTransferEvents.lean` |
| lem:cap-event | frozen | `Incognita.Statements.P016.typical_samples` | both claims; decision 19; proof: `Incognita.P016.typical_samples` |
| lem:cap-event | proved | `Incognita.P016.typical_samples` | in `Incognita/P016/TypicalSamples.lean`: Hoeffding's inequality at each `s ≤ t` (`measure_exists_sqrt_le_abs_sub_le`), and [INC-P013, lem:w1-emp(b)] with a geometric series for the source samples (`measure_exists_sqrt_le_unitIpm_le`). `K ≥ 2` is not used |
| lem:opt | frozen | `Incognita.Statements.P016.optimal_index_block` | decision 20; proof: `Incognita.P016.optimal_index_block` |
| lem:opt | proved | `Incognita.P016.optimal_index_block` | in `Incognita/P016/OptimalIndex.lean`. Steps 1 and 2 are `Incognita.P013.exists_sourceCost_rounds`: the one-round lemmas of [INC-P013, lem:opt-fast] are now stated for a set of rounds and any learner that reads the seed, and P013 uses them for one round. `exists_forall_optimal_index_block_le` gives a `j₀` that depends on the schedule only (needed for prop:price(ii)). `K ≥ 2` and `L > 0` are not used |
| lem:cap-opt | frozen | `Incognita.Statements.P016.pull_consequences` | (a), (b) and (c); decision 21; proof: `Incognita.P016.pull_consequences` |
| lem:cap-opt | proved | `Incognita.P016.pull_consequences` | in `Incognita/P016/PullConsequences.lean`, as in the paper. `ae_forall_pull_consequences` is the version for one round, with the conditions on the round as hypotheses (needed for prop:price(ii), whose thresholds are explicit); `eventually_schedule_conditions` gives those that depend on the schedule only. `K ≥ 2` and the measurability of the sizes are not used |
| lem:sub | definition | `Incognita.TransferBandits.enlargedPairCost` (`Φ^M_s`), `enlargedSubCount` (`Σ_T`) | decision 22; `Incognita/TransferBandits/CappedTransferEvents.lean` |
| lem:sub | frozen | `Incognita.Statements.P016.high_index_count` | (a); decisions 21, 22; proof: `Incognita.P016.high_index_count` |
| lem:sub | proved | `Incognita.P016.high_index_count` | (a), in `Incognita/P016/SuboptimalCount.lean`: `programme_le_of_le_lawIndex` (the index is attained, by compactness) and the injectivity of the pair (arm, previous pulls). `K ≥ 2`, `L > 0`, `μ_a < μ⋆`, the drift condition and the values of the source in `[0, 1]` are not used |
| lem:sub | frozen | `Incognita.Statements.P016.high_index_count_mean` | (b); decision 22; proof: `Incognita.P016.high_index_count_mean` |
| lem:sub | proved | `Incognita.P016.high_index_count_mean` | (b), in `Incognita/P016/SuboptimalMean.lean`. Step 4 is `unitProgramme_le_enlarged` (with `σ/L` for `log(1 + σ/L)`). The partition of Steps 1 and 2 is that of `Incognita.P013.exists_uniform_margin`; `exists_enlarged_margin` cuts the source weight at a level `C`, the paper's `c_R`, because the cost of the mixture grows with the weight. `K ≥ 2` and the measurability of the event are not used |
| cor:exact | frozen | `Incognita.Statements.P016.exact_asymptotics` | the three claims; decision 7; proof: `Incognita.P016.exact_asymptotics` |
| cor:exact | proved | `Incognita.P016.exact_asymptotics` | in `Incognita/P016/ExactAsymptotics.lean`, as in the paper: consistency is `cappedTransfer_isConsistentUnder`, the use of thm:main(i), (ii) `tendsto_measure_onlineCount_lt`, the identity for the absolute value `lintegral_ofReal_abs_sub_le` |
| cor:budget | frozen | `Incognita.Statements.P016.deterministic_sizes_best` | both claims; decision 17; proof: `Incognita.P016.deterministic_sizes_best` |
| cor:budget | proved | `Incognita.P016.deterministic_sizes_best` | in `Incognita/P016/SourceBudget.lean`. The lower bound is that of the paper (`hasTightRatio_of_lintegral_le`, Markov; `ofReal_le_lintegral_of_convexOn`, Jensen; `eventually_constant_mean_le`). For the attainment, the sizes `⌊c⋆_k log T⌋` are within the budget, so the lower bound applies to them, and the upper bound is thm:tight(i) (`limsup_cappedTransfer_le`), instead of cor:exact. `μ⋆ = 1` is not a separate case (`continuousOn_antitoneOn_unitArmConstant`) |
| prop:price | frozen | `Incognita.Statements.P016.price_every_learner` | (i); decision 18; proof: `Incognita.P016.price_every_learner` |
| prop:price | proved | `Incognita.P016.price_every_learner` | (i), in `Incognita/P016/PriceEveryLearner.lean`. The density `1 + θ (y - m(ν'_a))` is clipped outside `[0, 1]` (`exists_tilt`). The source term is bounded by Chebyshev's inequality for the sum of the `-log (1 + θ g)` (`measure_lt_priorLogRatio_le`), the online term by the bound of the log-likelihood ratio of a mixture; the statement at one horizon, with explicit conditions, is `exists_alternative_of_le` |
| prop:price | frozen | `Incognita.Statements.P016.price_capped` | (ii); decision 18; proof: `Incognita.P016.price_capped` |
| prop:price | proved | `Incognita.P016.price_capped` | (ii), in `Incognita/P016/PriceCapped.lean`, as in the paper: `ae_forall_pull_consequences` at the rounds `t ≥ u`, and `exists_forall_lintegral_onlineCount_le` with `m = 1`, whose constant and threshold depend on `K` and the schedule only |

## Modelling decisions

1. **Laws, distances, constant.** As in the blueprint of P013 (decisions 1 to 5, 7): laws are
   measures on `ℝ` carried by `[0, 1]`, `KL` is `klDiv`, `d` is `unitIpm 𝓕` with
   `𝓕 ∈ unitDistanceClasses`, `D_a(c)` is the real `unitArmConstant 𝓕 L ν ν' a c`. For `μ⋆ = 1` it is
   `0` in Lean, as the paper says.
2. **Source stacks indexed by any finite set.** The source objects of P003 (`SourceSpace`,
   `sourceMeasure`, `IsSizeRule`, `sourceData`, `sourceLaw`) make sense for any index type; here it
   is a finite type `ι`, the paper's `𝒥`: `ι = α` for one source, `ι = α × Fin m` for `m` sources.
   P003's `TransferAlgorithm α` reads a `Source α` indexed by the arms, so a new type of learner is
   needed: `PriorDataAlgorithm 𝒵 α`, with prior data in any measurable space `𝒵`. It covers
   prop:general (arbitrary `Z`) and `𝒵 = Source ι`. For `ι = α` the game is P003's
   (`priorGame_toPriorData`, `sourceGame_toPriorData`). Rejected: LML's `Algorithm 𝒵 α ℝ`, whose
   learner observes an element of `𝒵` at every round: the prior data would be repeated in the
   history, and P003 already chose a separate source phase.
3. **Two forms of the game.** `priorGame` and `sourceGame` have the randomisation `V` in the kernels
   of the learner, as in P003; they are enough for every event on the source data, the numbers of
   samples and the numbers of pulls. lem:change and prop:general use events on `V` and on values of
   the target stack that the learner may not have observed (`G_T(δ)`): they are stated in the stack
   model, with explicit `(Z, V, (X_{k,i}))` (`priorStackMeasure`) and choice functions `f n`
   (`priorStackHist`, which is `stackHist` of P010 for fixed `Z` and `V`).
4. **The learner may depend on `T`; the strategy.** Def:model allows it, so a learner is a sequence
   `π : ℕ → PriorDataAlgorithm (Source ι) α`, and the game at horizon `T` is that of `π T`. A source
   strategy is `ρ : ℕ → SourceSpace ι → ι → ℕ`; it is asked to be measurable, or a size rule at every
   `T` (`IsSourceStrategy`). The value at `T = 0` is an artefact of the indexing: every claim is a
   limit, except "not made of size rules" in prop:peek, which is stated for `T ≥ 1` (decision 12), and
   the suprema over `T`, where `T = 0` adds the value `0` (decision 11). The prior randomisation `U'`
   is P003's sequence of independent uniform variables, where the paper has a variable with values in
   any measurable space `𝒰` (as in decision 6 of P013).
   Nothing is lost (a modelling remark, not formalised). There are countably many events
   `{N'(T) = n}`, each in a product σ-field, so they involve countably many measurable sets `A_m` of
   `𝒰`, and `U'` enters the sizes only through `W = (1_{A_m}(U'))_m`, with values in `{0,1}^ℕ`. The
   law of `W` is the image of a sequence of uniform variables by a measurable map. For a size rule
   the event `{N'(T) = n}` still depends only on `W` and on the values in the box of `n`. (The events
   written with `W` may fail to be a partition only for values of `W` in a null set, which does not
   depend on `ν'`; put `N' = 0` there.) So the law of the source data is the same for every `ν'`, and
   with it the consistency of the learner, Assumption ass:pair and the claims.
5. **Consistency and Assumption ass:pair.** `IsConsistentUnder I ρ π` is `𝒞(I, N')` for any class `I`
   of pairs of kernels; with deterministic sizes and one stack per arm it is P013's
   `IsConsistentOnSizes` (`isConsistentUnder_constSize_iff`). `IsConsistentOnAllSizes I π` is
   `𝒞_det(I)`: on `I = meanBand L`, with one stack per arm and a learner that does not depend on `T`,
   it is the class `𝒞^det_L` of P010, `IsConsistentAgainst L deterministicStrategies`
   (`isConsistentOnAllSizes_meanBand_iff`). In `SourceAssumption`, case (B) asks
   that the sizes be measurable, which is part of def:model, and `max_j` is a `Finset.sup` of natural
   numbers. `Θ` is closed here (`≤ L_k`), and P013's `unitDriftClass` is `Θ^<`; for the mean gap `Θ`
   is P003's `meanBand L` (`unitClosedDriftClass_unitMeanClass`).
   The ceiling `unitCeiling` is the counterpart on `[0, 1]` of P002's `reachGain` (the ceiling minus
   the mean, for laws on a finite set `S`): `m(P) + ω_d(P) ≤ β(P, l)` for `P` carried by `S`
   (`vecMean_add_reachGain_le_unitCeiling`).
6. **Likelihood ratios.** `λ` is `priorLogRatio P P'`, in `EReal`: `ENNReal.log` of Mathlib's density,
   and `⊤` where `P` is singular to `P'`. For the source data `P ≪ P'`, and lem:source-lr uses
   `ENNReal.log` of the densities directly, almost surely under the alternative. For the target
   samples, `log (dν_a/dν̃_a)` is Mathlib's real `llr`: it differs from the paper's only where the
   density is `0` or `∞`, a null set of `ν_a`.
7. **Lower limits of differences.** "`liminf_T (E[N_a(T)]/log T - E[y_T]) ≥ 0`" is written "for every
   `ε > 0`, for all large `T`, `E[y_T] ≤ E[N_a(T)]/log T + ε`", with lower integrals in `ℝ≥0∞`. Both
   expectations are finite for `T ≥ 2`, so this is the paper's claim, without junk values. For
   cor:same-laws, `ENNReal.ofReal` is the positive part.
8. **Statements on one arm.** lem:perturb is about `P = ν_a`, `P' = ν'_a`, `l = L_a` and `μ = μ⋆`, as
   decision 10 of P013.
9. **Several sources.** The stacks are indexed by `α × Fin m`, the pair `(k, i)` being the source `i`
   of the arm `k`. The four classes of def:drift are one definition, `severalSourceClass B L`: every
   source satisfies the condition `B` of one source, for the four sets `B` of P003 and P008. The
   lemmas `mem_severalSourceClass_*` give the four classes as the paper writes them.
10. **`𝒦_inf` in thm:several.** `𝒦_a` and `𝒦^{(i)}_a` are LMLExplore's `kInfUpper`, in `ℝ≥0∞`. `1/𝒦_a`
    is the inverse in `ℝ≥0∞`, `0` for `𝒦_a = ∞` (`μ⋆ = 1`), as in the paper; `𝒦_a > 0` for a
    suboptimal arm. The `𝒦^{(i)}_a` are finite (levels below `1`), so `toReal` loses nothing.
11. **Lower limits of ratios.** `liminf_T E[N_a(T)]/log T` is a `liminf` in `ℝ≥0∞`, and `1/𝒦^∞_a` the
    inverse in `ℝ≥0∞`. `sup_{T ≥ 1}` includes `T = 0`, where the number of pulls is `0`. In
    cor:nobest the paper's critical arm is a suboptimal arm (def:constant), a separate hypothesis in
    Lean. The learner `π'` is only asserted to exist: `Capped-Transfer` is in the proof.
12. **Sizes in prop:peek.** The claims on the sizes (not size rules, uniform limit, limit of the
    constant) are on the stacks with values in `[0, 1]` (`unitSourceSpace`, `IsUnitSizeRule` of
    P003): on real stacks, a strategy that breaks the stopping property only outside `[0, 1]`, a null
    set, would pass for "not made of size rules". The latter is the negation of "a size rule for
    every `T ≥ 1`", the form of case (A). The horizons of def:model are `T ≥ 1`; this claim is not a
    limit, so `T = 0` is excluded explicitly: a strategy that breaks the stopping property only at
    `T = 0` would otherwise pass.
13. **Schedule and index.** A schedule is one structure, `CappedSchedule`, with the five sequences and
    every condition of def:rounded and def:tight; the frozen statements take any `S : CappedSchedule`.
    Sequences are indexed by `ℕ`, and the conditions on `M_t`, `σ_t`, `τ_t` are for `t ≥ 1`. The index
    is P013's `gridIndex`, for the bounds `L_k + σ_t` and the rate `cappedRate`. This rate is not P013's
    `bonusRate`, whose `δ_t` has `log log` with the factor `1` (`cappedRate_eq_bonusRate_add`).
14. **The dropping rule.** It is read on the source data and the history of `t` rounds. `μ̂_k(t)` is the
    mean of the raw rewards (LML's `empMean'`). "The smallest arm" is the first one for the
    enumeration `Fintype.equivFin α`, which also orders the first `K` rounds. The ceiling is
    `unitCeiling` at the empirical law of the source values projected on `[0, 1]`: the projection
    changes nothing for values in `[0, 1]` (`sourceCeiling_eq`), hence nothing almost surely for the
    instances of the paper, and it makes the rule measurable on the whole space.
    The bound and the leader are functions of a finite history, which a policy can read. LMLExplore's
    `lcbIndex` and `lcbArm` are the same objects on infinite random sequences, at the level
    `4 log (t ∨ 3)`: for an arm already pulled, the bounds are equal (`lowerConfidence_eq_lcbIndex`);
    once every arm has been pulled, the leader and `lcbArm` have the same bound and differ only in the
    rule for ties (`lowerConfidence_leader_eq_lcbIndex_lcbArm`).
15. **The learner.** As P013's rounded learners: a transfer learner of P003 for each rounding seed
    (`seededCapped`), then the learner that has the law of the game of the mixture over the seed
    (`cappedTransfer`, `lintegral_gameMeasure_cappedTransfer`). The law of the game is all that the
    statements on it use. Ties are uniform draws in the policy, instead of the paper's `V_t`. The
    learner does not use the horizon; `toPriorData` makes it a learner of this paper.
    At a history where no arm is dropped, `seededCapped` draws its arm as P013's `seededTransfer` with
    the bounds `L_k + σ_t` and the rate `cappedRate` (`seededCapped_policy_eq_seededTransfer`).
16. **Upper limits of differences.** As decision 7: "`limsup_T (E[N_a(T)]/log T - E[y_T]) ≤ 0`" is "for
    every `ε > 0`, for all large `T`, `E[N_a(T)]/log T ≤ E[y_T] + ε`", in `ℝ≥0∞`. In (i) and in the
    last claim of (ii), "for all large `T`" may depend on the strategy, as in the paper; in the
    middle claim of (ii) the constant `C` comes before the strategy and `T`. "Every source
    strategy" is every sequence of measurable size maps.
17. **Budget.** The regret is `∑_k (μ⋆ - μ_k) E[N_k(T)]`, in `ℝ≥0∞`, as in P013's `exact_regret`. The
    paper writes a minimum: that it is attained is a claim of the frozen statement, and the two other
    claims are for every minimiser `c⋆`.
18. **prop:price.** Two statements, since the learner, the distances and the constants differ. In (i),
    the instance of the conclusion has `a` as its only optimal arm, so its gaps are
    `m(ν̃_a) - m(ν̃_k)`, `k ≠ a`; the smallest one is given by `IsLeast`. In (ii), `u₀` and `C` are chosen
    after `K` and the schedule only: the set of arms (of cardinality `K`), the distance and `L` come
    after them. The horizon is fixed there, so a strategy is one measurable size map.
19. **Typical samples.** `𝒯_t` and `𝒢_t` are predicates on the stacks, with `r_t = √(8/g(t))` and `W₁`
    as `unitIpm unitW1Class`; the empirical law of `n` values is `n⁻¹ ∑ δ`, as in P013's
    `w1_empirical`. They do not read the learner nor the sizes, so their probabilities are under the
    laws of the stacks (LML's `streamMeasure ν` and P003's `sourceMeasure ν'`). lem:cap-event does
    not use `d`, `L` nor `a`: every pair of instances is in `Θ` for `L ≡ 1`, so it is stated for all.
20. **lem:opt.** The probability is that of the seed and of the game of `seededCapped`, as in P013's
    `fast_optimal_arm`. The number `T` of rounds played and the size map `N` are separate: the learner
    does not use the horizon, and `N` may be the sizes `N'(T')` of any horizon `T'`. For
    `T ≥ 2^{j+1} - 1` the event is that of the paper.
21. **Claims on one path.** As P013's `suboptimal_arm_count`: for every seed, every source point with
    values in `[0, 1]` (`unitSourceSpace`), every size map and the section of `seededCapped` at these
    source data, almost surely on LML's `arrayMeasure ν`. "Uniform" constants are chosen after the
    instance and before the sizes, as defined at the start of sec:proof-tight. (The proof of
    prop:price(ii) needs thresholds that depend on `K` and the schedule only: it reads the proofs of
    lem:opt and lem:cap-opt, not their statements.)
22. **lem:sub.** `Φ^M_s` is P002's `programme` on the grid `unitGrid M`, with the bound `L_a + σ_s`, the
    level `μ⋆ - σ_s` and the weights `s` and `N'_a`, as P013's `unitGridProgramme` with empirical laws
    in place of `ν_a` and `ν'_a`. In (b), the event `𝓔` is a measurable set of the source space, and
    `θ` is chosen after `γ` and before `T`, the sizes and `𝓔`.

## Back-translations

Common setting of `exchange_rate_source`, `offline_same_laws` and `sample_path_lower_bound`, from the
Lean alone. A finite set of at least two arms, a finite set `ι` of source stacks. The stacks hold
independent values, those of the stack `j` of law `ν'_j`, and there is an independent sequence of
uniform variables. For each `T`, sizes `N'_j(T)` are functions of all this, and the learner `π T` gets
the sizes and the first `N'_j(T)` values of each stack, then plays `T` rounds against `ν`; `N_a(T)` is
its number of pulls of `a`. "Assumption (A/B)" on a class `I` of pairs: either, for every `T`, the sizes
are measurable and `{N'(T) = n}` depends only on the uniform variables and on the first `n_j` values of
each stack, and `E[N_k(T)]/T^c → 0` for every pair of `I`, every `k` with `m(ν_k) < μ⋆` and every
`c > 0` when the sizes are `N'(T)`; or the sizes are measurable, this consistency holds for every
sequence of constant sizes, and `log(1 + max_j N'_j(T))/log T → 0` in probability under `ν'`.

### `Incognita.Statements.P016.change_of_measure` (lem:change)

From the Lean alone: two instances `ν, ν̃` on `[0, 1]` with at least two arms, equal except at `a`,
with `0 < KL(ν_a, ν̃_a) < ∞`. The prior data have the law `P` or `P'`, the randomisation the law `Q`
in both cases, and the reward stacks are independent i.i.d. sequences. A learner chooses the arm of
each round by a measurable function of the prior data, the randomisation and the history. For every
`T`, every measurable set `E` of triples (prior data, randomisation, history of `T` rounds) and every
real `v`, the probability under `(P, ν)` that the triple is in `E` and that `λ`, plus the sum of the
log-likelihood ratios of the first `N_a(T)` values of the stack of `a`, is at most `v`, is at most
`e^v` times the probability of `E` under `(P', ν̃)`. Here `λ = log (dP/dP')`, `+∞` on the singular part.

Difference with the paper's node: none. (`T ≥ 2` in prop:general concerns `G_T(δ)`; the lemma is for
every `T`.)

### `Incognita.Statements.P016.exchange_rate_prior_data` (prop:general)

From the Lean alone: same setting, `κ = KL(ν_a, ν̃_a)`, `δ ∈ (0, 1)`. `G_T` is the event that the sum of
the log-likelihood ratios of the first `s` values of the stack of `a` is at most
`κ s + (δ/2) log T` for all integers `1 ≤ s ≤ log T/κ`. Then `P(G_T) → 1`; and for every learner and
every `T ≥ 2` with `log T ≤ κ T/2`, the probability of `G_T` and `max(λ, 0) + κ N_a(T) ≤ (1 - δ) log T`
is at most `2 T^{-δ/2}` times the expectation of `T - N_a(T)` under `(P', ν̃)`.

Difference with the paper's node: none.

### `Incognita.Statements.P016.source_likelihood_ratio` (lem:source-lr)

From the Lean alone: source laws `ν', ν̃'` on `[0, 1]` with `ν'_j ≪ ν̃'_j` for every `j`, and a size rule
`N`. The law of the source data under `ν'` is absolutely continuous with respect to that under `ν̃'`,
and, almost surely under `ν̃'`, the logarithm of its density at the source data is the sum over `j`
and over `i < N_j` of `log (dν'_j/dν̃'_j)(X'_{j,i})`.

Difference with the paper's node: `U'` is a sequence of uniform variables, without loss
(decision 4).

### `Incognita.Statements.P016.uniform_lln` (lem:lln)

From the Lean alone: laws `P, Q` on `[0, 1]` with `KL(P, Q) < ∞`, independent variables of law `P`, and
`B, η > 0`. The probability that, for all integers `1 ≤ s ≤ B log T`, the sum of the log-likelihood
ratios of the first `s` variables is at most `KL(P, Q) s + η log T` tends to `1` as `T → ∞`.

Difference with the paper's node: none.

### `Incognita.Statements.P016.exchange_rate_source` (prop:exchange)

From the Lean alone: a set `I` of pairs of instances on `[0, 1]`, `(ν, ν') ∈ I`, Assumption (A/B) on
`I`, an arm `a` with `m(ν_a) < μ⋆`, and `(ν̃, ν̃') ∈ I` with `ν̃_k = ν_k` for `k ≠ a`, `m(ν̃_a) > μ⋆`,
`KL(ν_a, ν̃_a) < ∞` and `KL(ν'_j, ν̃'_j) < ∞` for every `j`. For `δ ∈ (0, 1)`, the probability that
`KL(ν_a, ν̃_a) N_a(T) + ∑_j KL(ν'_j, ν̃'_j) N'_j(T) ≤ (1 - δ) log T` tends to `0`.

Difference with the paper's node: `U'` is a sequence of uniform variables, without loss
(decision 4).

### `Incognita.Statements.P016.offline_same_laws` (cor:same-laws)

From the Lean alone: a set `𝒬` of laws on `[0, 1]`; `I` is the set of the pairs `(ν, ν)` with every
`ν_k ∈ 𝒬`; `(ν, ν) ∈ I`, one source stack per arm, Assumption (A/B) on `I`, and an arm `a` with
`m(ν_a) < μ⋆`. If `κ`, the infimum of `KL(ν_a, Q)` over the `Q ∈ 𝒬` with `m(Q) > μ⋆`, is finite, then
`κ > 0`; for every `ε > 0` the probability that `N_a(T) < (1/κ - N'_a(T)/log T - ε) log T` tends to
`0`; and for every `ε > 0` and all large `T`, `E[(1/κ - N'_a(T)/log T)_+] ≤ E[N_a(T)]/log T + ε`.

Difference with the paper's node: `U'` is a sequence of uniform variables, without loss
(decision 4); decision 7 for the form of the last claim.

### `Incognita.Statements.P016.strict_alternatives` (lem:perturb)

From the Lean alone: one of the four distances, `l > 0`, laws `P, P'` with `d(P, P') ≤ l` and
`m(P) < μ < 1`, laws `Q, Q'` with `m(Q) ≥ μ`, `d(Q, Q') ≤ l`, `KL(P, Q) < ∞` and `KL(P', Q') < ∞`, and
`η > 0`. There are laws `Q̃, Q̃'` with `m(Q̃) > μ`, `d(Q̃, Q̃') < l`, `KL(P, Q̃) ≤ KL(P, Q) + η` and
`KL(P', Q̃') ≤ KL(P', Q') + η`.

Difference with the paper's node: none in content (decision 8).

### `Incognita.Statements.P016.sample_path_lower_bound` (thm:main)

From the Lean alone: one of the four distances, bounds `L_k > 0`; `I` is the class of the pairs of
instances on `[0, 1]` with `d(ν_k, ν'_k) ≤ L_k` for every `k`, or the one with `<`; `(ν, ν') ∈ I`, one
source stack per arm, Assumption (A/B) on `I`, and an arm `a` with `m(ν_a) < μ⋆`. Write
`x_T = N'_a(T)/log T`. (i) For all `ε, B > 0`, the probability that `N_a(T) < (D_a(x_T) - ε) log T` and
`N'_a(T) ≤ B log T` tends to `0`. Call `a` critical if the supremum of the means of the laws within
`L_a` of `ν'_a` is `μ⋆ < 1` and some law of mean at least `μ⋆` within `L_a` of `ν'_a` has a finite
divergence from `ν_a`. (ii) If `a` is not critical, then for every `ε > 0` the probability that
`N_a(T) < (D_a(x_T) - ε) log T` tends to `0`. (iii) If `a` is not critical, or if the laws of `x_T`,
`T ≥ 2`, are tight, then for every `ε > 0` and all large `T`, `E[D_a(x_T)] ≤ E[N_a(T)]/log T + ε`.

Difference with the paper's node: `U'` is a sequence of uniform variables, without loss
(decision 4); decision 7 for the form of (iii).

### `Incognita.Statements.P016.constant_convex` (lem:convex)

From the Lean alone: at least two arms, one of the four distances, bounds `L_k > 0`, instances
`ν, ν'` with laws on `[0, 1]`, and an arm `a` with `m(ν_a) < μ⋆`. The real function `c ↦ D_a(c)`, the
infimum of the `x > 0` with `J_a(x, c) ≥ 1`, is convex on `[0, ∞)`.

Difference with the paper's node: none.

### `Incognita.Statements.P016.several_sources_alternative` (lem:alt-several)

From the Lean alone: at least two arms, `m ≥ 1` sources, bounds `L_{(k,i)} > 0`. `I` is the class of
the pairs `(ν, ν')` such that, for every source `i`, `ν` and the laws `k ↦ ν'_{(k,i)}` are on `[0, 1]`
and satisfy, for every `k`, one of: `|m(ν_k) - m(ν'_{(k,i)})| ≤ L_{(k,i)}`, the same with `<`,
`m(ν_k) - m(ν'_{(k,i)}) ≤ L_{(k,i)}`, the same with `<`. Let `(ν, ν') ∈ I`, `m(ν_a) < μ⋆ < 1` and
`η > 0`. There is a pair `(ν̃, ν̃') ∈ I`, equal to `(ν, ν')` outside the arm `a`, with `m(ν̃_a) > μ⋆`,
`KL(ν_a, ν̃_a) ≤ 𝒦_inf(ν_a, μ⋆) + η` and, for every `i`,
`KL(ν'_{(a,i)}, ν̃'_{(a,i)}) ≤ 𝒦_inf(ν'_{(a,i)}, μ⋆ - L_{(a,i)}) + η`, and `ν̃'_{(a,i)} = ν'_{(a,i)}` if
`m(ν'_{(a,i)}) > μ⋆ - L_{(a,i)}`.

Difference with the paper's node: none in content. "The setting of thm:several" is kept without its
strategy, learner and tightness hypothesis, which the lemma does not mention.

### `Incognita.Statements.P016.several_sources_lower_bound` (thm:several)

From the Lean alone: `I`, `(ν, ν') ∈ I` and `a` as in the previous statement (`μ⋆ = 1` allowed),
source stacks indexed by the pairs (arm, source), and Assumption (A/B) on `I`. Let
`κ = 𝒦_inf(ν_a, μ⋆)` and `κ'_i = 𝒦_inf(ν'_{(a,i)}, μ⋆ - L_{(a,i)})`. If the laws of
`N'_{(a,i)}(T)/log T`, `T ≥ 2`, are tight for every `i` with `m(ν'_{(a,i)}) = μ⋆ - L_{(a,i)}`, then for
every `ε > 0` the probability that `N_a(T) < κ⁻¹ (log T - ∑_i κ'_i N'_{(a,i)}(T))_+ - ε log T` tends
to `0`; and for every `ε > 0` and all large `T`,
`κ⁻¹ E[(1 - ∑_i κ'_i N'_{(a,i)}(T)/log T)_+] ≤ E[N_a(T)]/log T + ε`.

Difference with the paper's node: `U'` is a sequence of uniform variables, without loss
(decision 4); decisions 7 and 10 for the form.

### `Incognita.Statements.P016.learner_rate` (prop:scale)

From the Lean alone: `I`, `(ν, ν')` and `a` as in `sample_path_lower_bound`, and a sequence of
learners consistent on `I` for every sequence of constant sizes. There is a nondecreasing
`g : ℕ → [1, ∞)` tending to infinity such that, for all constant sizes `n(T)` with
`n_a(T) ≤ g(T) log T` for `T ≥ 2`: for every `ε > 0` and all large `T`,
`D_a(n_a(T)/log T) ≤ E[N_a(T)]/log T + ε`; and `1/𝒦^∞_a ≤ liminf_T E[N_a(T)]/log T`.

Difference with the paper's node: decisions 7 and 11 for the form.

### `Incognita.Statements.P016.ceiling_formula` (lem:ceiling)

From the Lean alone: let `β(P, l)` be the supremum of the means of the laws of `[0, 1]` within `l` of
`P`, for `P` on `[0, 1]` and `l ≥ 0`. For the mean gap and `W₁`, `β(P, l) = min(m(P) + l, 1)`. For the
total variation and the Kolmogorov distance, `β(P, l) = 1 - ∫_0^1 max(P([0, u]) - l, 0) du`. For the
four distances, `|β(P, l) - β(P', l)| ≤ W₁(P, P')`.

Difference with the paper's node: none.

### `Incognita.Statements.P016.no_best_learner` (cor:nobest)

From the Lean alone: `I`, `(ν, ν')` and `a` as in `sample_path_lower_bound`, with `a` critical, and a
sequence of learners `π` consistent on `I` for every sequence of constant sizes. There are a sequence
of learners `π'` with the same consistency and constant sizes `n(T)` such that, for these sizes,
`1/𝒦^∞_a ≤ liminf_T E_π[N_a(T)]/log T`, `1/𝒦^∞_a > 0`, and `sup_T E_{π'}[N_a(T)] < ∞`.

Difference with the paper's node: decision 11 for the form.

### `Incognita.Statements.P016.stopping_property_needed` (prop:peek)

From the Lean alone: at least two arms, one of the four distances, bounds `L_k > 0`. There are
measurable sizes `N'(T)` and a sequence of learners such that: on the stacks with values in `[0, 1]`,
it is false that `N'(T)` is a size rule for every `T ≥ 1`; the learners are consistent on the closed
class `Θ` for the sizes `N'(T)`; for every arm `k`, `N'_k(T)/log T → 0` uniformly over the stacks with
values in `[0, 1]` and over the uniform variables; and, for every `(ν, ν') ∈ Θ` and every arm `a` with
`m(ν_a) < μ⋆` and `m(ν'_a) + L_a < μ⋆`: `sup_T E[N_a(T)] < ∞`; `D_a(N'_a(T)/log T) → D_a(0)` at every
such point; and `D_a(0) = 1/𝒦_inf(ν_a, μ⋆)`.

Difference with the paper's node: decision 12 for the form.

### `Incognita.Statements.P016.capped_upper_bound` (thm:tight)

Common setting of this statement and of the next ones, from the Lean alone. A schedule consists of
`ψ : ℕ → ℝ`, nonnegative, nondecreasing, with limit `∞`; integers `M_t ≥ 1`, nondecreasing, with
`M_t → ∞` and `M_t ψ(M_t)/log t → 0`; a nondecreasing `g ≥ 1`, with `g(t) ≤ log(t ∨ 3)` and `g(t) → ∞`;
`σ_t ∈ (0, 1]`, nonincreasing, with `σ_t → 0` and `log(1/σ_t) - ψ(M_t)/8` bounded above; `τ_t > 0`, with
`τ_t → 0` and `√g(t) τ_t → ∞`; `M_t` and `σ_t` are constant on `2^j ≤ t < 2^{j+1}`. The learner draws once
uniform variables for the roundings. It first pulls each arm once. After `t ≥ K` rounds, the leader is
the first arm that maximises the mean of its rewards minus `√(2 log(t ∨ 3)/N_k(t))`. An arm other
than the leader is dropped if it has at least `g(t) log(t ∨ 3)` source values and if the ceiling
`β(·, L_k)` of their empirical law, minus `τ_t`, is at most the leader's bound. The learner pulls an
arm uniformly among the maximisers, over the arms not dropped, of P013's index on the grid of step
`1/M_t`, with the bounds `L_k + σ_t` and the rate
`log(t ∨ 3) + 2 log log(t ∨ 3) + (M_t + 1) ψ(M_t)`.

The statement: at least two arms, one of the four distances, bounds `L_k > 0`, a schedule,
`(ν, ν') ∈ Θ` (closed), an arm `a` with `m(ν_a) < μ⋆`. For every sequence of measurable sizes `N'(T)`,
every `ε > 0` and all large `T`, `E[N_a(T)]/log T ≤ E[D_a(N'_a(T)/log T)] + ε`. If the ceiling
`β(ν'_a, L_a)` is at most `μ⋆`: there is a `C` such that, for every such sequence and every `T ≥ 3`, the
expectation of `N_a(T)` on the event `g(T) log T ≤ N'_a(T)` is at most `C`; and the first inequality
holds with the expectation of `D_a` restricted to the event `N'_a(T) < g(T) log T`.

Difference with the paper's node: decisions 14, 15 and 16 for the form; the prior randomisation is a
sequence of uniform variables, without loss (decision 4). "In particular if `a` is critical" is
contained in the hypothesis, as a critical arm has `β(ν'_a, L_a) = μ⋆`.

### `Incognita.Statements.P016.exact_asymptotics` (cor:exact)

From the Lean alone: the setting of `sample_path_lower_bound`, with size rules `N'(T)` and `I` the
closed or the strict class; `a` is not critical, or the laws of `N'_a(T)/log T`, `T ≥ 2`, are tight. For
every schedule, the learner of the previous statement is consistent on `I` for these sizes, and
`E|N_a(T)/log T - D_a(N'_a(T)/log T)| → 0`. For every sequence of learners consistent on `I` for these
sizes, every `ε > 0` and all large `T`, `E[D_a(N'_a(T)/log T)] ≤ E[N_a(T)]/log T + ε`.

Difference with the paper's node: decision 7 for the form of the last claim.

### `Incognita.Statements.P016.deterministic_sizes_best` (cor:budget)

From the Lean alone: `I` and `(ν, ν') ∈ I` as before, `C > 0`, size rules `N'(T)` with
`∑_k E[N'_k(T)] ≤ C log T` for `T ≥ 2`. Let `V(c) = ∑_{k : m(ν_k) < μ⋆} (μ⋆ - m(ν_k)) D_k(c_k)` on the set
`B` of the `c ≥ 0` with `∑_k c_k ≤ C`. `V` has a minimiser on `B`. For every minimiser `c`: every sequence
of learners consistent on `I` for the sizes `N'(T)` has
`V(c) ≤ liminf_T ∑_k (μ⋆ - m(ν_k)) E[N_k(T)]/log T`; and with the constant sizes `⌊c_k log T⌋`, the
same quotient for the learner of `capped_upper_bound`, for any schedule, tends to `V(c)`.

Difference with the paper's node: decision 17 for the form.

### `Incognita.Statements.P016.price_every_learner` (prop:price(i))

From the Lean alone: at least two arms, the mean gap, bounds `L_k > 0`, `I` the closed or the strict
class, `(ν, ν') ∈ I`, a critical arm `a` with `m(ν_a) < μ⋆` and `Var(ν'_a) > 0`. A sequence of learners and
constant sizes `n(T)` satisfy `n_a(T)/log T → ∞` and `E[N_a(T)]/log T → 0`. Let `c, ε > 0`. For all
large `T` there is a pair of `I`, equal to `(ν, ν')` outside `a`, for which `a` has the largest mean,
strictly, the smallest difference with another mean is `c √(Var(ν'_a) log T/n_a(T))`, and
`E[T - N_a(T)] ≥ T^{1 - c²/2 - ε}`.

Difference with the paper's node: none in content (decision 18).

### `Incognita.Statements.P016.price_capped` (prop:price(ii))

From the Lean alone: for `K ≥ 2` and a schedule, there are `u₀` and `C` such that, for every set of `K`
arms, each of the four distances, all bounds `L_k > 0`, all `T ≥ u ≥ u₀`, all measurable sizes and every
`(ν, ν') ∈ Θ`: if `μ⋆ - m(ν_k) ≥ max(3 τ_t, 8 σ_t + 8/M_t)` for every `t ≥ u` and every arm `k` with
`m(ν_k) < μ⋆`, then each of these arms has
`E[N_k(T)] ≤ u + C + 8 log T/(μ⋆ - m(ν_k))²` for the learner of `capped_upper_bound`.

Difference with the paper's node: none in content (decision 18).

### `Incognita.Statements.P016.typical_samples` (lem:cap-event)

From the Lean alone: at least two arms, a schedule, instances `ν, ν'` on `[0, 1]`, `t ≥ 3`. With i.i.d.
target stacks of laws `ν_k`, the probability that some arm `k` and some `1 ≤ s ≤ t` have
`|X̄_{k,s} - m(ν_k)| ≥ √(2 log t/s)` is at most `2K/t³`. If `g(t) ≥ 8`, and with independent i.i.d. source
stacks of laws `ν'_k`, the probability that this happens, or that some arm `k` and some
`n ≥ g(t) log t` have `W₁(P̂'_{k,n}, ν'_k) ≥ √(8/g(t))`, is at most `3K/t³`.

Difference with the paper's node: none in content (decision 19).

### `Incognita.Statements.P016.optimal_index_block` (lem:opt)

From the Lean alone: at least two arms, one of the four distances, bounds `L_k > 0`, a schedule,
`(ν, ν') ∈ Θ` (closed). There is a `j₀ ≥ 2` such that, for all `j ≥ j₀`, all `T` and all measurable
sizes, in the game of `T` rounds of Capped-Transfer, the probability that, for some `t ≤ T` with
`2^j ≤ t < 2^{j+1}` and `t ≥ K`, an arm of mean `μ⋆` has an index `U_i(t, L_i + σ_t) < μ⋆ - σ_t`, is at
most `K/(2^j (j log 2)²)`.

Difference with the paper's node: none in content (decision 20).

### `Incognita.Statements.P016.pull_consequences` (lem:cap-opt)

From the Lean alone: the same setting, and an arm `a` with `m(ν_a) < μ⋆`. There is a `t₀ ≥ max(K, 3)`
such that, for all measurable sizes `N'`, all source stacks with values in `[0, 1]` and all rounding
variables, almost surely in the target stacks and the choices of the learner, for every `t ≥ t₀` at
which the samples are typical (`𝒢_t`): (a) some arm of mean `μ⋆` is not dropped after `t` rounds; (b) if
no arm of mean `μ⋆` has an index below `μ⋆ - σ_t`, and the arm `k` pulled next has `m(ν_k) < μ⋆`, then
`U_k(t) ≥ μ⋆ - σ_t` and `N_k(t) ≤ 8 log t/(μ⋆ - m(ν_k))²`; (c) if `a` is pulled next, `β(ν'_a, L_a) ≤ μ⋆`
and `N'_a ≥ g(t) log t`, then `N_i(t) ≤ 32 log t/τ_t²` for every arm `i` of mean `μ⋆`.

Difference with the paper's node: decision 21 for the form.

### `Incognita.Statements.P016.high_index_count` (lem:sub(a))

From the Lean alone: the same setting, a horizon `T`, measurable sizes, source stacks with values in
`[0, 1]` and rounding variables. Almost surely in the target stacks and the choices of the learner,
the number of the rounds `K ≤ t < T` after which `a` is pulled with `U_a(t) ≥ μ⋆ - σ_t` is at most the
number `Σ_T` of the `1 ≤ s ≤ T` such that, for some `M ≥ M_s`, the infimum of
`s KL(ν̂^M_{a,s}, q) + N'_a KL(ν̂'_a[M], q')`, over the `q, q'` on the grid of step `1/M` with
`m(q) ≥ μ⋆ - σ_s` and `d(q, q') ≤ L_a + σ_s`, is at most `δ⁺_T`.

Difference with the paper's node: decision 21 for the form.

### `Incognita.Statements.P016.high_index_count_mean` (lem:sub(b))

From the Lean alone: the same setting and `γ > 0`. There is a real sequence `θ_T → 0` such that, for all
`T ≥ 3`, all measurable sizes and every measurable set `𝓔` of source points,
`E[Σ_T 𝟙_𝓔] ≤ E[D_a(N'_a/log T) 𝟙_𝓔] log T + (2γ + θ_T) log T`.

Difference with the paper's node: none in content (decision 22).

## Open problems

None. Every result of the paper has its frozen statements.
