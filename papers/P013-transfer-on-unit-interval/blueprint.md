# Blueprint of P013-transfer-on-unit-interval

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:laws | definition | laws: `Incognita.TransferBandits.unitBandits` (instances, P003), `LMLExplore.Identification.unitIntervalLaws` (alternatives); `KL`: Mathlib's `InformationTheory.klDiv`; mean: `P[id]` | `𝒦_inf(P, μ)`: `LMLExplore.Identification.kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ` (decision 7) |
| def:distances | definition | `Incognita.TransferBandits.unitIpm`, `unitTvClass`, `unitKsClass`, `unitW1Class`, `unitMeanClass`, `unitDistanceClasses` | `Incognita/TransferBandits/UnitDrift.lean`; relations with `tvDist`, `wassersteinEDist` and P002's `ipm`: decision 9 |
| def:model | definition | reused from P003: `TransferAlgorithm`, `gameMeasure`, `constSize`, `onlineCount`; `bestMean` (P002) | source sizes: decision 6 (random sizes are measurable size maps, not P003's `IsSizeRule`) |
| def:class | definition | `Incognita.TransferBandits.unitDriftClass`, `IsConsistentOnSizes` | `Cons(N')` is `IsConsistentOnSizes (unitDriftClass 𝓕 L) N'` |
| def:constant | definition | `Incognita.TransferBandits.unitAltPairs`, `unitProgramme`, `unitDriftConstant`, `unitArmConstant` | |
| def:rounding | definition | `Incognita.TransferBandits.unitGrid`, `roundPoint`, `roundLaw` | `S_M`, `r_M`, `P ρ_M` (the law of `r_M(X, W)`, an image of `P ⊗ Leb|_{[0,1]}`); the kernel `ρ_M(x, ·)` is `roundLaw M (Measure.dirac x)`; `r_M(x, w) ∈ S_M`: `roundPoint_mem_unitGrid`; `𝒫_M` written inline (laws of `unitIntervalLaws` with `P (S_M)ᶜ = 0`); `Incognita/TransferBandits/UnitRounding.lean` |
| def:p002-algo | definition | reused from P002: `Incognita.TransferBandits.klucbLawTransfer` | |
| def:algo | definition | `Incognita.TransferBandits.roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate` | decision 8; `Incognita/TransferBandits/RoundedTransfer.lean`; rounded data: `roundSource`, `roundHist`; it plays P002's `klucbLawTransfer` on the rounded data (`seededTransfer_policy_const`) |
| def:schedule | definition | `Incognita.TransferBandits.IsGridSchedule`, `gridIndex`, `seededTransfer`, `roundedTransfer 𝓕 L M explorationRate` | decision 8; `ν̂^M_{k,s}` occurs only through counts (`gridStat`) and in `gridSubCount` |
| def:fast-schedule | definition | `Incognita.TransferBandits.IsBonus`, `IsFastGridSchedule`, `bonusRate`, `roundedTransfer 𝓕 L M (bonusRate ψ M)` | decision 8; `IsRoundedSchedule M δ`: one of the two learners |
| def:naive | definition | `Incognita.TransferBandits.unitLawIndex`, `empiricalIndex` (`U^emp_k(t)`), `empiricalTransfer` | `Incognita/TransferBandits/EmpiricalTransfer.lean`; decision 17 |
| def:constant-M | definition | `Incognita.TransferBandits.unitGridProgramme`, `unitGridDriftConstant`, `unitGridKs` | `J^(M)`, `D^(M)`, `𝒦^(M)`; `Incognita/TransferBandits/UnitGridConstant.lean`; decision 12 |
| prop:lower | frozen | `Incognita.Statements.P013.lower_bound` | proof: `Incognita.P013.lower_bound` |
| prop:lower | proved | `Incognita.P013.lower_bound` | in `Incognita/P013/LowerBound.lean`, as in the paper: Step 1 is `Incognita.BatchedBandits.integral_id_lt_one_of_klDiv_ne_top` (a finite divergence forces `μ⋆ < 1`), Step 2 is `exists_strict_pair`. Steps 3 to 5 are shared with [INC-P002, prop:lower]: `Incognita.P002.ofReal_le_liminf_of_exists_alternative`, for the consistency on any set of pairs of instances with laws on `[0, 1]`. Hypothesis not used: `L_k > 0` (it follows from `(ν, ν') ∈ Θ`) |
| lem:rounding | frozen | `Incognita.Statements.P013.rounding` | (a)–(d); proof: `Incognita.P013.rounding` |
| lem:rounding | proved | `Incognita.P013.rounding` | in `Incognita/P013/Rounding.lean`. (b): for `TV` and the Kolmogorov distance, `x ↦ f(r_M(x, w))` is a test function for each `w` (`abs_integral_roundLaw_sub_le`; `roundPoint_le_iff`: `r_M(x, w) ≤ s` iff `x ≤ (⌊M s⌋ + w)/M`), then an average over `w`; for `W₁`, the interpolation of a `1`-Lipschitz function is `1`-Lipschitz because `r_M(·, w)` is nondecreasing and keeps the means, without slopes. (d): the weak limit uses the `W₁` neighbourhoods of lem:lsc-unit |
| thm:refined | frozen | `Incognita.Statements.P013.refined_upper_bound` | (i) and (ii), with thm:fast (i) and (ii); decisions 6, 8, 16; proof: `Incognita.P013.refined_upper_bound` |
| thm:refined | proved | `Incognita.P013.refined_upper_bound` | (i) and (ii), with thm:fast (i) and (ii); in `Incognita/P013/RefinedUpperBound.lean`. The decomposition is `lintegral_onlineCount_roundedTransfer_le` (`Incognita/P013/RoundedDecomposition.lean`, from the run lemma `gridIndex_le_gridIndex_action` and the pathwise [INC-P002, lem:decomposition]), and `E 𝒜_T = o(log T)` for the two schedules is `tendsto_lowIndexCount_div_log`. (i) as in the paper (`limsup_pulls_div_log_le_inv`). (ii) for `μ⋆ = 1` follows from (i), as `𝒦_inf(ν_a, 1) = ∞` (`kInfUpper_one_eq_top`). The last claim is a direct bound from the continuity and the monotonicity of `D_a` (`eventually_lintegral_unitArmConstant_le`) |
| thm:fast | frozen | `Incognita.Statements.P013.refined_upper_bound` | (i) and (ii), with thm:refined; proof: `Incognita.P013.refined_upper_bound` |
| thm:fast | proved | `Incognita.P013.refined_upper_bound` | (i) and (ii), with thm:refined |
| thm:fast | frozen | `Incognita.Statements.P013.fast_optimal_arm` | the last claim, on the optimal arm; proof: `Incognita.P013.fast_optimal_arm` |
| thm:fast | proved | `Incognita.P013.fast_optimal_arm` | the last claim; in `Incognita/P013/OptimalArm.lean`: lem:opt-fast, whose constant `C⋆` at `η = min (1, g)` depends only on `ε`, `ψ` and `g` |
| cor:exact | frozen | `Incognita.Statements.P013.exact_constant` | consistency and numbers of pulls; decision 18; proof: `Incognita.P013.exact_constant` |
| cor:exact | proved | `Incognita.P013.exact_constant` | consistency and numbers of pulls; in `Incognita/P013/ExactConstant.lean`, as in the paper; the consistency is `isConsistentOnSizes_roundedTransfer` |
| cor:exact | frozen | `Incognita.Statements.P013.exact_regret` | regret, and its least value over `Cons(N')`; decision 18; proof: `Incognita.P013.exact_regret` |
| cor:exact | proved | `Incognita.P013.exact_regret` | regret, and its least value over `Cons(N')`; in `Incognita/P013/GridOptimal.lean`, as in the paper, with the sums over the arms of cor:optimal |
| prop:gain | frozen | `Incognita.Statements.P013.gain_criterion` | (a); proof: `Incognita.P013.gain_criterion` |
| prop:gain | frozen | `Incognita.Statements.P013.gain_many_samples` | (b); proof: `Incognita.P013.gain_many_samples` |
| prop:gain | frozen | `Incognita.Statements.P013.gain_mean_comparison` | (c); proof: `Incognita.P013.gain_mean_comparison` |
| prop:gain | proved | `Incognita.P013.gain_criterion` | (a); in `Incognita/P013/Gain.lean`. The strict gain and the limit of (b) come from one compactness argument, `exists_one_le_unitProgramme`: along nondecreasing weights, if every alternative pair costs more than `1` at some term, then the programme is at least `1` at one term. No minimising pair, no continuity of `J_a(·, c)` |
| prop:gain | proved | `Incognita.P013.gain_many_samples` | (b); in `Incognita/P013/Gain.lean`: `exists_one_le_unitProgramme` at the weights `(x, n)`, instead of a subsequence and Pinsker's inequality. Hypothesis not used: `l > 0` |
| prop:gain | proved | `Incognita.P013.gain_mean_comparison` | (c); in `Incognita/P013/Gain.lean`. Each distance is at least the mean gap (`abs_integral_id_sub_le_unitIpm`); for the Kolmogorov distance, by lem:rounding on the grid `{0, 1}` |
| thm:tv-dual | frozen | `Incognita.Statements.P013.tv_dual_integrand` | (a); proof: `Incognita.P013.tv_dual_integrand`; definitions `Incognita.TransferBandits.tvDualFeasible`, `tvDualIntegrand` (`Φ_{x,c}`) in `Incognita/TransferBandits/UnitTvDual.lean`; decision 13 |
| thm:tv-dual | frozen | `Incognita.Statements.P013.tv_dual` | (b); definitions `Incognita.TransferBandits.tvDualPolytope` (`𝒟_{x,c}(μ)`), `tvDualObjective` (`G`), same file; proof: `Incognita.P013.tv_dual`; decision 13 |
| prop:splitting | frozen | `Incognita.Statements.P013.splitting_source_exponent` | (a); proof: `Incognita.P013.splitting_source_exponent`; decision 14 |
| prop:splitting | frozen | `Incognita.Statements.P013.splitting_criterion` | (b); proof: `Incognita.P013.splitting_criterion`; decision 14 |
| prop:splitting | frozen | `Incognita.Statements.P013.splitting_strict_coupling` | (c); proof: `Incognita.P013.splitting_strict_coupling`; decision 14 |
| thm:tv-dual | proved | `Incognita.P013.tv_dual_integrand` | (a); in `Incognita/P013/TvDualIntegrand.lean`. One variable `r = A + η g` in `[A, A + η] ∩ [0, A + v]` (`tvDualIntegrand_eq`), and optimality in each regime by `log t ≤ t - 1` (`mul_log_add_mul_log_le`), instead of the sign of the derivative; no separate cases `η = 0` and `A + v = 0` |
| thm:tv-dual | proved | `Incognita.P013.tv_dual` | (b); in `Incognita/P013/TvDualAttained.lean`. Compactness, concavity and independence of `σ` in `TvDualObjective.lean`: one formula for the three regimes, the critical point clipped to the feasible interval (`tvDualIntegrand_eq_clip`), gives the measurability in `y`; concavity because a mixture of maximisers is feasible (`tvDualIntegrand_mix_le`). Weak duality in `TvDual.lean`, as in the paper, with a measure that dominates `Q` and `Q'` too instead of their Lebesgue decompositions (`tvDualObjective_le_unitProgramme`). Attainment: the multipliers are those of `exists_tvDual_multipliers` (LMLExplore's Lagrange duality instead of a separating hyperplane in `ℝ⁵`; the rescaling of Step 5 disappears); the perturbation by `ζ > 0` is the paper's, with the weights `x p`, `c p'` increased by `ζ` too, so that both densities are bounded below (`clip_first_order`, `le_eintegral_of_forall_le_lagrangian`), then `ζ ↓ 0` by Statlib's Fatou lemma instead of monotone convergence. Hypothesis not used: `μ ≥ 0` |
| prop:splitting | proved | `Incognita.P013.splitting_source_exponent` | (a); in `Incognita/P013/SourceExponent.lean`. Steps 1, 2 and 4 as in the paper. Step 3 without thm:tv-dual and without limit points of its maximisers: `c Λ_TV` is the programme at `x = 0`, which has Lagrange multipliers in the polytope `𝒟_{0,c}(μ)` too (`exists_tvDual_multipliers`, `Incognita/P013/TvMultipliers.lean`), and one explicit pair of densities in the Lagrangian gives `Λ_TV ≤ E log(1 - λ(T_t(X') - μ_t))` up to a vanishing error (`toReal_iInf_klDiv_le_integral_log`); the level `t` is `exists_clip_level` |
| prop:splitting | proved | `Incognita.P013.splitting_criterion` | (b); in `Incognita/P013/Splitting.lean`. The programme is attained (`exists_unitProgramme_eq`) and the projection is unique, as in the paper. Strictness: `J_a(x, c) > 1` implies `D_a(c) < x` (`unitDriftConstant_lt`), from the concavity inequality between `0` and `x` alone, without finiteness or continuity of the programme |
| prop:splitting | proved | `Incognita.P013.splitting_strict_coupling` | (c); same file. `Λ_TV = 0` by lem:tv-max-mean and `D_a(c) < 1/𝒦_inf` by prop:gain (a), as in the paper; `D_a(c) > 0` by Step 1 (`eventually_unitProgramme_lt`, `unitDriftConstant_pos`). thm:tv-dual is not used |
| prop:naive | frozen | `Incognita.Statements.P013.empirical_linear_regret` | for all random sizes; decisions 6, 17; proof: `Incognita.P013.empirical_linear_regret` |
| prop:naive | proved | `Incognita.P013.empirical_linear_regret` | in `Incognita/P013/EmpiricalLinearRegret.lean`. Step 1 is `empiricalIndex_eq_bot`; only the rewards must avoid the source values, the observations of an arm need not be distinct. Steps 2 and 3 are one induction on the horizon, on `N_a + min(N_i, m + 1)` (`natCast_sub_le_lintegral_onlineCount`, in `Incognita/P013/EmptyIndexCount.lean`), for almost every source data. Hypothesis not used: `T ≥ 3` |
| prop:grid-barrier | frozen | `Incognita.Statements.P013.grid_size_barrier` | `roundedTransfer unitTvClass (fun _ ↦ l) M δ`; decision 8; proof: `Incognita.P013.grid_size_barrier` |
| prop:grid-barrier | proved | `Incognita.P013.grid_size_barrier` | in `Incognita/P013/GridSizeBarrier.lean`; one round (Steps 1 to 3) in `Incognita/P013/GridBarrierRound.lean`. The rounding uniform of the target is fixed: the source support then has mass at most `n' B / m` under the law of the rounded reward (`roundLaw_real_image_le`), and Hoeffding's inequality applies to the stack of the arm. The count of pulls is that of prop:naive (`natCast_sub_le_lintegral_onlineCount`), with an exceptional event at each round. `m₀` and `t₀` as in the paper; each deviation term is bounded by `T⁻³`, without a geometric series. Hypothesis not used: measurability of the densities |
| thm:main | frozen | `Incognita.Statements.P013.grid_constant_limit` | (iii) only; proof: `Incognita.P013.grid_constant_limit` |
| thm:main | proved | `Incognita.P013.grid_constant_limit` | (iii) only; in `Incognita/P013/GridLimit.lean`, as in the paper |
| thm:main | frozen | `Incognita.Statements.P013.grid_upper_bound` | (i) and (ii); proof: `Incognita.P013.grid_upper_bound` |
| thm:main | proved | `Incognita.P013.grid_upper_bound` | (i) and (ii); in `Incognita/P013/GridUpperBound.lean`, as in the paper, from `Incognita.P002.upper_bound_klucb` and `upper_bound_transfer` on the rounded instance (`exists_roundedInstance`); `𝒦^(M)_a > 0` is `vecKs_lawVec_pos` |
| cor:optimal | frozen | `Incognita.Statements.P013.grid_optimal_constant` | consistency and numbers of pulls; decision 18; proof: `Incognita.P013.grid_optimal_constant` |
| cor:optimal | proved | `Incognita.P013.grid_optimal_constant` | consistency and numbers of pulls; in `Incognita/P013/GridOptimal.lean`, as in the paper; the consistency is `isConsistentOnSizes_roundedTransfer_const` |
| cor:optimal | frozen | `Incognita.Statements.P013.grid_optimal_regret` | regret; decision 18; proof: `Incognita.P013.grid_optimal_regret` |
| cor:optimal | proved | `Incognita.P013.grid_optimal_regret` | regret; in `Incognita/P013/GridOptimal.lean`, as in the paper; the sums over the arms are `sum_gap_le_liminf_regret` and `limsup_regret_le_sum_gap` |
| prop:fixed-grid | frozen | `Incognita.Statements.P013.grid_suboptimal` | `𝒦^(M)_2`: `unitGridKs`; decisions 7, 8, 12; proof: `Incognita.P013.grid_suboptimal` |
| prop:fixed-grid | proved | `Incognita.P013.grid_suboptimal` | in `Incognita/P013/GridUpperBound.lean`. Step 3 (`tendsto_grid_pulls_zero`, for every pair of `Θ` without source data) uses the lower bound of P002 on the rounded instance, at `c = 0` (`Incognita.P002.optimal_tendsto_pulls`, `inv_vecKs_le_armConstant`), instead of [GMS19, Theorem 1]. `D₂(0) = 1/𝒦_inf` is read off prop:dirac |
| prop:rate | frozen | `Incognita.Statements.P013.grid_rate` | proof: `Incognita.P013.grid_rate` |
| prop:rate | proved | `Incognita.P013.grid_rate` | in `Incognita/P013/GridRate.lean`, as in the paper; the bound on the programmes (Steps 1 and 2) is `unitProgramme_le_unitGridProgramme_add`. The case of a zero weight with an infinite divergence needs no separate treatment, since `exists_unround` does not ask for a finite divergence |
| prop:dirac | frozen | `Incognita.Statements.P013.dirac_constant` | proof: `Incognita.P013.dirac_constant` |
| prop:dirac | proved | `Incognita.P013.dirac_constant` | in `Incognita/P013/DiracConstant.lean`. The two cases of the paper are one lemma, `unitProgramme_dirac`, with the decrease of the mean allowed by the constraint as a parameter (`L_2 (1 - z)` for `TV` and the Kolmogorov distance, `L_2` for `W₁` and the mean gap); the optimal pairs are those of `exists_competitor_dirac` (lem:strict-loss). From the programme to `D_2(c)`: `unitDriftConstant_eq_max_div` |
| lem:hat | frozen | `Incognita.Statements.P013.hat_functions` | proof: `Incognita.P013.hat_functions` |
| lem:hat | proved | `Incognita.P013.hat_functions` | in `Incognita/P013/HatFunctions.lean`; the formula on a cell, its two ends included, is `integral_roundLaw_dirac_div` |
| lem:types-count | frozen | `Incognita.Statements.P013.types_count` | (a) and (b); decision 15; proof: `Incognita.P013.types_count` |
| lem:types-count | proved | `Incognita.P013.types_count` | in `Incognita/P013/TypesCount.lean`. The number of types is LMLExplore's `Finset.card_piAntidiag_nat_eq_choose` (stars and bars), through the counts (`ncard_types`); the bound on one type is `Incognita.P002.measure_empVec_eq_le_ereal_exp` ([INC-P002, lem:types]); (b) is Mathlib's `hasSum_choose_mul_geometric_of_norm_lt_one`. `lintegral_comp_empVec_le` is the sum over the types used by the next two lemmas |
| lem:types-source | frozen | `Incognita.Statements.P013.types_source` | decision 15; proof: `Incognita.P013.types_source` |
| lem:types-source | proved | `Incognita.P013.types_source` | in `Incognita/P013/TypesDeviation.lean`, as in the paper. The contribution of one type far from `p'` is `exp_mul_vecKL_mix_mul_le`; Pinsker's inequality with the constant `2 TV²` is `ofReal_two_mul_sq_le_vecKL` |
| lem:types-dev | frozen | `Incognita.Statements.P013.types_dev` | decision 15; proof: `Incognita.P013.types_dev` |
| lem:types-dev | proved | `Incognita.P013.types_dev` | in `Incognita/P013/TypesDeviation.lean`, as in the paper; the bound for one type is `add_le_mul_vecKL_of_lt_mul_iInf`. Hypotheses not used: `ϱ ≤ 1`, `u ≥ 0` |
| lem:opt-sched | frozen | `Incognita.Statements.P013.optimal_arm_schedule` | `𝒜_T`: `lowIndexCount`; decision 16; proof: `Incognita.P013.optimal_arm_schedule` |
| lem:opt-sched | proved | `Incognita.P013.optimal_arm_schedule` | in `Incognita/P013/OptimalArmSchedule.lean`, as in the paper. Steps 1, 2 and 4 are `exists_sourceCost`; Step 3 is `sum_ite_explorationRate_le`; Step 5 is `tendsto_scheduleBound_div_log`, with `m ≤ e^{m+1}` for the factor `M_T`. Hypotheses not used: `K ≥ 2`, `L_k > 0`, the arm `a` and `ε < μ⋆ - μ_a` |
| lem:opt-fast | frozen | `Incognita.Statements.P013.optimal_arm_bonus` | `𝒜_T`: `lowIndexCount`; decision 16; proof: `Incognita.P013.optimal_arm_bonus` |
| lem:opt-fast | proved | `Incognita.P013.optimal_arm_bonus` | in `Incognita/P013/OptimalArm.lean`, as in the paper. One round, for any grids and any rate (Steps 1, 2 and 4 of the proof of lem:opt-sched), is `exists_sourceCost` in `Incognita/P013/OptimalArmRound.lean`: the seed of the target is integrated first, for fixed source data and a fixed seed of the source, which is the paper's conditioning on `𝒮`. The rounded data along a run are in `Incognita/P013/RoundedRun.lean` (`gridIndex_history`, `iIndepFun_roundPoint_stack`). Hypotheses not used: `K ≥ 2`, `L_k > 0`, `(M_t)` nondecreasing |
| lem:w1-emp | frozen | `Incognita.Statements.P013.w1_empirical` | (a) and (b); decision 15; proof: `Incognita.P013.w1_empirical` |
| lem:w1-emp | proved | `Incognita.P013.w1_empirical` | in `Incognita/P013/WassersteinEmpirical.lean`. Steps 1 and 2 of (b) are one finite computation, `unitIpm_unitW1Class_le_of_forall_Iic`, without the integral of the distribution functions: a `1`-Lipschitz function is within `1/(2k)` of a step function with jumps of at most `1/k` at the interior points of the grid, so `W₁ ≤ Δ + 1/k` with `k - 1` levels instead of `k + 1`. Step 3 as in the paper. Hypothesis not used: `ϱ ≤ 1` |
| lem:lsc-unit | frozen | `Incognita.Statements.P013.programme_lsc` | `Ψ_x` is `unitProgramme` (decision 5); proof: `Incognita.P013.programme_lsc` |
| lem:lsc-unit | proved | `Incognita.P013.programme_lsc` | in `Incognita/P013/ProgrammeLSC.lean`. The objective with the value `∞` off the constraint set is lower semicontinuous and the infimum is over a compact set; LMLExplore's Berge theorem replaces the extraction of a subsequence. `lowerSemicontinuousOn_unitProgramme` is the first claim, a case of `lowerSemicontinuous_unitProgramme` (at every point, for all probability measures `P`, `P'` on `ℝ`), which def:naive uses; `exists_forall_unitIpm_unitW1Class_le_mem`: small `W₁` balls are inside weak neighbourhoods (Tau Ceti's comparison of `W₁` with the Lévy–Prokhorov distance) |
| lem:D-cont | frozen | `Incognita.Statements.P013.constant_continuous` | proof: `Incognita.P013.constant_continuous` |
| lem:D-cont | proved | `Incognita.P013.constant_continuous` | in `Incognita/P013/ConstantContinuity.lean`. Step 1 (`continuousOn_unitProgramme`): lower semicontinuity from lem:lsc-unit, upper semicontinuity pair by pair, instead of concavity; at `c = 0`, a pair with an infinite source divergence is replaced by a mixture (`exists_mix_klDiv_lt`). Step 2 as in the paper |
| lem:sub-sched | frozen | `Incognita.Statements.P013.suboptimal_arm_count` | (a); `𝓑_T`: `highPullCount`, `𝓑⁰_T`: `gridSubCount`; decision 16; proof: `Incognita.P013.suboptimal_arm_count` |
| lem:sub-sched | proved | `Incognita.P013.suboptimal_arm_count` | (a); in `Incognita/P013/SuboptimalArm.lean`. Step 1 is `unitProgramme_le_of_le_gridIndex` (one round) and `highPullCount_le_card` (eq:ss-reduction, also the start of (b)): the programme over the laws on `[0, 1]` replaces `Φ^m_s`, and its lower semicontinuity in the level replaces the attainment of the grid index. Steps 2 to 4 as in the paper; the pathwise bound is `gridSubCount_le`. Hypotheses not used: `K ≥ 2`, `L_k > 0`, `ν'`, the margin of the optimal arm, `ε ≤ 1` |
| lem:sub-sched | frozen | `Incognita.Statements.P013.suboptimal_arm_constant` | (b); proof: `Incognita.P013.suboptimal_arm_constant` |
| lem:sub-sched | proved | `Incognita.P013.suboptimal_arm_constant` | (b); in `Incognita/P013/SuboptimalArmConstant.lean`, from (eq:ss-reduction) (`highPullCount_le_card`). Shorter than the paper: finitely many nodes `s ≤ c` with `D_a(s) ≤ D_a(c) + γ` for every `c ≥ 0` (`exists_finset_nodes`) give a margin of the programme at `(D_a(c) + 2γ, c)` that is uniform in `c` and near `(ν_a, ν'_a)` (`exists_uniform_margin`, in `Incognita/P013/ConstantMargin.lean`). When the source empirical laws of more than `c₁ log T / 2` values are not all near `ν'_a`, the bound is used at `c = 0`; this event has a probability that tends to `0` (`exists_source_deviation_sets`). Part (a) and the independence of the source and of the game are not used. Hypotheses not used: `K ≥ 2`, the margin of the optimal arm |
| lem:reduction | frozen | `Incognita.Statements.P013.reduction` | (a), (b), (c); decision 8; proof: `Incognita.P013.reduction` |
| lem:reduction | proved | `Incognita.P013.reduction` | (a), (b), (c); in `Incognita/P013/Reduction.lean`. (a) as in the paper; the independence of the `V_t` is part of the game. (b) is `unitIpm_eq_ipm_lawVec`. (c) is an induction on the horizon (`lintegral_onlineKernel_roundHist`, in `Incognita/P013/RoundedHistory.lean`) instead of the comparison of the target stacks: given the rounded history, the variables `W_{k,s}` not read yet are still independent and uniform. It holds for the expectation of every function of the history that the rounding of the rewards does not change (`lintegral_gameMeasure_roundedTransfer_const`). Hypotheses not used: `𝓕 ∈ unitDistanceClasses`, `M ≥ 1` |
| lem:J-order | frozen | `Incognita.Statements.P013.programme_order` | proof: `Incognita.P013.programme_order` |
| lem:J-order | proved | `Incognita.P013.programme_order` | in `Incognita/P013/GridLimit.lean`. Hypotheses not used: `l > 0`, `m(P) < μ ≤ 1`, `x, c ≥ 0` |
| lem:lsc-d | frozen | `Incognita.Statements.P013.distance_lsc` | proof: `Incognita.P013.distance_lsc` |
| lem:lsc-d | proved | `Incognita.P013.distance_lsc` | in `Incognita/P013/DistanceLSC.lean`, from `eventually_lt_unitIpm`, the same claim along any filter. Total variation: density of the bounded continuous functions in `L¹(P + Q)` instead of a Hahn set and Urysohn's lemma. Kolmogorov: for `s < u`, `P(Iio u) ≤ liminf P_n(Iio u)` and `limsup Q_n(Iic u) ≤ Q(Iic u)`, then `u ↓ s`; atoms need no separate treatment |
| lem:J-limit | frozen | `Incognita.Statements.P013.programme_limit` | proof: `Incognita.P013.programme_limit` |
| lem:J-limit | proved | `Incognita.P013.programme_limit` | in `Incognita/P013/GridLimit.lean`. `J^(M)` is at least the programme on `[0, 1]` of the rounded laws (`unitProgramme_roundLaw_le`), which is lower semicontinuous (lem:lsc-unit): no extraction of a subsequence of near-optimal pairs. Hypotheses not used: `l > 0`, `m(P) < μ ≤ 1`, `x ≥ 0` |
| lem:D-limit | frozen | `Incognita.Statements.P013.programme_shape` | proof: `Incognita.P013.programme_shape` |
| lem:D-limit | proved | `Incognita.P013.programme_shape` | in `Incognita/P013/ProgrammeShape.lean`. The strict increase and the crossing come from `unitProgramme_add_le`, `J_a(x₀, c) + (x - x₀) 𝒦_inf(ν_a, μ⋆) ≤ J_a(x, c)` for `0 ≤ x₀ ≤ x`, which holds pair by pair, instead of the chord bound; `𝒦_inf(ν_a, μ⋆) > 0` (`kInfUpper_unitIntervalLaws_pos`) by LMLExplore's `klBer` bound instead of Pinsker's inequality. Hypotheses not used: `𝓕 ∈ unitDistanceClasses`, `l > 0`, `P' ∈ unitIntervalLaws`, `c ≥ 0` |
| lem:strict-loss | frozen | `Incognita.Statements.P013.grid_strict_loss` | proof: `Incognita.P013.grid_strict_loss` |
| lem:strict-loss | proved | `Incognita.P013.grid_strict_loss` | in `Incognita/P013/StrictLoss.lean`. The paper's competitor `q` is the mixture, with weights `1 - θ` and `θ`, of the competitors `p δ_y + (1 - p) δ_1` of mean `μ₁` at `y = u` and `y = v` (`exists_competitor_dirac`); its cost is bounded by the joint convexity of `KL`. The lower bound on `𝒦_inf(δ_x, μ₁)` is data processing on `{x}` |
| lem:unround | frozen | `Incognita.Statements.P013.unrounding` | proof: `Incognita.P013.unrounding` |
| lem:unround | proved | `Incognita.P013.unrounding` | in `Incognita/P013/Unrounding.lean`. The conditional laws `P^(i)` are Mathlib's `condKernel` of the law of `(r_M(X, W), X)`, replaced by a Dirac mass where they are not carried by the points within `1/M` (`exists_unrounding_kernel`); the divergence is bounded by data processing for this kernel. Hypothesis not used: `KL(P ρ_M, q) < ∞` (`exists_unround`) |
| lem:growth | frozen | `Incognita.Statements.P013.programme_growth` | proof: `Incognita.P013.programme_growth` |
| lem:growth | proved | `Incognita.P013.programme_growth` | in `Incognita/P013/ProgrammeShape.lean`: `unitProgramme_add_le` at points `x₀ ↓ D_a(c)` with `J_a(x₀, c) ≥ 1`, without the limit `y → ∞` of the paper. Hypotheses not used: `𝓕 ∈ unitDistanceClasses`, `l > 0`, `P' ∈ unitIntervalLaws`, `c ≥ 0` |
| lem:perturb | frozen | `Incognita.Statements.P013.strict_alternatives` | proof: `Incognita.P013.strict_alternatives` |
| lem:perturb | proved | `Incognita.P013.strict_alternatives` | in `Incognita/P013/StrictAlternatives.lean`, as in the paper; the mixtures are described by `mix_dirac_one`, also used by `exists_repair` (prop:rate). Hypothesis not used: `KL(ν_a, Q) < ∞` |
| lem:projection | frozen | `Incognita.Statements.P013.projection` | proof: `Incognita.P013.projection` |
| lem:projection | proved | `Incognita.P013.projection` | in `Incognita/P013/Projection.lean`. Existence and mean as in the paper. Uniqueness: two minimisers coincide on a set `A` with `P(A) = 1` (`Incognita.exists_restrict_eq_of_klDiv_add_klDiv_le`, the equality case of the convexity of `KL(P, ·)`); the map equal to the identity on `A` and to `1` off `A` fixes `P`, so by data processing it maps a minimiser to a minimiser, and as all minimisers have mean `μ`, both are carried by `{1}` off `A`. No Lebesgue decomposition, and no case on `P({1})` |
| lem:tv-max-mean | frozen | `Incognita.Statements.P013.tv_max_mean` | proof: `Incognita.P013.tv_max_mean` |
| lem:tv-max-mean | proved | `Incognita.P013.tv_max_mean` | in `Incognita/P013/TvMaxMean.lean`, as in the paper; the moved mass is given by its density `h : ℝ → [0, 1]` with respect to `Q'` (`exists_lowest_fraction`), and the level by Tau Ceti's `Measure.quantile` for `0 < L < 1` |
| lem:empty | frozen | `Incognita.Statements.P013.empty_index` | proof: `Incognita.P013.empty_index` |
| lem:empty | proved | `Incognita.P013.empty_index` | in `Incognita/P013/EmptyIndex.lean`, as in the paper (`exp_neg_le_measureReal`: an event of probability `1` for `P` has mass at least `e^{-d}` for the laws at divergence at most `d`). Hypotheses not used: the laws are on `[0, 1]`, `L ∈ (0, 1)` |
| lem:almost-empty | frozen | `Incognita.Statements.P013.almost_empty_index` | proof: `Incognita.P013.almost_empty_index` |
| lem:almost-empty | proved | `Incognita.P013.almost_empty_index` | in `Incognita/P013/EmptyIndex.lean`; the test function is the indicator of `A'` instead of that of its complement, and Pinsker's inequality is used for this event only. Hypotheses not used: the laws `P̂`, `P̂'` and the set `A'` are on `[0, 1]`, `ϑ ∈ [0, 1)`, `L ∈ (0, 1)` |

## Modelling decisions

1. **Laws on `[0, 1]`.** A law of the game is a measure on `ℝ`; an instance is a kernel of
   `unitBandits α` of [INC-P003] (Markov, each law carried by `[0, 1]`), so the game, the learners
   and the consistency classes of [INC-P003] and [INC-P002] apply unchanged. The alternative laws
   `Q, Q'` of the programme range over LMLExplore's `unitIntervalLaws` (a set of
   `ProbabilityMeasure ℝ`), reused rather than redefined, and whose weak topology is the paper's
   (needed by lem:lsc-unit, lem:lsc-d, lem:J-limit). The mean `m(P)` is `P[id]`.
2. **KL.** Mathlib's `klDiv` (`ℝ≥0∞`). For probability measures it is the paper's `KL`: `∞` unless
   `P ≪ Q`; when `P ≪ Q` and `log dP/dQ` is not `P`-integrable, its negative part is integrable, so
   the paper's integral is `+∞`, which is `klDiv`'s value.
3. **Test functions.** Functions `ℝ → ℝ`; the paper's conditions on `f : [0,1] → [0,1]` (values,
   Lipschitz) are asked on `[0, 1]` only, measurability on `ℝ`. Every such function of the paper
   has an extension in the class, and two extensions have the same integrals against laws carried
   by `[0, 1]`, so `unitIpm` is the paper's `d_𝓕`. The Kolmogorov class uses `𝟙_{(-∞, s]}`,
   `s ∈ [0, 1]`, equal to the paper's `𝟙_{[0, s]}` on `[0, 1]`.
4. **"`d` is one of the four".** The statements will take `𝓕 ∈ unitDistanceClasses` (or a specific
   class for the results on total variation, `W₁` or the mean gap only), never a general class of
   test functions: a general class would strengthen the paper's results.
5. **Programme and constant.** As in [INC-P002] (`programme`, `driftConstant`): `J_a(x, c)` in
   `ℝ≥0∞` with `ENNReal.ofReal x * KL`, so `0 · ∞ = 0`, and `inf ∅ = ∞`; `D_a(c)` a real `sInf`
   (nonempty for a suboptimal arm). `unitArmConstant 𝓕 L ν ν' a c` evaluates them at `ν_a`, `ν'_a`,
   `L_a` and `μ⋆ = bestMean ν`.
6. **Source sizes.** Deterministic sizes (prop:lower, thm:main): `N' : ℕ → α → ℕ` with the constant
   size rule `constSize (N' T)` of [INC-P003]; consistency for one sequence of sizes is
   `IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π`, a generalisation to any set of pairs of
   P002's `IsLawConsistent` (`isLawConsistent_iff_isConsistentOnSizes`). Random sizes (thm:refined,
   thm:fast, and the lemmas that hold for every sequence of random sizes): any
   `N' : ℕ → SourceSpace α → α → ℕ` with `∀ T, Measurable (N' T)`, since def:model asks only that the
   sizes be measurable functions of the source stacks and `U'`; `gameMeasure` takes any size map.
   The hypothesis is **not** `IsSizeRule` (nor `IsSourceStrategy`) of [INC-P003], which also asks
   that `{N' = n}` depend only on `U'` and on the values in the box of `n`: that class is strictly
   narrower (the look-ahead map is measurable and is not a size rule, `lookahead_not_isSizeRule` in
   `Incognita/P003/Exclusions.lean`), so the statements would be weaker than the paper's. The `U'` of
   [INC-P003] is a sequence of independent uniform variables, where the paper has a variable with
   values in any measurable space. This loses nothing: the statements bear on the game at each
   horizon `T` separately, the sizes `N'(T)` take countably many values, and so their conditional law
   given the source stacks is realised by a measurable function of the stacks and of one uniform
   variable, with the same law of the game (a modelling remark, not formalised). The
   uniforms `W'_{k,i}` are not in the source space (decision 8), so the sizes do not depend on them.
7. **`𝒦_inf`.** The paper's `𝒦_inf(P, μ)` (constraint `m(Q) ≥ μ`) is LMLExplore's
   `Identification.kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
   (fun Q ↦ (Q : Measure ℝ)[id]) P μ`, with `P : ProbabilityMeasure ℝ`, already used in
   `Incognita/BatchedBandits/KInf.lean` (`Relations.kInfUpper_unitIntervalLaws_le_dInf_unitLaws`):
   no new definition of `𝒦_inf`. LMLExplore's `dInf` over the laws on `[0, 1]` has the strict
   constraint `m(Q) > μ`. For `P` on `[0, 1]`, the two are equal when `μ < 1` (replace `Q` by
   `(1 - ε) Q + ε δ_1`, at a cost of at most `-log(1 - ε)`) and both are `∞` when `μ > 1`; at
   `μ = 1` they differ only for `P = δ_1` (`0` for `𝒦_inf`, `∞` for `dInf`). `𝒦_inf` occurs in the
   statements of thm:refined, prop:gain, prop:splitting, thm:main, prop:fixed-grid, prop:rate,
   prop:dirac, lem:lsc-unit, lem:sub-sched, lem:strict-loss, lem:growth and lem:projection, and in
   the remark after def:constant (`J_a(x, 0) = x 𝒦_inf(ν_a, μ⋆)`, proved for `x > 0`:
   `unitProgramme_zero_right`). In lem:lsc-unit the constraint
   `≥` matters: `dInf` is not lower semicontinuous at `(δ_1, 1)`.
8. **Online randomisation.** The rounding variables `(W', W)` are a *seed* `w : RoundingSeed α` of
   law `seedMeasure α`, drawn once, independently of the source phase, the rewards and the ties, and
   read again at every round: `w.1 k i` rounds the `i`-th source value of the arm `k`, `w.2 k s` the
   reward of the pull of `k` that follows `s` earlier pulls of `k`. For a fixed seed the learner is a
   transfer learner of [INC-P003], `seededTransfer 𝓕 L M δ w`, for any sequence of grids `M` and rate
   `δ` (one definition for def:algo, def:schedule, def:fast-schedule and prop:grid-barrier). The
   learner of the paper is the mixture over the seed. A transfer learner of [INC-P003] has no hidden
   variable, and `Cons(N')` and prop:lower are about these learners. By Kuhn's theorem
   (`exists_transferAlgorithm_mixture`, from `Learning.exists_algorithm_lintegral_hist_eq`), one of
   them has, given the source data, the law of the online history of the mixture, for every bandit
   and horizon: this is `roundedTransfer 𝓕 L M δ`, with `lintegral_gameMeasure_roundedTransfer`. It
   is given by a choice, which is immaterial: every statement about it depends only on its law of the
   game. The statements on numbers of pulls are about `roundedTransfer`; an event on the indices also
   reads the seed, and its probability is the integral over `w` of its probability in the game of
   `seededTransfer 𝓕 L M δ w`. The variables `V_t` of the ties are in the kernels, as in [INC-P002].
   Rejected: rewards in `ℝ × [0, 1]`, which would change the class of learners and the lower bound.
9. **Relations with existing notions** (`Incognita/TransferBandits/UnitRelations.lean`). On laws of
   `[0, 1]`: `TV` is half of Mathlib's `tvDist` (`unitIpm_unitTvClass_eq_tvDist_div_two`) and `W₁` is
   Tau Ceti's `wassersteinEDist 1` (`unitIpm_unitW1Class_eq_toReal_wassersteinEDist`). On laws
   carried by a finite `S`, `d_𝓕` is P002's `ipm` between vectors (`unitIpm_eq_ipm_lawVec`), for
   def:algo and lem:reduction on `S_M`. For laws carried by a finite `S ⊆ [0, 1]`, `J_a(x, c)` is at
   most P002's `programme` on `S` (`unitProgramme_le_programme`), and `D_a(c)` is at least P002's
   `driftConstant` (`driftConstant_le_unitDriftConstant`, when the set of the infimum is nonempty):
   inequalities, because the alternatives on `[0, 1]` include those on `S`; for def:constant-M. For
   the mean gap, `Θ` is P008's `strictMeanBand L`
   (`unitDriftClass_unitMeanClass`). `IsConsistentOnSizes` is P010's `IsConsistentAgainst` for one
   deterministic strategy on `meanBand L` (`isConsistentAgainst_iff_isConsistentOnSizes`) and follows
   from P008's `IsConsistentOn` (`IsConsistentOn.isConsistentOnSizes`). `r_M` is LMLExplore's
   `ProbabilityTheory.stochasticRound` between the two neighbours of `x`, except at `w = M x - j`
   (`ofReal_roundPoint_eq_stochasticRound`).
10. **Statements on one arm.** The results on the programme and the constant depend on the instance
    only through `P = ν_a`, `P' = ν'_a`, `l = L_a` and `μ = μ⋆`. They are stated for all laws `P, P'`
    of `unitIntervalLaws`, all `l > 0` and all `μ` with `m(P) < μ ≤ 1` (`μ < 1` when the paper
    assumes `μ⋆ < 1`), without the other arms. This is the paper's generality: in an instance,
    `μ⋆ ≤ 1` and `μ_a < μ⋆`; conversely, `P, P', l, μ` are the data of an arm of the two-armed
    instance whose other arm has the law `δ_μ` in both games. `unitArmConstant 𝓕 L ν ν' a c` is
    `unitDriftConstant` at these data, by definition.
11. **Names for `𝒦_inf` and `Q⋆`.** A statement that uses `𝒦_inf` either writes `kInfUpper …`
    (decision 7) or has a variable (`K`, `Kinf`) with a hypothesis that it equals `kInfUpper …`.
    `K.toReal` occurs only when `m(P) < μ < 1`, where `𝒦_inf(P, μ) ∈ (0, ∞)` (lem:projection,
    `projection`), so it is its value. `Q⋆_a` is a variable `Q` of `unitIntervalLaws` with
    `m(Q) ≥ μ` and `KL(P, Q) = K`: by the same lemma there is exactly one. `𝒦^∞_a` is `kInfUpper`
    over the laws within `L_a` of `ν'_a`.
12. **Constants on the grid.** `J^(M)`, `D^(M)` and `𝒦^(M)` are P002's `programme`, `driftConstant`
    and `vecKs` on the finite set `S_M`, at the vectors of the rounded laws and for the restrictions
    to `S_M` of the test functions, so that the results of [INC-P002] apply to them. The formulas of
    the paper (infima over laws of `[0, 1]` carried by `S_M`, with `d_𝓕` and `klDiv`) are
    `unitGridProgramme_eq_iInf` and `unitGridKs_eq_iInf`
    (`Incognita/TransferBandits/UnitRelations.lean`). `D^(M)_a(c)` is a real `sInf`, as `D_a(c)`
    (decision 5). `M = 0` is not a grid of the paper: each statement has `1 ≤ M` (or `j + 2 ≤ M`),
    or is a limit `M → ∞`.
13. **The dual for total variation.** `Φ_{x,c}` and `G` take values in `EReal`, with `ENNReal.log`:
    `log 0 = -∞` and `0 · (-∞) = 0` are the paper's conventions `0 log(·) = 0` and `a log 0 = -∞`.
    The integral of `G` is Statlib's `∫ᵉ` (positive part minus negative part), so `G = -∞` is a
    value and not a junk `0`. The densities are Mathlib's `rnDeriv`. The dominating measure is an
    argument `σ` of `tvDualObjective`; `G` is its value at `ν_a + ν'_a`, and "does not depend on the
    dominating measure" is a claim over all `σ`-finite `σ` that dominate both laws. Concavity is
    written as an inequality in `EReal`, because Mathlib's `ConcaveOn` asks for a module structure
    that `EReal` does not have. **Relation with the one-dimensional dual**: at `η = 0`, `v = c`,
    `G(λ, 0, c) = x L(λ/x)` when `(λ, 0, c) ∈ 𝒟_{x,c}(μ)`, where `L` is [INC-P004]'s dual function of
    `𝒦_inf` (`Incognita.StochasticBandits.dualObjective`):
    `Incognita.TransferBandits.tvDualObjective_eq_mul_dualObjective`, for every law `P` on `[0, 1]`
    and every `σ`-finite `σ` that dominates it. It comes from the value of `Φ_{x,c}` at `η = 0`,
    `v = c` (`tvDualIntegrand_zero_right`).
14. **Names for `Λ_TV` and `m^TV`.** They occur only in prop:splitting, so they are variables with a
    hypothesis giving their formula, not definitions: `Lam`, the infimum in `[0, ∞]` of `KL(ν'_a, Q')`
    over `unitAltPairs unitTvClass l μ`; `mTV`, a real infimum over `t ∈ [0, 1]`.
15. **Empirical laws.** On the grid `S_m`, laws are the vectors of [INC-P002] (`probVecs`, `lawVec`,
    `vecKL`, `ipm` for the restrictions of the test functions), and the empirical law is `empVec` of
    the counts, as in `Incognita.Statements.P002.types` and `source_moment`: the results of
    [INC-P002] apply, and `unitIpm_eq_ipm_lawVec` links the distances to `unitIpm`. On `[0, 1]`
    (lem:w1-emp) it is the measure `n⁻¹ ∑ δ_{x_i}`, as in
    `Incognita.Statements.P004.kinf_empirical_dual`. The draws are random variables on an arbitrary
    probability space, not the stacks of the game, so the lemmas apply to any arm, target or source.
16. **Counts and `o(log T)`.** `𝒜_T`, `𝓑_T` and `𝓑⁰_T` are the definitions `lowIndexCount`,
    `highPullCount` and `gridSubCount`: the first two occur in several statements. A sum of
    probabilities over the rounds is the expectation of the count. An `o(log T)`, or a `limsup` of a
    difference, is written "for every `κ > 0`, eventually, up to `κ log T`", with all terms in
    `[0, ∞]`.
17. **The empirical index.** `empiricalTransfer h𝓕 L` is a transfer learner of [INC-P003] with the
    rule of def:p002-algo (`indexPolicyMeasure`, as for the rounded learners) and the index
    `empiricalIndex 𝓕 L`, a supremum in `EReal` over pairs of laws of `unitIntervalLaws`, with
    `sup ∅ = -∞`. The empirical laws are LMLExplore's `empiricalLaw`; that of an empty sample is
    multiplied by `0`. **Relation with P002's index**: for laws carried by a finite `S ⊆ [0, 1]`,
    P002's `lawIndex` on `S` is at most `unitLawIndex` (`lawIndex_le_unitLawIndex`), an inequality
    because the alternatives on `[0, 1]` include those on `S`, as for the programme (decision 9). A
    kernel must be measurable in the data, and this is a claim, since the index is
    a supremum over an uncountable set: the index is above `b` if and only if some rational `q > b` has
    `J(N_k(t), N'_k) ≤ δ_t` at the level `q` (`lt_unitLawIndex_iff`; the programme is attained), the
    programme is lower semicontinuous in the two laws (`lowerSemicontinuous_unitProgramme`), and the
    empirical laws are measurable in the data. The proof uses that `𝓕` is one of the four classes, so
    `empiricalTransfer` takes this fact as an argument; no value depends on it. Rejected: a definition
    for every `𝓕`, with a default learner when the index is not measurable, which would hide the
    question. In prop:naive the sizes may be random, as in def:model: the bound at the horizon `T` is
    stated for every measurable size map that satisfies the condition almost surely.
18. **Regret in the corollaries.** As in [INC-P002] (`optimal_tendsto_regret`), `R_T` is
    `∑_k (μ⋆ - μ_k) E N_k(T)` in `[0, ∞]`, with LML's `Bandits.gap`. cor:exact and cor:optimal are two
    statements each, because their claims on one arm need the limit of `N'_a(T) / log T` for this arm
    (cor:exact) and those on the regret need it for every suboptimal arm. In cor:optimal the paper
    uses the letter `N'` for the sizes of the instance and for "every sequence of sizes" of the
    consistency: the second one is a separate variable `N''`.

## Back-translations

Conventions of this section. "A law" is a probability measure on `ℝ` carried by `[0, 1]` (an element
of `unitIntervalLaws`), `m` its mean, `KL` Mathlib's `klDiv`. "One of the four distances" is `d_𝓕`
for some `𝓕 ∈ unitDistanceClasses` (total variation, Kolmogorov, `W₁`, mean gap). "Arm data" are laws
`P, P'`, a real `l > 0` and a real `μ` with `m(P) < μ`. `J(x, c)` is `unitProgramme 𝓕 l P P' μ x c`:
the infimum over pairs of laws `(Q, Q')` with `m(Q) ≥ μ` and `d(Q, Q') ≤ l` of
`x KL(P, Q) + c KL(P', Q')`, in `[0, ∞]`; `D(c)` is the infimum of the `x > 0` with `J(x, c) ≥ 1`;
`𝒦_inf(P, μ)` is the infimum of `KL(P, Q)` over the laws `Q` with `m(Q) ≥ μ`; `J_M`, `D_M`, `𝒦_M` are
the same for the rounded laws `P ρ_M`, `P' ρ_M` and alternatives carried by `S_M = {i/M}`. The form
with arm data instead of an instance and an arm is decision 10; it is not repeated below.

### `Incognita.Statements.P013.hat_functions` (lem:hat)

From the Lean alone: let `M ≥ 1`. For `x ∈ [0, 1]` and `i ≤ M`, the rounding of the Dirac mass at `x`
gives the point `i/M` the mass `max(1 - |M x - i|, 0)`. Let `f : ℝ → ℝ` be measurable and bounded on
`[0, 1]`. The integral of `f` against the rounding of `δ_x` is
`∑_{i ≤ M} max(1 - |M x - i|, 0) f(i/M)`; at `x = (i + θ)/M` with `i < M` and `θ ∈ [0, 1]` it is
`(1 - θ) f(i/M) + θ f((i+1)/M)`; and for every law `P`, the integral of `f` against the rounding of
`P` is the `P`-integral of `x ↦ ∫ f d(rounding of δ_x)`.

Difference with the paper's node: none in content. The kernel `ρ_M(x, ·)` is the rounding of `δ_x`;
"piecewise linear interpolation" is the formula on each `[i/M, (i+1)/M]`.

### `Incognita.Statements.P013.rounding` (lem:rounding)

From the Lean alone: let `P, Q` be laws. For every `M ≥ 1`: the rounding of `δ_x` has mean `x` for
`x ∈ [0, 1]`; the rounding of `P` has the mean of `P`; rounding both laws does not increase any of
the four distances, nor `KL`; if `M` divides `M' ≥ 1`, rounding `P` on `S_{M'}` and then on `S_M` is
rounding it on `S_M`; the `W₁` distance between `P` and its rounding is at most `1/M`. As `M → ∞`,
the rounding of `P` tends weakly to `P`.

Difference with the paper's node: none. All of (a)–(d) are in one conjunction.

### `Incognita.Statements.P013.distance_lsc` (lem:lsc-d)

From the Lean alone: for each of the four distances `d` and all sequences of laws `P_n → P`,
`Q_n → Q` (weakly, the limits being laws of `[0, 1]`), `d(P, Q) ≤ liminf_n d(P_n, Q_n)`.

Difference with the paper's node: none. The `liminf` is that of a real sequence in `[0, 1]`.

### `Incognita.Statements.P013.projection` (lem:projection)

From the Lean alone: let `P` be a law and `m(P) < μ < 1`. Then `0 < 𝒦_inf(P, μ) < ∞`, and there is a
law `Q` with `m(Q) = μ` and `KL(P, Q) = 𝒦_inf(P, μ)` such that every law `Q'` with `m(Q') ≥ μ` and
`KL(P, Q') = 𝒦_inf(P, μ)` is `Q`.

Difference with the paper's node: none in content. The paper says "exactly one law with `m ≥ μ`, and
it has `m = μ`": this is existence with `m = μ` and uniqueness among `m ≥ μ`.

### `Incognita.Statements.P013.programme_lsc` (lem:lsc-unit)

From the Lean alone: fix one of the four distances, `l > 0` and `x ≥ 0`. (1) As a function of
`(P, P', c, μ)`, with `P, P'` laws (weak topology), `c ≥ 0` and `μ` real, `J(x, c)` is lower
semicontinuous. (2) So is `(P, μ) ↦ 𝒦_inf(P, μ)`, on laws and reals. (3) `𝒦_inf(r, μ)` is `J(1, 0)`
for `P = P' = r`. (4) If `ℓ ∈ [0, ∞]` is less than the value of the function of (1) at a point,
there is `ϱ > 0` such that its value is more than `ℓ` at every point of the domain whose laws are
within `ϱ` in `W₁` and whose reals are within `ϱ`. (5) The same for `𝒦_inf`.

Difference with the paper's node: the identity `Ψ_x(ν_a, ν'_a, c, μ⋆) = J_a(x, c)` is not stated,
because `Ψ_x` and `J_a` are the same Lean function, `unitProgramme`. The level `ℓ` is in `[0, ∞]`;
for a real `ℓ < 0` the claim is trivial.

### `Incognita.Statements.P013.programme_order` (lem:J-order)

From the Lean alone: for one of the four distances, arm data with `μ ≤ 1`, `x, c ≥ 0`, `M, M' ≥ 1`
and `M` dividing `M'`: `J_M(x, c) ≤ J_{M'}(x, c) ≤ J(x, c)`.

Difference with the paper's node: none in content. `m(P) < μ` is the standing hypothesis of the
section of the paper ("we fix the instance and the arm `a` with `μ_a < μ⋆`").

### `Incognita.Statements.P013.programme_limit` (lem:J-limit)

From the Lean alone: for one of the four distances, arm data with `μ ≤ 1` and `x, c ≥ 0`:
`J_M(x, c) → J(x, c)` in `[0, ∞]` as `M → ∞`.

Difference with the paper's node: none in content; same standing hypothesis as lem:J-order. The
limit may be `∞`.

### `Incognita.Statements.P013.programme_shape` (lem:D-limit)

From the Lean alone: for one of the four distances, arm data with `μ ≤ 1` and `c ≥ 0`: either
`J(x, c) = ∞` for every `x > 0`, or `J(·, c)` is finite on `(0, ∞)`, its real values are concave
there and it is strictly increasing there. In both cases some `x > 0` has `J(x, c) ≥ 1`, and
`J(x, c) > 1` for every `x > D(c)`.

Difference with the paper's node: `D_a(c) < ∞` is written as the nonemptiness of the set of the
infimum, because `D` is a real `sInf`. "Nondecreasing" is implied by "strictly increasing".

### `Incognita.Statements.P013.programme_growth` (lem:growth)

From the Lean alone: for one of the four distances, arm data with `μ ≤ 1`, and `c ≥ 0` such that
`J(x, c) < ∞` for every `x > 0`: every `x > D(c)` has `1 + (x - D(c)) 𝒦_inf(P, μ) ≤ J(x, c)`, in
`[0, ∞]`.

Difference with the paper's node: none. The inequality is in `[0, ∞]`, with a positive factor
`x - D(c)`, so no convention on `0 · ∞` is used.

### `Incognita.Statements.P013.constant_continuous` (lem:D-cont)

From the Lean alone: for one of the four distances and arm data with `μ < 1`, `c ↦ D(c)` is
continuous and nonincreasing on `[0, ∞)`.

Difference with the paper's node: none.

### `Incognita.Statements.P013.gain_criterion` (prop:gain (a))

From the Lean alone: for one of the four distances, arm data with `μ < 1`, and a law `Q` with
`m(Q) ≥ μ` and `KL(P, Q) = 𝒦_inf(P, μ)`: for every `c > 0`, `D(c) < 1/𝒦_inf(P, μ)` if and only if
`l < d(Q, P')`; if `d(Q, P') ≤ l`, then `D(c) = 1/𝒦_inf(P, μ)` for every `c ≥ 0`; and
`D(0) = 1/𝒦_inf(P, μ)`.

Difference with the paper's node: none in content; `Q` is the paper's `Q⋆_a` (decision 11).

### `Incognita.Statements.P013.gain_many_samples` (prop:gain (b))

From the Lean alone: for one of the four distances and arm data with `μ < 1`, let `𝒦^∞` be the
infimum of `KL(P, Q)` over the laws `Q` with `d(Q, P') ≤ l` and `m(Q) ≥ μ`. Then `1/𝒦^∞ ≤ D(c)` for
every `c ≥ 0`, and `D(c) → 1/𝒦^∞` as `c → ∞`; both in `[0, ∞]`, with `1/∞ = 0`.

Difference with the paper's node: the claims are in `[0, ∞]` through `ENNReal.ofReal`, which loses
nothing since `D(c) ≥ 0` and `𝒦^∞ ≥ 𝒦_inf(P, μ) > 0`.

### `Incognita.Statements.P013.gain_mean_comparison` (prop:gain (c))

From the Lean alone: for arm data with `μ < 1` and a law `Q` with `m(Q) ≥ μ` and
`KL(P, Q) = 𝒦_inf(P, μ)`: `|μ - m(P')| ≤ d(Q, P')` for each of the four distances, with equality for
the mean gap; and if `l < |μ - m(P')|`, then `D(c) < 1/𝒦_inf(P, μ)` for each of the four distances
and every `c > 0`.

Difference with the paper's node: "the source data help" is the left side of the criterion of (a),
`D_a(c) < 1/𝒦_inf(ν_a, μ⋆)` for every `c > 0`.

### `Incognita.Statements.P013.grid_constant_limit` (thm:main (iii))

From the Lean alone: for one of the four distances and arm data with `μ ≤ 1`: for every `c ≥ 0`,
`D(c) ≤ D_{M'}(c) ≤ D_M(c)` when `M, M' ≥ 1` and `M` divides `M'`, and `D_M(c) → D(c)` as `M → ∞`;
`𝒦_M ≤ 𝒦_{M'} ≤ 𝒦_inf(P, μ)` for the same `M, M'`, and `𝒦_M → 𝒦_inf(P, μ)`, in `[0, ∞]`.

Difference with the paper's node: only item (iii); items (i) and (ii), on the learner, are
`grid_upper_bound`. The hypothesis `d(ν_{i⋆}, ν'_{i⋆}) < L_{i⋆}` of the theorem is absent: item (iii) does
not involve `i⋆`, and the instance of decision 10 satisfies it (`d(δ_μ, δ_μ) = 0`), so the statement
is equivalent to the paper's item.

### `Incognita.Statements.P013.grid_strict_loss` (lem:strict-loss)

From the Lean alone: let `j + 2 ≤ M`, `u = j/M`, `v = (j+1)/M`, `u < x < v`, `v ≤ μ₁ < 1` and
`θ = M x - j`. For the law `δ_x` and the level `μ₁`,
`𝒦_M ≤ (1-θ) log((1-u)/(1-μ₁)) + θ log((1-v)/(1-μ₁))`; the right side is less than
`log((1-x)/(1-μ₁))`; and `𝒦_inf(δ_x, μ₁) = log((1-x)/(1-μ₁))`.

Difference with the paper's node: none in content. "The notation above" (`M ≥ 2`,
`j ∈ {0, …, M-2}`, `ν₁ = δ_{μ₁}`, `ν₂ = δ_x`) is in the hypotheses; `μ₁` is the largest mean, so
`𝒦^(M)_2` is `𝒦_M` at `δ_x` and `μ₁`. The two relations with a value of `[0, ∞]` go through
`ENNReal.ofReal` of nonnegative reals.

### `Incognita.Statements.P013.unrounding` (lem:unround)

From the Lean alone: let `M ≥ 1`, `P` a law and `q` a probability measure on `ℝ` carried by `S_M`
with `KL(P ρ_M, q) < ∞`. Some law `Q` has `KL(P, Q) ≤ KL(P ρ_M, q)`, `W₁(Q, q) ≤ 1/M` and
`|m(Q) - m(q)| ≤ 1/M`.

Difference with the paper's node: none.

### `Incognita.Statements.P013.grid_rate` (prop:rate)

From the Lean alone: let `d` be `W₁` or the mean gap, `P, P'` laws, `m(P) < μ < 1`, `d(P, P') < l`
and `M ≥ 1`. Put `g = l - d(P, P')`, `ε = (1/M)(2/g + (1 + 2/g)/(1 - μ))` and `η = log(1/(1 - ε))`.
If `ε < 1` and `η < 𝒦_inf(P, μ)`, then for every `c ≥ 0`,
`D(c) ≤ D_M(c) ≤ D(c) + η (D(c) + c)/(𝒦_inf(P, μ) - η)`.

Difference with the paper's node: none in content. `g_a`, `ε_M`, `η_M` are defined in the text of
the paper before the proposition; `l > 0` is not a hypothesis because it follows from
`0 ≤ d(P, P') < l`.

### `Incognita.Statements.P013.lower_bound` (prop:lower)

From the Lean alone: let there be a finite set of at least two arms, one of the four distances and
bounds `L_k > 0`. Let `N'(T)` be deterministic source sizes and `π` a learner consistent, for these
sizes, on all pairs of instances on `[0, 1]` with `d(ν_k, ν'_k) < L_k` for every `k`. Let `(ν, ν')`
be such a pair, `a` an arm with `m(ν_a) < μ⋆`, and suppose `c̄ = limsup_T N'_a(T)/log T < ∞`. Then
`D_a(c̄) ≤ liminf_T E[N_a(T)]/log T`, in `[0, ∞]`.

Difference with the paper's node: none.

### `Incognita.Statements.P013.strict_alternatives` (lem:perturb)

From the Lean alone: for one of the four distances, laws `P, P'` with `d(P, P') < l` and
`m(P) < μ < 1`, and laws `Q, Q'` with `m(Q) ≥ μ`, `d(Q, Q') ≤ l` and `KL(P, Q) < ∞`: let
`s ∈ (0, 1/2)`, `t = s(1 - μ)/2`, `Q_s = (1 - t - s) Q + t P + s δ_1` and
`Q'_s = (1 - t - s) Q' + t P' + s δ_1`. Then `m(Q_s) > μ`, `d(Q_s, Q'_s) < l`,
`KL(P, Q_s) ≤ KL(P, Q) + log(1/(1 - t - s))`, and `KL(P', Q'_s)` is at most `log(1/t)` and at most
`KL(P', Q') + log(1/(1 - t - s))`.

Difference with the paper's node: none in content; `(ν, ν') ∈ Θ` enters through `d(P, P') < l`.

### `Incognita.Statements.P013.tv_dual_integrand` (thm:tv-dual (a))

From the Lean alone: let `x, c > 0`, `p, p', η, v ≥ 0`, `A + η ≥ 0` and `A + v ≥ 0`. Some
`g ∈ [0, 1]` has `A + η g ≥ 0` and `v - η g ≥ 0`. Let `Φ` be the supremum over these `g` of
`x p log((A + η g)/x) + c p' log((v - η g)/c)`, in `[-∞, ∞]` with `log 0 = -∞` and
`0 · (-∞) = 0`. If `v > η` and `(v - η) x p > (A + η) c p'`, `Φ` is the value at `g = 1`; if `A > 0`
and `v x p < A c p'`, it is the value at `g = 0`; if neither holds,
`Φ = x p log(p (A + v)/(x p + c p')) + c p' log(p' (A + v)/(x p + c p'))`.

Difference with the paper's node: none in content. For `x p + c p' = 0` the last formula is `0` by
the conventions, which is the paper's reading.

### `Incognita.Statements.P013.tv_dual` (thm:tv-dual (b))

From the Lean alone: let `P, P'` be laws, `μ ∈ [0, 1)`, `l ∈ (0, 1)` and `x, c > 0`. Let `𝒟` be the
set of `(λ, η, v) ∈ [0, ∞)³` such that, with `u = x + c - v - η l`, `u - λ(1 - μ) + η ≥ 0` and
`u - λ(1 - μ) + v ≥ 0`. For a measure `σ`, let `G_σ(λ, η, v)` be the integral over `[0, 1]`, against
`σ`, of `Φ(p(y), p'(y); u - λ(y - μ), v, η)`, `p` and `p'` being the densities of `P` and `P'`; let
`G = G_{P + P'}`. Then `𝒟` is compact; `a G(z) + b G(z') ≤ G(a z + b z')` for `z, z' ∈ 𝒟` and
weights `a, b ≥ 0` of sum `1`; `G_σ = G` on `𝒟` for every `σ`-finite `σ` with `P, P' ≪ σ`; and the
largest value of `G` on `𝒟` exists and is `J(x, c)` for the total variation.

Difference with the paper's node: none in content. The last sentence of the item (`μ = μ⋆`) is the
same claim, `J_a(x, c)` being `unitProgramme` at `μ⋆`. "The dominating measure" is `σ`-finite.

### `Incognita.Statements.P013.tv_max_mean` (lem:tv-max-mean)

From the Lean alone: for a law `Q'` and `L ∈ [0, 1]`, the largest mean of a law `Q` with
`TV(Q, Q') ≤ L` exists and is `inf_{t ∈ [0,1]} ((1 - t) L + ∫ max(y, t) dQ'(y))`.

Difference with the paper's node: none.

### `Incognita.Statements.P013.splitting_source_exponent` (prop:splitting (a))

From the Lean alone: for the total variation, `l ∈ (0, 1)` and arm data with `μ < 1`, let `Λ` be the
infimum of `KL(P', Q')` over the pairs of laws with `m(Q) ≥ μ` and `TV(Q, Q') ≤ l`, and
`m^TV = inf_{t ∈ [0,1]} ((1 - t) l + ∫ max(y, t) dP'(y))`. Then `J(x, 1) → Λ` as `x ↓ 0`; `Λ` is the
supremum over `t ∈ [0, 1]` of `𝒦_inf(P'_t, μ - (1 - t) l)`, `P'_t` being the image of `P'` by
`y ↦ max(y, t)`; `Λ > 0` if and only if `m^TV < μ`; and for `c ≥ 0`, `D(c) = 0` if and only if
`c Λ ≥ 1`.

Difference with the paper's node: none.

### `Incognita.Statements.P013.splitting_criterion` (prop:splitting (b))

From the Lean alone: with the data and `Λ` of (a), and a law `Q` with `m(Q) ≥ μ` and
`KL(P, Q) = 𝒦_inf(P, μ)`, consider the condition "some law `Q'` has `KL(P', Q') = Λ` and
`TV(Q, Q') ≤ l`". For all `x, c > 0`, `J(x, c) = x 𝒦_inf(P, μ) + c Λ` if and only if the condition
holds. If it holds, `D(c) = (1 - c Λ)_+/𝒦_inf(P, μ)` for every `c ≥ 0`. If it fails,
`D(c) < (1 - c Λ)_+/𝒦_inf(P, μ)` for every `c > 0` with `c Λ < 1`.

Difference with the paper's node: the paper's "either … or …" is attached to the condition, as its
proof does. `Λ` is finite, so its real value is exact.

### `Incognita.Statements.P013.splitting_strict_coupling` (prop:splitting (c))

From the Lean alone: with the data, `Λ`, `m^TV` and `Q` of (a) and (b), suppose `TV(Q, P') > l` and
`m^TV ≥ μ`. Then `Λ = 0`, and for every `c > 0`,
`0 < D(c) < 1/𝒦_inf(P, μ) = (1 - c Λ)_+/𝒦_inf(P, μ)`.

Difference with the paper's node: none.

### `Incognita.Statements.P013.dirac_constant` (prop:dirac)

From the Lean alone: let there be two arms `i ≠ a`, `0 < z < μ₁ < 1`, `L_k > 0`, `ν_i = δ_{μ₁}` and
`ν_a = δ_z`; the source instance is `ν` too. Then `(ν, ν)` is in the class of pairs for each of the
four distances, `μ⋆ = μ₁`, and `𝒦_inf(δ_z, μ₁) = κ` with `κ = log((1 - z)/(1 - μ₁))`. For every
`c ≥ 0`, `D_a(c) = (1 - c Λ₁)_+/κ` for the total variation and the Kolmogorov distance, with
`Λ₁ = (log((1 - z)/(1 - μ₁ + L_a(1 - z))))_+`, and `D_a(c) = (1 - c Λ₂)_+/κ` for `W₁` and the mean
gap, with `Λ₂ = (log((1 - z)/(1 - μ₁ + L_a)))_+`. If `μ₁ - z ≤ L_a < (μ₁ - z)/(1 - z)`, then
`D_a(c) = 1/κ` for every `c ≥ 0` for `W₁` and the mean gap; for the two others, `D_a(c) < 1/κ` for
every `c > 0` and `D_a(c) = 0` for every `c ≥ 1/Λ₁`.

Difference with the paper's node: none in content. The arms are the elements of any two-element
type.

### `Incognita.Statements.P013.types_count` (lem:types-count)

From the Lean alone: let `m ≥ 1`. (1) Let `P` be a probability measure carried by `S_m`, `X_j`
independent random variables of law `P`, and `n ≥ 1`. Almost surely the vector of the frequencies of
the points of `S_m` among `X_0, …, X_{n-1}` is in the set of the probability vectors `r` on `S_m`
with all `n r(y)` integers; this set is finite, with `binom(n + m, m)` elements; and each of its
elements `r` is the vector of frequencies with probability at most `e^{-n KL(r, P)}`. (2) For
`b > 0`, `∑_{n ≥ 0} binom(n + m, m) e^{-b n} = 1/(1 - e^{-b})^{m+1}`.

Difference with the paper's node: none in content. The set of types is described by integrality.

### `Incognita.Statements.P013.types_source` (lem:types-source)

From the Lean alone: let `m ≥ 1`, one of the four distances (computed on `S_m`), `X_j` independent
of law `p'` carried by `S_m`, `p̂_n` the vector of frequencies of the first `n`, and `η ∈ (0, 1]`.
Let `q̄_0 = p'` and, for `n ≥ 1`, `q̄_n = p̂_n` if `d(p̂_n, p') ≤ η/2` and
`q̄_n = (1 - η/2) p' + (η/2) p̂_n` otherwise. Almost surely `d(q̄_n, p') ≤ η/2` for every `n`, and
`E[sup_{n ≥ 0} e^{n KL(p̂_n, q̄_n)}] ≤ 1/(1 - e^{-η³/4})^{m+1}`.

Difference with the paper's node: the first claim is almost sure, because the draws are in `S_m`
almost surely only. The term `n = 0` of the supremum is `e^0 = 1`.

### `Incognita.Statements.P013.types_dev` (lem:types-dev)

From the Lean alone: let `m ≥ 1`, one of the four distances (computed on `S_m`), `X_j` independent of
law `p` carried by `S_m`, `p̂_s` the vector of frequencies of the first `s`, `ε, ϱ ∈ (0, 1]`,
`θ = min(ε, ϱ)` and `u ≥ 0`. Let `H(r)` be the infimum of `KL(r, q)` over the probability vectors `q`
on `S_m` with `m(q) ≥ m(p) - ε` and `d(q, p) ≤ ϱ`. Then
`∑_{s ≥ 1} P(s H(p̂_s) > u) ≤ e^{-u} (1/(1 - e^{-2θ³})^{m+1} - 1)`.

Difference with the paper's node: `H` is an infimum, equal to the paper's minimum.

### `Incognita.Statements.P013.w1_empirical` (lem:w1-emp)

From the Lean alone: (1) for numbers `x_i, w_i ∈ [0, 1]` and `M, n ≥ 1`, the empirical laws of
`r_M(x_0, w_0), …, r_M(x_{n-1}, w_{n-1})` and of `x_0, …, x_{n-1}` are within `1/M` in `W₁`. (2) For
a law `P`, independent `X_i` of law `P` and `ϱ ∈ (0, 1]`, the empirical law `P̂_n` of the first `n`
has `P(W₁(P̂_n, P) ≥ ϱ) ≤ (8/ϱ) e^{-n ϱ²/2}` for every `n ≥ 1`, and the sum of these probabilities
over `n ≥ 1` is at most `16/ϱ³`.

Difference with the paper's node: (a) is stated for all sequences of numbers, which contains the
target observations and the source values of every arm, at every outcome.

### `Incognita.Statements.P013.empty_index` (lem:empty)

From the Lean alone: let `P̂, P̂'` be laws carried by disjoint finite sets, `n, n' ≥ 1` integers,
`δ > 0` and `L ∈ (0, 1)` with `δ/n + δ/n' < 1 - L`. No laws `q, q'` satisfy both
`n KL(P̂, q) + n' KL(P̂', q') ≤ δ` and `TV(q, q') ≤ L`.

Difference with the paper's node: `n`, `n'` are integers, the sample sizes of its use.

### `Incognita.Statements.P013.almost_empty_index` (lem:almost-empty)

From the Lean alone: let `P̂, P̂'` be laws, `A' ⊆ [0, 1]` measurable with `P̂'(A') = 1` and
`P̂(A') ≤ ϑ`, `ϑ ∈ [0, 1)`, `n, n' ≥ 1` integers, `δ > 0` and `L ∈ (0, 1)` with
`ϑ + √(δ/(2n)) + δ/n' < 1 - L`. No laws `q, q'` satisfy both
`n KL(P̂, q) + n' KL(P̂', q') ≤ δ` and `TV(q, q') ≤ L`.

Difference with the paper's node: as for lem:empty, `n` and `n'` are integers.

### `Incognita.Statements.P013.refined_upper_bound` (thm:refined (i), (ii); thm:fast (i), (ii))

Setting, for this statement and the next ones. The arms are a finite set of at least two elements,
`d` is one of the four distances, `L_k > 0`, `ν` and `ν'` are instances with laws on `[0, 1]`, and `i`
is an arm of maximal mean `μ⋆` with `d(ν_i, ν'_i) < L_i`; nothing is asked of the other arms. "Random
sizes" is a measurable function of the source stacks and of the source randomisation. "The rounded
learner with `(M, δ)`" draws independent uniform variables, one per source value and one per possible
reward, and pulls each arm once; then, after `t` rounds, it rounds all its data to `S_{M_t}` with
these variables and pulls an arm drawn uniformly among those of maximal index of
KL-UCB-`d`-Transfer at the rate `δ_t`.

From the Lean alone: let `(M, δ)` be either a grid schedule with the rate
`δ_t = log(t ∨ 3) + log log(t ∨ 3)`, or a fast grid schedule for a function `ψ`, with the rate
`δ_t + (M_t + 1) ψ(M_t)`. Let `N'(T)` be random sizes for each `T`, and `a` an arm with `μ_a < μ⋆`.
For the rounded learner with `(M, δ)`: the `limsup` of `E N_a(T) / log T` is at most
`1/𝒦_inf(ν_a, μ⋆)`; for every `ε > 0`, for `T` large,
`E N_a(T) / log T ≤ E[D_a(N'_a(T) / log T)] + ε`; and if `N'_a(T) / log T` tends to `c ≥ 0` in
probability, the `limsup` is at most `D_a(c)`.

Difference with the paper's nodes: the two theorems are one statement, by cases on the learner. The
`limsup` in (ii) is unfolded (decision 16). Otherwise none in content.

### `Incognita.Statements.P013.fast_optimal_arm` (thm:fast, last claim)

From the Lean alone: let `ψ` be nonnegative and nondecreasing on the integers `m ≥ 1`, with limit
`∞`, `ε ∈ (0, 1]` and `g > 0`. There is a real `C` such that, for every setting with
`L_i - d(ν_i, ν'_i) = g`, every fast grid schedule `M` for `ψ`, every `T ≥ 3` and all random sizes,
the expected number of rounds `t`, `K ≤ t < T`, at which the index of `i` is below `μ⋆ - ε` is at
most `C (1 + log log T)`, for the rounded learner with the rate `δ_t + (M_t + 1) ψ(M_t)`.

Difference with the paper's node: the sum of probabilities is the expectation of the count.

### `Incognita.Statements.P013.optimal_arm_schedule` (lem:opt-sched)

From the Lean alone: let `M` be a grid schedule, `a` an arm with `μ_a < μ⋆`, `0 < ε ≤ 1` with
`ε < μ⋆ - μ_a`, `η = min(1, L_i - d(ν_i, ν'_i))`, `θ = min(ε, η/2)`,
`C₁(m) = (1 - e^{-η³/4})^{-(m+1)}` and `C₂(m) = (1 - e^{-2θ³})^{-(m+1)} - 1`. For the rounded learner
with the rate `δ_t` and random sizes `N'(T)`, the expected number `E 𝒜_T` of rounds `K ≤ t < T` with
the index of `i` below `μ⋆ - ε` is at most `M_T C₁(M_T) + C₁(M_T) C₂(M_T) (1 + log log T)` for every
`T ≥ 3`, and `E 𝒜_T / log T → 0`.

Difference with the paper's node: none in content.

### `Incognita.Statements.P013.optimal_arm_bonus` (lem:opt-fast)

From the Lean alone: let `ψ` be as in `fast_optimal_arm`, `M` any nondecreasing sequence of integers
`≥ 1`, `ε ∈ (0, 1]`, `η`, `θ` as above, `A = log(1/((1 - e^{-η³/4})(1 - e^{-2θ³})))` and `C` the
supremum over `m ≥ 1` of `exp((m + 1)(A - ψ(m)))`. Then `C < ∞`. For the rounded learner with the
rate `δ_t + (M_t + 1) ψ(M_t)`: for every `t ≥ K` and all random sizes, in the game of `t` rounds, the
index of `i` after these rounds is below `μ⋆ - ε` with probability at most `C e^{-δ_t}`; for every
`T ≥ 3` and all random sizes, `E 𝒜_T ≤ C (1 + log log T)`.

Difference with the paper's node: the probability at round `t` is computed at the horizon `t`; the
law of the first `t` rounds does not depend on the horizon.

### `Incognita.Statements.P013.suboptimal_arm_count` (lem:sub-sched (a))

From the Lean alone: let `(M, δ)` be as in `refined_upper_bound`, `a` an arm with `μ_a < μ⋆`,
`0 < ε ≤ 1` with `ε < μ⋆ - μ_a`, and `𝒦_ε = 𝒦_inf(ν_a, μ⋆ - ε)`. For every `T` and all values of the
rounding variables and of the source data, almost surely in the stack model of the online phase, the
number of rounds `K ≤ t < T` at which `a` is pulled with an index at least `μ⋆ - ε` is at most
`𝓑⁰_T`, the number of `s ∈ [1, T]` for which some `m ≥ M_s` has `s 𝒦_inf(r, μ⋆ - ε) ≤ δ_T`, where
`r` is the empirical law of the first `s` values of the stack of `a` rounded to `S_m`. Moreover
`0 < 𝒦_ε < ∞`, and for every `ξ > 0` with `ξ < 𝒦_ε` there are `ϱ ∈ (0, 1]` and `T₁` such that
`E 𝓑⁰_T ≤ δ_T/(𝒦_ε - ξ) + 128/ϱ³` for `T ≥ T₁`.

Difference with the paper's node: the first inequality holds almost surely and for all fixed source
data, as in `Incognita.Statements.P002.sub_reduction`. The second one has no source sizes because
`𝓑⁰_T` does not read them.

### `Incognita.Statements.P013.suboptimal_arm_constant` (lem:sub-sched (b))

From the Lean alone: let `(M, δ)` be as in `refined_upper_bound`, `μ_a < μ⋆ < 1` and `γ > 0`. There
is `ε₀`, `0 < ε₀ < min(1, μ⋆ - μ_a)`, such that for `0 < ε < ε₀`, all random sizes `N'(T)` and every
`κ > 0`, for `T` large, the expected number of rounds `K ≤ t < T` at which `a` is pulled with an
index at least `μ⋆ - ε` is at most `E[D_a(N'_a(T) / log T)] log T + (2γ + κ) log T`.

Difference with the paper's node: `o(log T)` is unfolded (decision 16).

### `Incognita.Statements.P013.grid_upper_bound` (thm:main (i), (ii))

From the Lean alone: let `M ≥ 1`, `N'(T)` deterministic sizes and `μ_a < μ⋆`. For the rounded learner
on the fixed grid `S_M` with the rate `δ_t`, the `limsup` of `E N_a(T) / log T` is at most `1/𝒦_M`,
with `𝒦_M > 0`; and if `N'_a(T) / log T → c ≥ 0`, it is at most `D_M(c)`.

Difference with the paper's node: none. Item (iii) is `grid_constant_limit`.

### `Incognita.Statements.P013.reduction` (lem:reduction)

From the Lean alone: let `M ≥ 1`, `ν, ν'` instances with laws on `[0, 1]`, and `ν_r`, `ν'_r` the
instances of their rounded laws. Under the product of the laws of the rounding variables, of the
source space of `ν'` and of the target stacks of `ν`, the source randomisation, the rounded source
stacks and the rounded target stacks have the joint law of the source space of `ν'_r` and of
independent target stacks of `ν_r`. For two laws carried by `S_M`, `d_𝓕` is the metric of the
restrictions to `S_M` of the test functions. For all deterministic sizes and every `T`, the first `T`
arms have the same law for the rounded learner on `S_M` against `(ν, ν')` and for
KL-UCB-`d`-Transfer on `S_M` against `(ν_r, ν'_r)`.

Difference with the paper's node: the `V_t` of (a) are in the kernels of the learners (decision 8).
No condition on the number of arms or on the drift.

### `Incognita.Statements.P013.exact_constant` (cor:exact, consistency and numbers of pulls)

From the Lean alone: let there be a finite set of at least two arms, one of the four distances,
`L_k > 0`, and `π₀` the rounded learner with `(M, δ)` as in `refined_upper_bound`. Let `N'(T)` be
deterministic sizes. Then `π₀` is consistent for these sizes on the class `Θ` of the pairs of
instances on `[0, 1]` with `d(ν_k, ν'_k) < L_k` for every `k`. For every `(ν, ν') ∈ Θ`, every arm `a`
with `μ_a < μ⋆` and every `c ≥ 0` with `N'_a(T) / log T → c`: `E N_a(T) / log T → D_a(c)` for `π₀`, and
`D_a(c) ≤ liminf_T E N_a(T) / log T` for every learner consistent on `Θ` for these sizes.

Difference with the paper's node: none. The claims on the regret are the next statement.

### `Incognita.Statements.P013.exact_regret` (cor:exact, regret)

From the Lean alone: in the same setting, let `(ν, ν') ∈ Θ` and suppose `N'_k(T) / log T → c_k` for
every arm `k` with `μ_k < μ⋆`. Let `𝓡 = ∑_{k : μ_k < μ⋆} (μ⋆ - μ_k) D_k(c_k)`. For `π₀`,
`∑_k (μ⋆ - μ_k) E N_k(T) / log T → 𝓡`; and `𝓡` is the least element of the set of the values
`liminf_T ∑_k (μ⋆ - μ_k) E N_k(T) / log T` over the learners consistent on `Θ` for the sizes `N'`.

Difference with the paper's node: none in content. `c_k ≥ 0` is not a hypothesis because it follows
from the limit.

### `Incognita.Statements.P013.grid_optimal_constant` (cor:optimal, consistency and numbers of pulls)

From the Lean alone: let there be at least two arms, one of the four distances, `L_k > 0`,
`(ν, ν') ∈ Θ`, and deterministic sizes with `N'_k(T) / log T → c_k` for every arm `k` with `μ_k < μ⋆`.
For every `M ≥ 1`, the rounded learner on the fixed grid `S_M` with the rate `δ_t` is consistent on `Θ`
for every sequence of deterministic sizes. For every arm `a` with `μ_a < μ⋆` and every `M ≥ 1`, its
ratio `E N_a(T) / log T`, for the sizes `N'`, has a `liminf` at least `D_a(c_a)` and a `limsup` at most
`D_M(c_a)`; and `D_M(c_a) → D_a(c_a)` as `M → ∞`.

Difference with the paper's node: none in content; the inequality `liminf ≤ limsup` of the paper's
chain is stated too.

### `Incognita.Statements.P013.grid_optimal_regret` (cor:optimal, regret)

From the Lean alone: with the same hypotheses and `𝓡 = ∑_{a : μ_a < μ⋆} (μ⋆ - μ_a) D_a(c_a)`: every
learner consistent on `Θ` for the sizes `N'` has
`liminf_T ∑_k (μ⋆ - μ_k) E N_k(T) / log T ≥ 𝓡`; and the `limsup` in `T` of the same ratio, for the
rounded learner on `S_M` with the rate `δ_t`, tends to `𝓡` as `M → ∞`.

Difference with the paper's node: none.

### `Incognita.Statements.P013.grid_suboptimal` (prop:fixed-grid)

From the Lean alone: let there be two arms `i ≠ a`, one of the four distances, `L_k > 0`,
`j + 2 ≤ M`, `j/M < x < (j+1)/M`, `(j+1)/M ≤ μ₁ < 1`, `ν_i = δ_{μ₁}` and `ν_a = δ_x`; the source
instance is `ν` too. Then `(ν, ν) ∈ Θ`, `D_a(0) = 1/𝒦_inf(δ_x, μ₁)`, and without source data the
rounded learner on `S_M` with the rate `δ_t` has `E N_a(T) / log T → 1/𝒦_M`, where `𝒦_M` is taken at
`ν_a` and `μ⋆`; moreover `1/𝒦_inf(δ_x, μ₁) < 1/𝒦_M`.

Difference with the paper's node: none in content. The arms are the elements of any two-element type.

### `Incognita.Statements.P013.empirical_linear_regret` (prop:naive)

From the Lean alone: let there be two arms `i ≠ a`, the total variation with the bound `l ∈ (0, 1)`
for both arms, and an instance `ν` with laws on `[0, 1]`, without atoms, and `m(ν_a) < m(ν_i)`; the
source instance is `ν` too. Then `(ν, ν) ∈ Θ`. For every `T ≥ 3` and all random sizes that are almost
surely at least `2 δ_T/(1 - l)` for both arms, the learner that pulls each arm once, then an arm drawn
uniformly among those of maximal index, the index of `k` after `t` rounds being the supremum of `m(q)`
over the pairs of laws with `TV(q, q') ≤ l` and
`N_k(t) KL(ν̂_k(t), q) + N'_k KL(ν̂'_k, q') ≤ δ_t` (`-∞` if there is none), satisfies
`E N_a(T) ≥ T/2 - 4 δ_T/(1 - l) - 2`. For the sizes `N'_k(T) = ⌈2 δ_T/(1 - l)⌉`,
`N'_k(T) / log T → 2/(1 - l)` and this learner is not consistent on `Θ`.

Difference with the paper's node: none in content. The bound is compared in `[0, ∞]`; it is trivial
when the right side is negative.

### `Incognita.Statements.P013.grid_size_barrier` (prop:grid-barrier)

From the Lean alone: let there be two arms `i ≠ a`, the total variation with the bound `l ∈ (0, 1)`
for both arms, and an instance `ν` with laws on `[0, 1]` that have densities at most `B`, `B ≥ 1`, with
`m(ν_a) < m(ν_i)`; the source instance is `ν` too. Let `(M_t)` and `(δ_t)` be nondecreasing on `t ≥ 1`,
with `M_t ≥ 1` an integer, `δ_t > 0` and `limsup_t δ_t / log t ≤ A`, `A ≥ 1`. Let `c > A/(1 - l)`,
`η = 1 - l - A/c`, and suppose `liminf_t M_t / log t > 6 B c/η`. Then `(ν, ν) ∈ Θ`, and for the sizes
`N'_k(T) = ⌈c log T⌉` the rounded learner with `(M, δ)` satisfies `liminf_T E N_a(T) / T ≥ 1/2` and is
not consistent on `Θ`.

Difference with the paper's node: none in content. `A` is the paper's `α` and `δ` its `δ̄`. The
density is bounded everywhere; a density bounded almost everywhere has such a version.

## Open problems

None: every definition of the paper has a Lean name and every result has a frozen statement; no node
is ambiguous or seems false, and no modelling choice is open.
