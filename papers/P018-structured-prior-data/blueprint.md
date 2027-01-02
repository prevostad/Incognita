# Blueprint of P018-structured-prior-data

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has about forty results to freeze, the lemmas of its appendices included. They do not fit in
one statements pull request (AGENTS.md §6.1). The first one added the definitions of the model, of the
value, of the evidence, of the schedules and of the price of `d` goods, with their checks. The second one
freezes the results on the value and the lower bounds: twelve results, in eighteen statements. The third
one freezes the results on UCB1, the evidence, the schedules and the goods, the robust plan, and the four
other results that need no definition of the paper's learners: fourteen results, in seventeen statements. The
fourth one defines the learner `Plan-Test-Commit` and freezes the three theorems and the three lemmas on its
regret with a slow schedule: six results, in seven statements. The fifth one freezes the other results on
this learner: the finite classes, the constant parameters, the failure of the realised value and the two
corollaries, five results in five statements. The sixth one defines the learner `Anytime Plan-Test-Commit`
and freezes the four lemmas on it that Theorem `thm:price`(i) uses: four results in four statements. The
seventh one, for version 3 of the paper, freezes three claims of the text that are in no labelled result
(entries SC1 to SC3 of `statement-corrections.md`), in three statements, with no new definition. No result of
the paper remains to freeze.

The names of definitions without a namespace are in `Incognita.TransferBandits`. The frozen statements
are in `Incognita.Statements.P018`, one file each; the proof of `<name>` will be `Incognita.P018.<name>`,
and its witness is `Incognita.P018.<name>_satisfiable`, in `Incognita/P018/Witnesses.lean`.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:model | definition | `StructuredModel`, `StructuredModel.targetKL` (`κ_k`), `StructuredModel.sourceKL` (`κ'_j`), `StructuredModel.suboptimalAt` (`𝓑_k`), `StructuredModel.uniqueOptimal` (`Θ_1`); reused: LML's `Bandits.gap`, `Bandits.bestArm`, `unitBandits` (P003) | `Incognita/TransferBandits/StructuredModel.lean`; decisions 1, 2 |
| ass:model | assumption | `StructuredModel.HasContinuousDivergences` | `StructuredModel.lean`; decision 1 |
| def:game | definition | `onlineRegret`; reused from P016: `PriorDataAlgorithm`, `priorGame`; stack model `priorStackMeasure`, `priorStackHist` | `Incognita/TransferBandits/StructuredGame.lean`; decision 4 |
| def:source | definition | `sizeRatio` (`c_T`), `StructuredModel.sourcePrior`; reused from P003: `SourceSpace`, `sourceLaw`, `sourceCount`, `IsSizeRule`, `IsSourceStrategy` | `StructuredGame.lean`; decision 4 |
| def:cons | definition | `StructuredModel.IsConsistentLearner` | `StructuredGame.lean`; decision 4 |
| def:value | definition | `StructuredModel.alternatives`, `StructuredModel.closedAlternatives`, `StructuredModel.information`, `StructuredModel.programme`, `StructuredModel.value`, `StructuredModel.closedValue`; reused: the cost `Incognita.BatchedBandits.allocationCost` (P012) | `StructuredModel.lean`; decision 2 |
| def:regular | definition | `StructuredModel.IsRegular` | `StructuredModel.lean` |
| lem:value | definition | `StructuredModel.valueBound` (`H_θ`) | `StructuredModel.lean`; `Δ_min` is `Incognita.BatchedBandits.minGap` |
| lem:cont | definition | `StructuredModel.divergenceBound` (`κ̄`) | `StructuredModel.lean` |
| def:tolvalue | definition | `StructuredModel.toleranceSet`, `StructuredModel.toleranceValue` | `StructuredModel.lean`; decision 3 |
| def:envelope | definition | `StructuredModel.valueEnvelope` | `StructuredModel.lean`; decision 3 |
| def:realised | definition | `StructuredModel.realisedValue`; reused from P016: `priorLogRatio` (`λ_T`) | `StructuredGame.lean`; decision 5 |
| def:cells | definition | `dyadicCell`, `cellLaw`, `cellFreq`, `cellDist` | `Incognita/TransferBandits/LaplaceEvidence.lean`; decision 6 |
| def:laplace | definition | `laplaceEvidence`; reused: LMLExplore's `LMLExplore.laplacePredictor` | `LaplaceEvidence.lean`; decision 6 |
| def:evidence | definition | `IsPriorEvidence`, `StructuredModel.sourceEvidence` | `Incognita/TransferBandits/EvidenceSchedule.lean`; decision 7 |
| def:sched | definition | `Schedule`, `initialPulls` (`n_0`), `cappedPulls`, `Schedule.maxPulls` (`m_T`), `Schedule.slack` (`ξ_T`) | `EvidenceSchedule.lean`; decision 8 |
| def:good | definition | `goodStacks` | `EvidenceSchedule.lean`; decision 9 |
| lem:quant | definition | `StructuredModel.IsCellPrecision` | `EvidenceSchedule.lean`: the conclusions (a) and (b), which (S2) also uses; decision 9 |
| def:slow | definition | `StructuredModel.IsSlowSchedule` | `EvidenceSchedule.lean`; decision 9 |
| def:ptc | definition | `StructuredModel.suboptimalBy` (`𝓑^g_k`), `StructuredModel.totalEvidence` (`Λ_n`), `StructuredModel.planTestCommit`, `StructuredModel.sourcePlanTestCommit` (with the evidence of the source data) | `StructuredModel.lean` for the first, `Incognita/TransferBandits/PlanTestCommit.lean` for the others; decisions 25-27 |
| alg:ptc | definition | `StructuredModel.ptcEstimates`, `StructuredModel.IsSufficient` (eq:plan), `StructuredModel.ptcPlans`; the loop on stacks: `StructuredModel.ptcStep` (`ptcEstimate`, `ptcDecide`, `ptcReplan`), `StructuredModel.ptcState`, `StructuredModel.PTCCommits`, `StructuredModel.PTCFallsBack`; the learner round by round: `observedStack`, `StructuredModel.ptcPlay`, `StructuredModel.ptcArm`, `StructuredModel.ptcHist`; reused: P006's `ucbArm`, `firstArgmax`, P001's `ScreenCore.tableOf` | `PlanTestCommit.lean`; that the learner is measurable is `StructuredModel.measurable_ptcArm`, in `Incognita/TransferBandits/PlanTestCommitMeasurable.lean`; decisions 25-27 |
| thm:finite | definition | `mixtureEvidence` (the evidence `𝔾_T` of claim (ii)) | `Incognita/TransferBandits/MixtureEvidence.lean`; decision 32 |
| def:fixed | definition | `Schedule.constant` | `EvidenceSchedule.lean`: the schedule; the learner is that of alg:ptc |
| def:goods | definition | `purchaseSet` (`P_i`), `IsPurchasePath`, `purchasePrice` (`Γ`), `priceOfGoods` (`Γ_d`) | `Incognita/TransferBandits/PurchasePrice.lean`; decision 10 |
| def:three | definition | `bernoulliSourceModel`, `threeScenarioMean`, `threeScenarioModel` | `Incognita/TransferBandits/StructuredExamples.lean`; decision 11 |
| prop:shift | definition | `CommonShiftParam`, `commonShiftModel` | `StructuredExamples.lean`: the model of the statement; decision 11 |
| def:epochs | definition | `Schedule.logEpoch` (`L_u`), `Schedule.epochHorizon` (`e^{L_u}`), `Schedule.epochEnd`, `Schedule.epochOf`, `Schedule.epochStep` (`α_u`), `StructuredModel.epochMargin` (`ζ_u`) | `Incognita/TransferBandits/AnytimePlanTestCommit.lean`; decision 36 |
| def:missing | definition | `StructuredModel.missingEvidence` (`need_u`), `StructuredModel.sufficientPurchases` (`S_{v,u}`) | `AnytimePlanTestCommit.lean`; decision 37 |
| def:apaths | definition | `StructuredModel.IsEpochPath`, `StructuredModel.epochPath` (`z_{v,u}(θ')`) | `AnytimePlanTestCommit.lean`; decision 38 |
| def:apt | definition | `Schedule.epochWeight` (`a_{u,v}`), `countAt`, `goalTime`, `APTPhase`, `StructuredModel.aptEstimates`, `StructuredModel.estimateTime`, `StructuredModel.aptEstimate` (`θ̂_u`), `StructuredModel.estimatePath` (`z_{v,u}`), `StructuredModel.aptTarget` (`z̄_u`), `StructuredModel.aptGoal`, `StructuredModel.aptPhase`, `StructuredModel.aptPlay`, `StructuredModel.aptArm`, `StructuredModel.anytimePlanTestCommit`; on a run: `StructuredModel.aptHist`, `StructuredModel.runEstimate`, `StructuredModel.runTarget`, `StructuredModel.aptExploration`, `StructuredModel.PlaysUCB`; reused: `observedStack`, `StructuredModel.totalEvidence`, `StructuredModel.sourceEvidence`, P006's `ucbArm`, `firstArgmax`, Mathlib's `hittingAfter` (`goalTime` is this hitting time for the counts, with `0` in place of `⊤`) | `AnytimePlanTestCommit.lean`; that the learner is measurable is `StructuredModel.measurable_aptArm`, in `Incognita/TransferBandits/AnytimePlanTestCommitMeasurable.lean`; decisions 39, 40 |
| def:safe | definition | `StructuredModel.IsGoodEpoch`, `StructuredModel.IsSafeEpoch`, `StructuredModel.IsEpochClose` | `AnytimePlanTestCommit.lean`; decision 41 |
| lem:epochs | definition | `StructuredModel.aptLateRegret` (`R°_T`) | `AnytimePlanTestCommit.lean`; decision 42 |
| lem:regular | lemma | `regular_of_dense` | frozen |
| lem:cont | lemma | `mean_tv_kl` (the two inequalities), `model_continuous` (the other claims) | frozen; decision 12 |
| lem:value | lemma | `information_ge` (a), `value_attained` (b), `value_convex` (c), `value_continuous` (d) | frozen; decision 2 |
| lem:usc | lemma | `value_semicontinuous` | frozen |
| lem:change | lemma | `change_of_measure` | frozen; decision 13 |
| lem:exchange | lemma | `exchange_prior` (a), `exchange_source` (b) | frozen; decisions 13, 14 |
| lem:truncated | lemma | `lower_truncated` | frozen; decision 14 |
| lem:lower | lemma | `lower_source` ((a) and (b)) | frozen; decision 14 |
| lem:lower-finite | lemma | `lower_finite` | frozen; decision 14 |
| lem:agree | lemma | `values_agree` | frozen; decision 14 |
| cor:product | corollary | `product_value` | frozen; decision 15 |
| prop:shift | proposition | `shift_regular` (first claim and (i)), `shift_value` ((ii)-(iv)) | frozen; decisions 11, 15 |
| lem:ucb | lemma | `ucb_regret` | frozen; decision 16 |
| lem:laplace | lemma | `laplace_lower` (a), `laplace_exp` (b) | frozen; decisions 6, 17 |
| lem:quant | lemma | `cell_precision` | frozen; decision 9 |
| lem:schedule | lemma | `slow_schedule` | frozen; decision 9 |
| lem:evid | lemma | `evidence_ge` | frozen; decision 18 |
| lem:source | lemma | `source_prior_evidence` (first claim), `source_evidence_ge` (second claim) | frozen; decisions 7, 18 |
| lem:plan | lemma | `robust_plan` | frozen; decision 24 |
| lem:bidding | lemma | `fractional_bidding` | frozen; decision 19 |
| lem:goods | lemma | `goods_values` | frozen; decision 10 |
| lem:paths | lemma | `monotone_purchases` | frozen; decision 19 |
| thm:generic | theorem | `generic_lower` | frozen; decisions 3, 20 |
| prop:frontier | proposition | `no_uniform_learner` | frozen; decision 21 |
| thm:price | theorem | `price_upper` (i), `price_lower` (ii), `goods_values` (iii) | frozen; decisions 10, 22 |
| prop:three | proposition | `three_scenarios` | frozen; decisions 11, 23 |
| thm:main | theorem | `lower_source` ((i) and the first claim of (iii)), `exact_upper` ((ii) and the second claim of (iii)) | frozen; decisions 28, 29 |
| thm:pointwise | theorem | `value_pointwise` | frozen; decisions 28, 29 |
| thm:almost | theorem | `value_almost` | frozen; decisions 28, 29 |
| lem:risk | lemma | `bad_events` (all the claims but the last), `ptc_consistent` (the last claim) | frozen; decision 30 |
| lem:run | lemma | `one_plan` | frozen; decisions 28, 31 |
| lem:tolerance | lemma | `one_tolerance` | frozen; decisions 28, 31 |
| lem:cont | proved | `Incognita.P018.mean_tv_kl` | in `Incognita/P018/ModelContinuity.lean`, as in the paper: LMLExplore's bound of a difference of integrals by the total variation, and its Pinsker inequality |
| lem:cont | proved | `Incognita.P018.model_continuous` | in `Incognita/P018/ModelContinuity.lean`, as in the paper; near `θ ∈ Θ_1` its best arm stays the only optimal arm (`Incognita.P018.eventually_forall_mean_lt`) |
| lem:value | proved | `Incognita.P018.information_ge` | (a), in `Incognita/P018/Value.lean`, as in the paper |
| lem:value | proved | `Incognita.P018.value_attained` | (b), in `Incognita/P018/Value.lean`, as in the paper; the minimiser is in a box that depends neither on `𝒟` nor on `c` (`Incognita.P018.exists_mem_box_programme_eq`) |
| lem:value | proved | `Incognita.P018.value_convex` | (c), in `Incognita/P018/Value.lean`. The sublevel sets in `c` are projections of closed sets along the compact box, in place of subsequences (for convenience) |
| lem:value | proved | `Incognita.P018.value_continuous` | (d), in `Incognita/P018/ValueContinuity.lean`. The margin of `x + ε` is that of the paper; the information is jointly lower semicontinuous in `(θ, c, ϑ)`, products `∞ · 0` included, and the compact set `𝒟` replaces the subsequences (for convenience). The common step with `lem:usc` is `Incognita.P018.eventually_programme_lt` |
| lem:usc | proved | `Incognita.P018.value_semicontinuous` | in `Incognita/P018/ValueContinuity.lean`, from `Incognita.P018.eventually_programme_lt`. That `c` is finite and `g ≤ 1` is not used |
| lem:regular | proved | `Incognita.P018.regular_of_dense` | in `Incognita/P018/ValueContinuity.lean`, as in the paper |
| cor:product | proved | `Incognita.P018.product_value` | in `Incognita/P018/ProductValue.lean`, as in the paper (`Incognita.P018.forall_alternatives_iff_of_product`). Compactness and `K ≥ 2` are not used |
| lem:change | proved | `Incognita.P018.change_of_measure` | in `Incognita/P018/ChangeOfMeasure.lean`, on the stacks: every arm may change its law (`Incognita.P018.infinitePi_stackHist_change_all`), where [INC-P016] changes one arm. That `θ ∈ Θ_1` and `T ≥ 1` is not used |
| lem:exchange | proved | `Incognita.P018.exchange_prior` | (a), in `Incognita/P018/Exchange.lean`, as in the paper; the bound at one horizon is `Incognita.P018.measure_exchange_le` |
| lem:exchange | proved | `Incognita.P018.exchange_source` | (b), in `Incognita/P018/Exchange.lean`, from (a) with `δ/2` and the law of large numbers of the sources (`Incognita.P018.tendsto_sourcePrior_lt_priorLogRatio`) |
| lem:truncated | proved | `Incognita.P018.lower_truncated` | in `Incognita/P018/LowerSource.lean`, as in the paper: a violated constraint (`Incognita.P018.exists_alternative_lt`), a finite net of the alternatives (`Incognita.P018.exists_finite_net`), a union bound |
| lem:lower | proved | `Incognita.P018.lower_source` | (a) and (b), in `Incognita/P018/LowerSource.lean`. For (b), a compactness argument on `[0, ∞]^𝒥` gives the level `B` (`Incognita.P018.exists_level_value_le`), in place of a distance and the uniform continuity (for convenience) |
| lem:lower-finite | proved | `Incognita.P018.lower_finite` | in `Incognita/P018/LowerFinite.lean`, as in the paper: Step 1 is `Incognita.P018.measure_priorLogRatio_le_le` and `Incognita.P018.realisedValue_le_of_neg_log_le`, the violated constraint of Step 2 is `Incognita.P018.exists_alternative_of_lt_realisedValue`. This is claim (i) of `thm:finite` |
| thm:finite | proved | `Incognita.P018.finite_upper` | (ii), in `Incognita/P018/FiniteUpper.lean`; (i) is `lower_finite`. Step 1 is `Incognita.P018.eventually_exists_finite_plan`, in `Incognita/P018/FinitePlan.lean`: an allocation that nearly attains the realised value replaces a minimiser (for convenience). For Step 3, `v_T ≤ H_θ (log T + ∑_ϑ e^{-λ_T(ϑ)})` (`Incognita.P018.realisedValue_le_mul_add_sum_exp`) and `E_θ[e^{-λ_T(ϑ)}] ≤ 1` replace the second moments (for convenience) |
| lem:agree | proved | `Incognita.P018.values_agree` | in `Incognita/P018/ValuesAgree.lean`, as in the paper, with the same bound of the realised value in place of the second moments (for convenience). The passage from the game to the source data needs that the realised value is measurable (`Incognita.P018.measurable_realisedValue`, in `Incognita/P018/RealisedValue.lean`) |
| lem:laplace | proved | `Incognita.P018.laplace_lower` | (a), in `Incognita/P018/LaplaceLower.lean`, as in the paper: the probability of a sequence under its type and Laplace's rule (LMLExplore's `prod_le_choose_mul_prod_laplacePredictor`) |
| lem:laplace | proved | `Incognita.P018.laplace_exp` | (b), in `Incognita/P018/LaplaceExp.lean`. In place of a change of law, each factor of the evidence is completed by the mass of the cells that the law does not charge, so that its conditional mean is exactly 1 (for convenience) |
| lem:quant | proved | `Incognita.P018.cell_precision` | in `Incognita/P018/CellPrecision.lean`. Step 1 is LML's `klDiv_eq_iSup_map` (`Incognita.P018.klDiv_eq_iSup_cellLaw`); Steps 2 to 5 are increasing covers by open sets and minima on compact sets, in place of subsequences (for convenience). That `K ≥ 2` is not used |
| lem:schedule | proved | `Incognita.P018.slow_schedule` | in `Incognita/P018/SlowSchedule.lean`. Step 1 is `Incognita.P018.eventually_slow_bounds` and, for the good event, `Incognita.P018.measure_compl_goodStacks_le` (the `ℓ¹` deviation of the empirical law on the cells, LMLExplore's `measure_sum_abs_empirical_preimage_sub_ge_le`, and a union bound over the numbers of observations from `n_0` to `m_T`). Step 2 is `Incognita.P018.exists_slow_index`; the values of the factor are `w = q^{1/3}`, in place of `w + w^{-2}` iterated (for convenience) |
| lem:evid | proved | `Incognita.P018.evidence_ge` | in `Incognita/P018/Evidence.lean`, from `lem:laplace` (a) and the properties (S2), (S3) and (S5) of the schedule |
| lem:source | proved | `Incognita.P018.source_prior_evidence` | first claim, in `Incognita/P018/Evidence.lean`, from `lem:laplace` (b) at the sizes of the sources |
| lem:source | proved | `Incognita.P018.source_evidence_ge` | second claim, in `Incognita/P018/Evidence.lean`, from `lem:laplace` (a), as for `lem:evid` |
| lem:ucb | proved | `Incognita.P018.ucb_regret` | in `Incognita/P018/UCBRegret.lean`, from the bound of [INC-P006] on the pulls of UCB1 (`Incognita.P006.isUniformlySuperFastConvergent_ucbAlg`), in place of `cite:ACF02-thm1`; the numbers of pulls are nondecreasing in the number of rounds. That `K ≥ 2` and `n ≥ 1` is not used |
| lem:plan | proved | `Incognita.P018.robust_plan` | in `Incognita/P018/RobustPlan.lean`. The allocation is that of the paper; the factor `w_ε` comes from an increasing cover, by open sets, of the compact set of the triples (sizes, allocation of the box that satisfies the constraints, parameter of `𝒟`), in place of subsequences (for convenience) |
| lem:run | proved | `Incognita.P018.one_plan` | in `Incognita/P018/OnePlan.lean`, as in the paper: Step 1 is `Incognita.P018.ptcEstimate_close`, Steps 2 to 4 are `Incognita.P018.ptcStep_of_close` (one iteration) and `Incognita.P018.exists_ptcState_commit` (the run). That the learner, round by round, plays the loop, so that its regret is at most the cost of the last state, is `Incognita.P018.onlineRegret_ptcHist_le`, in `Incognita/P018/ExplorationRun.lean`; `lem:risk` can use this file too (`Incognita.P018.ptcArm_after_exploration`). Of the prior evidence only (G2) is used |
| lem:tolerance | proved | `Incognita.P018.one_tolerance` | in `Incognita/P018/OneTolerance.lean`, as in the paper, from `lem:plan`, `lem:source` and `lem:run`; that the numbers `n°` suffice is `Incognita.P018.isSufficient_robust_plan` |
| lem:risk | proved | `Incognita.P018.bad_events` | all the claims but the last, in `Incognita/P018/BadEvents.lean`, as in the paper. Step 1 is `Incognita.P018.exists_ptcState_end`, at every point of the space: the number of plans plus the sum of the counts increases at each iteration. Steps 2 and 3 are first proved for fixed prior data, in `Incognita/P018/ExplorationLaw.lean` (`Incognita.P018.mul_measure_wrong_commitment_le`, `Incognita.P018.setLIntegral_fallback_le`). That `g_T ∈ [0, 1]` and (G2) are not used |
| lem:risk | proved | `Incognita.P018.ptc_consistent` | the last claim, in `Incognita/P018/Consistent.lean`, as in the paper. `Incognita.P018.priorGame_planTestCommit` gives the law of the game of the learner on the stacks; `thm:main`(ii) can use it too |
| thm:main | proved | `Incognita.P018.exact_upper` | (ii) and the second claim of (iii), in `Incognita/P018/ExactUpper.lean`, as in the paper. The estimate holds for any bad event of probability at most `(log T)^{-2}` (`Incognita.P018.tendsto_lintegral_posPart`, in `Incognita/P018/BadEventCost.lean`), so that `thm:pointwise` and `thm:almost` can use it. The probability space is that of the good event, the product of the source space and of the stacks (`Incognita.P018.priorGame_sourcePlanTestCommit`, in `Incognita/P018/SourceRun.lean`). With `lower_source`, this is all of the theorem |
| thm:pointwise | proved | `Incognita.P018.value_pointwise` | in `Incognita/P018/ValuePointwise.lean`, directly from `lem:tolerance` with the tolerances `1/(q+1)` and a diagonal argument, in place of `thm:almost` for a point mass (for convenience: for one parameter no measurability in `θ` is needed) |
| cor:noprior | proved | `Incognita.P018.no_prior_data` | in `Incognita/P018/NoPriorData.lean`, as in the paper; the passage from the bounds on `R_T` to its mean is in `Incognita/P018/MeanRegret.lean` |
| cor:budget | proved | `Incognita.P018.source_budget` | in `Incognita/P018/SourceBudget.lean`, as in the paper; Jensen's inequality for the value is `Incognita.P018.closedValue_le_lintegral`, in `Incognita/P018/ValueJensen.lean`. The limit for the sizes `⌊b_j log T⌋` is the lower bound, which applies to these sizes, and the upper bound of `thm:main`(ii) |
| lem:bidding | proved | `Incognita.P018.fractional_bidding` | in `Incognita/P018/FractionalBidding.lean`, with the weights of the paper; the exchange of the sums is Mathlib's Abel inequality (`Incognita.P018.sum_sub_mul_nonneg_of_monotone`). `Incognita.P018.div_le_of_bidding` is the bound for any `ι ≥ 0` with `ι n ≤ γ^n`, which `lem:goods` uses. That `β > 0` is not used |
| lem:goods | proved | `Incognita.P018.goods_values` | in `Incognita/P018/Goods.lean` and `Incognita/P018/PurchaseSet.lean`. Steps 1 and 2 are `Incognita.P018.priceOfGoods_le_succ` and `Incognita.P018.priceOfGoods_le_exp`, where the integral is a finite sum of differences of logarithms (for convenience); Step 3 is `Incognita.P018.le_priceOfGoods_of_bidding` and `Incognita.P018.max_le_priceOfGoods`; Step 4 is `Incognita.P018.exists_pair_purchase`, with `p_j + (1 - s) p_i` in place of the maximum of `z` and `p_j` (for convenience); Step 5 is `Incognita.P018.priceOfGoods_two_le`, as in the paper. This is also claim (iii) of `thm:price` |
| lem:paths | proved | `Incognita.P018.monotone_purchases` | in `Incognita/P018/MonotonePurchases.lean`. For finitely many sets (`Incognita.P018.exists_purchase_path`) the factor is `Γ_d + 1/(n+1)`, since the infimum of `purchasePrice` is not known to be attained; a decreasing sequence of nonempty compact sets of paths gives the factor `Γ_d` and replaces the diagonal subsequence (for convenience). That `d ≥ 1` and that `I` is an interval are not used |
| thm:generic | proved | `Incognita.P018.generic_lower` | in `Incognita/P018/GenericLower.lean`. Step 1 is `Incognita.P018.continuous_meanRegret`: the divergence between the laws of two games is at most that of the prior data plus `T ∑_k κ_k` (`Incognita.P018.klDiv_priorGame_le`), and Pinsker's inequality replaces the total variation of a product (for convenience). Step 2 is `Incognita.P018.value_le_liminf_meanRegret`. In Step 3 the strict inequality `V_θ(c) > a` makes the term `1/i` unnecessary (for convenience) |
| thm:almost | proved | `Incognita.P018.value_almost` | in `Incognita/P018/ValueAlmost.lean`, as in the paper. The bad event is a union over the sizes and over the orders of the arms, since the tolerances do not depend on the order. Step 1 is `Incognita.P018.exists_forall_measure_badRun_le`, Step 2 is `Incognita.P018.measurable_runLaw_section` (the whole stacks, through TauCeti's `measurable_infinitePi`, in place of the finite family) and `Incognita.P018.measurableSet_goodRun` |
| prop:frontier | proved | `Incognita.P018.no_uniform_learner` | in `Incognita/P018/NoUniformLearner.lean`. Steps 1 and 2 are `Incognita.P018.exists_frontier_model`: as in the paper, except that the sequence `q` of rational numbers may repeat its values (it only has to have every `s` as a cluster point) and that `t_i` is any sequence decreasing to `0` in place of `1/i` (for convenience). The formulas for `V_{θ_s}` and `V̄_{θ_s}` are replaced by the two bounds that the proof uses (`Incognita.P018.ofReal_gap_div_le_programme`, `Incognita.P018.programme_le_ofReal_gap_div`). Step 4 is `Incognita.P018.closedValue_le_valueEnvelope_of_tendsto`, then `thm:generic`; Steps 3 and 5 are `thm:pointwise` and `thm:almost`, through `Incognita.P018.tendsto_meanRegret_div_of_value_eq_zero` |
| prop:shift | proved | `Incognita.P018.shift_regular` | first claim and (i), in `Incognita/P018/ShiftRegular.lean`, as in the paper: the density condition of `lem:regular` is checked along a segment that starts at the closed alternative (`Incognita.P018.mem_closure_of_segment`). That `b̄ > 0` is not used |
| prop:shift | proved | `Incognita.P018.shift_value` | (ii)-(iv), in `Incognita/P018/ShiftValue.lean`, as in the paper. The programme with one lower bound for each coordinate, and with one linear constraint, are `Incognita.P018.programme_eq_sum_of_forall_iff` and `Incognita.P018.programme_eq_iInf_of_forall_iff`. That `b̄ > 0` and `b < b̄` are not used |
| lem:cost | proved | `Incognita.P018.close_estimate` | in `Incognita/P018/CloseEstimate.lean`, as in the paper: the robust plan of `lem:plan` with a small addition (`Incognita.P018.eventually_exists_sufficientPurchase`). (b) is `Incognita.P018.abs_missingEvidence_sub_le`, and Step 2 of (c) is `Incognita.P018.missingEvidence_le_max_add`. That `Θ` is not empty is not used, since `θ` is given |
| lem:explore | proved | `Incognita.P018.short_explorations` | in `Incognita/P018/ShortExplorations.lean`, as in the paper. The points of def:apaths exist (`Incognita.P018.exists_isEpochPath`, from `lem:paths`), and the paths are nondecreasing (`Incognita.P018.epochPath_mono`). The bound of the exploration is `Incognita.P018.card_aptExploration_le`. The paper uses without comment that the estimate of an epoch is the same in all the later histories: this is `Incognita.P018.aptEstimate_aptHist_eq`, since the step (E1) ends in its epoch (`Incognita.P018.exists_estimateTime`). That the divergences are continuous is not used |
| lem:purchases | proved | `Incognita.P018.sufficient_purchases` | in `Incognita/P018/SufficientPurchases.lean` and `Incognita/P018/SafeEstimates.lean`, as in the paper. The weight of the old estimates is `Incognita.P018.eventually_one_sub_sum_epochWeight_le`; the paths of the recent ones, from `lem:cost`, are `Incognita.P018.exists_recent_paths`; the test is `Incognita.P018.exists_test_fails_of_playsUCB` and `Incognita.P018.logEpoch_le_totalEvidence`. That the sizes are size rules is not used |
| lem:epochs | proved | `Incognita.P018.late_explorations` | in `Incognita/P018/LateExplorations.lean` and `Incognita/P018/EpochRun.lean`, as in the paper. The paper uses without comment that an epoch is its exploration followed by one phase, a commitment or UCB1, until its end: this is `Incognita.P018.exists_epoch_end`. Steps 1 and 2 are `Incognita.P018.lintegral_epochRegret_le`, for fixed source data, with the facts on a stopped exploration that `lem:risk` uses too (`Incognita.P018.onlineRegret_restart_ucb`, `Incognita.P018.setLIntegral_exp_laplaceEvidence_le`, `Incognita.P018.setLIntegral_shift_eq`). The number of epochs is `Incognita.P018.cast_le_two_mul_log_logEpoch_sq`: `u ≤ 2 (log L_u)²`, from `w_u ≤ log L_u`, in place of `C L^{1/8} log L` (for convenience). Claim (a) is `Incognita.P018.anytimePlanTestCommit_consistent`, and Step 3 is `Incognita.P018.measure_exists_not_good_le`. That the divergences are continuous and that `θ ∈ Θ_1` are not used |
| thm:price | proved | `Incognita.P018.price_upper` | (i), in `Incognita/P018/PriceUpper.lean`, as in the paper, for `Anytime Plan-Test-Commit` with a slow schedule. Step 1 is `Incognita.P018.onlineCount_lt_of_mem_aptExploration` (an arm is pulled in an exploration below its goals only), `Incognita.P018.exists_runTarget_le_add` (the targets hardly decrease) and `Incognita.P018.aptLateRegret_le_sum`; Step 2 is `Incognita.P018.eventually_aptLateRegret_le`. The value at the sizes `N'(T)/L` is compared with that at `c_T` by the convexity of the closed value (`Incognita.P018.closedValue_mul_le`), in place of its uniform continuity (for convenience) |
| thm:price | proved | `Incognita.P018.price_lower` | (ii), in `Incognita/P018/PriceModel.lean` (the constraints, the model and its values) and `Incognita/P018/PriceLower.lean` (the rest), with the decomposition of the paper. Step 3 is `Incognita.P018.exists_lt_purchasePrice` and `Incognita.P018.exists_finset_mem_purchaseSet_iff` (the constraints of `P_i`, from the Minkowski-Weyl theorem of Tau Ceti), Step 4 is `Incognita.P018.exists_bernoulliSourceModel`, Step 5 is `Incognita.P018.log_floor_exp_mem`, Step 6 is `Incognita.P018.one_le_information_mul` and `Incognita.P018.le_sum_of_one_le_information`, and Steps 7 and 8 are `Incognita.P018.integral_onlineCount_mono`, `Incognita.P018.eventually_le_integral_evidence` and `Incognita.P018.purchasePrice_le_of_monotone`. Differences, for convenience: the horizons are `⌊exp(s_{i+1} A^r)⌋` and the sizes powers of an integer `A`, so that the upper bound of the values is exact; one large `r` replaces the limits along a subsequence, with purchases that suffice up to a factor `1 - ε` |
| prop:three | proved | `Incognita.P018.three_scenarios` | in `Incognita/P018/ThreeScenarios.lean`. (eq:numbers) is `Incognita.P018.threeScenario_divergences`, Step 1 is `Incognita.P018.value_threeScenario_le`, Step 2 is `Incognita.P018.eventually_le_integral_evidence_of_le_mul` (the lemma of `thm:price`(ii), now for sizes at most `A log T`), and Steps 3 to 5 are `Incognita.P018.three_scenarios_arith`. Differences, for convenience: the constraints are linear, so the proof is on the mean numbers of pulls and the truncated variable `z` is not needed; the values at `T_i` and `T_i²` are only bounded from above, by `ϱ_2` and `Δ_3/(2 κ_{3,2})`, so their continuity is not used. That the sizes are `0` before `T_1` is not used |
| prop:literal | proved | `Incognita.P018.literal_failure` | in `Incognita/P018/PoleLaws.lean` (the source laws) and `Incognita/P018/LiteralFailure.lean` (the rest), with the decomposition of the paper and another model, for convenience. The parameters are `[0, 1] ∪ {2} ⊂ ℝ`, with `θ = 2`, and the source law of every parameter `t`, `θ` included, has a density proportional to `|x - t|^{-1/8}` on `[0, 1]` (the paper: uniform under `θ`, and `1/2 + 1/(2 A_u |x - u|^{1/2})` under `ϑ_u`). These laws are exponential tilts of the uniform law, so Step 2 is the general `InformationTheory.continuous_klDiv_tilted` (in `Incognita/ForMathlib/InformationTheory/KullbackLeibler/TiltedContinuity.lean`), by Vitali's theorem with second moments; `Incognita.P018.exists_pole_laws` gives all the properties of the laws that are used. The arms are those of the paper: `Incognita.P018.exists_literal_model` (Steps 1 and 3). `V_θ(c) < V_θ(0)` is `Incognita.P018.value_lt_value_zero`, without the formula of the value. In Step 5 the alternative `u = X'_{1,1}` itself has `λ_T = -∞`, so the limit `u → X'_{1,1}` is not needed (`Incognita.P018.realisedValue_eq_top`). Step 4 is `Incognita.P018.tendsto_lintegral_abs_ceil` |
| prop:fixed | proved | `Incognita.P018.fixed_parameters` | in `Incognita/P018/BernoulliEvidence.lean` (the evidence), `Incognita/P018/FixedPlan.lean` (Steps 2 and 3) and `Incognita/P018/FixedParameters.lean` (the rest), with the decomposition of the paper. (eq:fixed-evidence) is `Incognita.P018.exists_bernoulli_evidence` with `Incognita.P018.sub_le_laplaceEvidence_of_ratio` (an arm) and `Incognita.P018.le_sourceEvidence_of_ratio` (the source data), Step 2 is `Incognita.P018.target_ptcEstimate_eq`, (eq:fixed-plan) is `Incognita.P018.one_add_le_fixed_plan` with `Incognita.P018.isSufficient_robust_plan`, Step 4 is `Incognita.P018.eventually_fixed_run`, and Step 5 is `Incognita.P018.limsup_fixed_le`. The run is that of `lem:run` with exact estimates: its lemmas now ask that `n°` suffices at the level `(1 + ξ_T) log T + K η m_T` (`Incognita.P018.exists_ptcState_commit_of_level`), since `(1 + 2ξ_T) log T` would double the excess. Differences, for convenience: the good event has a small constant radius `r₁`, in place of `(log T)^{-1/8}`, and starts at `⌈√n₀⌉` observations, in place of `n₀`; the log-likelihood ratios of fewer observations are at least `-2C⌈√n₀⌉ = o(n₀)`, so Ville's inequality is not needed |
| thm:finite | theorem | `lower_finite` (i), `finite_upper` (ii) | frozen; decisions 28, 32 |
| prop:literal | proposition | `literal_failure` | frozen; decisions 5, 33 |
| prop:fixed | proposition | `fixed_parameters` | frozen; decision 34 |
| cor:noprior | corollary | `no_prior_data` | frozen; decision 35 |
| cor:budget | corollary | `source_budget` | frozen; decision 35 |
| lem:explore | lemma | `short_explorations` | frozen; decisions 36, 39 |
| lem:epochs | lemma | `late_explorations` | frozen; decision 42 |
| lem:cost | lemma | `close_estimate` | frozen; decisions 37, 41, 43 |
| lem:purchases | lemma | `sufficient_purchases` | frozen; decisions 41, 43 |
| thm:main | theorem | `expected_regret` | frozen: the paragraph "In expectation" after the theorem (SC1); decision 44 |
| thm:almost | theorem | `value_countable` | frozen: the sentence on a countable `Θ_1` after the theorem (SC2); decision 45 |
| lem:goods | lemma | `pair_price` | frozen: Step 4 of the proof, for two points, and the sentence on pairs of `oq:arms` (SC3); decision 46 |
| thm:main | proved | `Incognita.P018.expected_regret` | the paragraph "In expectation", in `Incognita/P018/ExpectedRegret.lean`. The first two claims are `Incognita.TransferBandits.Relations.zero_le_liminf_integral_regret_sub_value` and `Incognita.TransferBandits.Relations.tendsto_integral_regret_sub_value`, as in the paper. The third is Jensen's inequality for mean sizes that may be infinite, `Incognita.P018.closedValue_lintegral_le`, in `Incognita/P018/ValueJensen.lean`: the sizes are truncated at `n`, and `n → ∞` |
| thm:almost | proved | `Incognita.P018.value_countable` | the sentence on a countable `Θ_1`, in `Incognita/P018/ValueAlmost.lean`, as in the paper: `value_almost` for a finite measure with a positive mass at each point |
| lem:goods | proved | `Incognita.P018.pair_price` | Step 4 for two points, in `Incognita/P018/Goods.lean`, from `Incognita.P018.exists_pair_purchase` |

### Checks of the definitions

They are in the files of the definitions.

| Definition | Checks |
|---|---|
| `StructuredModel` | witness `threeScenarioModel`; `commonShiftModel_target_mean`, `commonShiftModel_source_mean` (the laws have the means of the paper) |
| `StructuredModel.uniqueOptimal` | witness `zero_mem_uniqueOptimal_threeScenarioModel`; `gap_threeScenarioModel` |
| `StructuredModel.value` | `StructuredModel.value_eq_gravesLai`: without sources, at `θ ∈ Θ_1`, it is the Graves–Lai constant of P007 |
| `StructuredModel.programme` | `ofReal_allocationCost` (its cost, that of P012, in `ℝ≥0∞`); `StructuredModel.programme_empty`, `programme_mono`, `programme_antitone` |
| `StructuredModel.toleranceValue` | `toleranceValue_zero` (at `g = 0` it is `V̄_θ`), `toleranceValue_le_value` |
| `StructuredModel.valueEnvelope` | `valueEnvelope_eq_limsup` (an upper limit along `Θ_1`), `value_le_valueEnvelope` |
| `StructuredModel.IsConsistentLearner` | `isConsistentLearner_sourcePrior_iff`: for source data it is P016's class `IsConsistentUnder` on the pairs `(ν_θ, ν'_θ)` |
| `StructuredModel.realisedValue` | `realisedValue_zero`: for `λ_T = 0` and `T ≥ 2` it is `V_θ(0) log T` |
| `onlineRegret` | `onlineRegret_eq_sum_gap`, `integral_onlineRegret` |
| `dyadicCell` | `dyadicCell_eq_iff`, `dyadicCell_zero`: the cells are the intervals of the paper; `coe_dyadicCell_eq_sub_cellIdx`: they are TauCeti's cells `unitInterval.cellIdx`, reflected by `x ↦ 1 - x` |
| `cellFreq` | `measureReal_empiricalFiniteMeasure_dyadicCell`: the masses of TauCeti's empirical law `empiricalFiniteMeasure` of the cells |
| `laplaceEvidence` | `laplaceEvidence_eq_coe` (the formula of the paper), `laplaceEvidence_eq_log_predictorLikelihoodRatio` (the logarithm of LMLExplore's likelihood ratio), `laplaceEvidence_eq_top`, `laplaceEvidence_ne_bot` |
| `IsPriorEvidence` | witness `isPriorEvidence_zero` |
| `mixtureEvidence` | witness `isPriorEvidence_mixtureEvidence`: it is a prior evidence, for all prior data |
| `Schedule` | witness `Schedule.constant` |
| `StructuredModel.IsSlowSchedule` | `IsSlowSchedule.maxPulls_eq` (the consequence stated in (S1)); witnesses `Incognita.P018.exists_isSlowSchedule_unit` (every model with one parameter, two arms and one source), `Incognita.P018.exists_isSlowSchedule_pointModel`, `Incognita.P018.exists_isSlowSchedule_subsingleton` (any sources) |
| `StructuredModel.planTestCommit` | `measurable_ptcArm`: with a prior evidence, the choices are measurable (the remark after alg:ptc), so that `PriorDataAlgorithm.ofArms` never returns its fixed arm; `planTestCommit_policy`: the learner pulls `ptcArm`; `priorStackHist_ptcArm`: the link with P016's stack model |
| `StructuredModel.ptcState` | `ptcCommits_of_subsingleton`: with one parameter the learner commits to an optimal arm at the first test; `ptcStep_congr`: an iteration reads the first `n_k` rewards of each arm, through their cells |
| `StructuredModel.ptcPlans` | `forall_plans_iff`: the real plans can be replaced by rational ones |
| `Schedule.logEpoch`, `Schedule.epochEnd`, `Schedule.epochOf` | `Schedule.epochOf_eq_iff`: the round `n` is in the epoch `u ≥ 1` if and only if `e^{L_{u-1}} < n + 1 ≤ e^{L_u}`; `Schedule.epochEnd_zero`: the epoch `0` is the first `T_0` rounds; `Schedule.logEpoch_mono`, `Schedule.one_le_logEpoch` |
| `Schedule.epochWeight` | `Schedule.sum_epochWeight`: the weights sum to `1 - ∏ (1 - α_v)` |
| `goalTime` | `goalTime_eq_sInf`: it is the least `t ≥ t₀` at which every arm `k` has at least `g k` pulls, and `0` if there is none |
| `StructuredModel.anytimePlanTestCommit` | `measurable_aptArm`: the choices are measurable (the remark after def:apt), so that `PriorDataAlgorithm.ofArms` never returns its fixed arm; `anytimePlanTestCommit_policy`: the learner pulls `aptArm` |
| `StructuredModel.aptPhase` | `aptPhase_congr`: the phase reads the arms pulled, the sizes, and the rewards and the samples through their cells |
| `StructuredModel.PlaysUCB`, `StructuredModel.IsSafeEpoch` | `Incognita.P018.not_playsUCB_unitModel`: with one parameter and the radius `2`, UCB1 is never played; `Incognita.P018.isSafeEpoch_unitModel`: every epoch is safe |
| `purchasePrice`, `priceOfGoods` | `purchasePrice_of_monotone`, `priceOfGoods_one` (`Γ_1 = 1`), `one_le_priceOfGoods` |

In the catalogue entries, `non_vacuity` lists the witnesses of the frozen statements that use the
definition, directly or through another definition.

Most witnesses use one model, `pairModel`: two arms and two sources, `θ ∈ {0, 1}²`, the arm `false` and its
source of law `Ber(1/4 + θ_false/2)`, the arm `true` and its source of law `Ber(1/2)`. Its parameter
`(0, 0)` has an alternative, so the constraints are not empty. The learner is P016's KL-UCB. For the common
shift, `μ = (1/4, 1/2)`, `b = 0`, `μ̲ = 1/8` and `b̄ = 1`.

The witnesses that need a slow schedule use models with one parameter, two arms and one source: `pointModel`,
whose laws are the Dirac mass at `0`, and, where `Θ_1` must not be empty, `unitModel`, whose arms have the
laws `Ber(1/4)` and `Ber(1/2)`; its parameter is regular. The radius `ρ_T = 2` makes the good event sure, and
`w_T = (log log log T)^{1/3}` with cells of level 1 is a slow schedule
(`exists_isSlowSchedule_unit`); two logarithms would not be enough, since (S6) lets `log log T`
double. In these models no parameter is an alternative. This only shows that the hypotheses are compatible: the existence for every model is Lemma
`lem:schedule`. For the statements on all the consistent learners, the witness is that such a learner
exists, for every model and any prior data: KL-UCB, which ignores them (`isConsistentLearner_klucb`).
For `goods_values`, `price_lower`, `no_uniform_learner` and `literal_failure` the hypotheses are nearly empty,
and so are the witnesses. The witness of `fixed_parameters` is `pairModel` at `(0, 0)`, which has an
alternative: `κ₀ > 0` since `Θ` is finite, and a large `w` satisfies the two conditions of claim (ii).
The four statements on the anytime learner use `unitModel` and the slow schedule of radius `2`: every epoch is
safe, the estimate exists and the test succeeds, so UCB1 is never played, which is the hypothesis of
`late_explorations`(b). For `close_estimate`, `θ' = θ` and `v = u`.

The witnesses of `expected_regret` and `value_countable` are `pairModel` at `(0, 0)`, which has an alternative, with
one sample of each source; its slow schedule is that of `slow_schedule`, now proved. That of `pair_price` is the pair
`(1, 0)`, `(0, 2)`, the worst one according to the paper.

## Modelling decisions

1. **Parameters, arms, sources.** `Θ`, `α` (the arms, the paper's `[K]`) and `ι` (the sources, `𝒥`) are
   types. That `Θ` is a nonempty compact metric space, that `α` and `ι` are finite and that `K ≥ 2` are
   hypotheses of the statements. `ι` may be empty. The first optimal arm `k⋆` is LML's `bestArm`; for
   `θ ∈ Θ_1` it is the only arm of gap 0. Assumption `ass:model` asks that the divergences are
   finite and continuous, in `ℝ≥0∞`.
2. **Programme.** The divergences are Mathlib's `klDiv`, in `ℝ≥0∞`, and the programme is an infimum in
   `ℝ≥0∞`, with `0 · ∞ = 0` and `inf ∅ = ∞`: these are the conventions of the paper. The variables `x_k`
   are finite (`ℝ≥0`). They are indexed by all the arms, and the coordinate `k⋆` never matters: the
   information leaves it out, and its cost is `0`. The cost is P012's `allocationCost`, a sum over all the
   arms, in which the gap of `k⋆` is `0`.
3. **Tolerance and envelope.** The two cases of `𝓑^g_k` are one conjunction, and `suboptimalBy_zero` and
   `suboptimalBy_of_pos` give the paper's cases. The envelope is the inf-sup of the paper. "Meagre in
   `Θ_1`" is Mathlib's `IsMeagre` for a set of the subtype `Θ_1`.
4. **Game.** The game is P016's `priorGame`: the space of the prior data may depend on the horizon, and the
   external randomisation is in the kernels of the learner. A learner is a sequence indexed by `T`, and an
   anytime learner is a constant sequence. Consistency is about the regret, as in the paper; for source
   data it is equivalent to P016's class, which is about the numbers of pulls.
5. **Realised value.** The function `λ_T` is an argument of `realisedValue`. In Theorem `thm:finite` it is
   P016's `priorLogRatio (P T θ) (P T ϑ) z`. Proposition `prop:literal` chooses particular versions of the
   densities, which `priorLogRatio` cannot express.
6. **Cells and evidence.** The cells are indexed from 0 by `Fin (2^h)`, and the observations from 0. The map
   `dyadicCell h` is defined on `ℝ`; points outside `[0, 1]` go to the first or last cell. TauCeti
   has the dyadic cells of `[0, 1]` (`unitInterval.cellIdx (2^h)`), closed on the left; the cells of
   `def:cells` are closed on the right, so `dyadicCell` is a separate definition, and
   `coe_dyadicCell_eq_sub_cellIdx` gives the relation. Through it, step 1 of the proof of Lemma `lem:quant`
   can use TauCeti's `iSup_dyadicFiltration` and `tendsto_ae_condExp_dyadicFiltration`. The evidence
   is in `EReal` and is never `⊥`. Laplace's rule is LMLExplore's `laplacePredictor`, and the evidence is
   the logarithm of `predictorLikelihoodRatio` when the law charges the cells observed. Otherwise this
   real ratio is `0` (`x / 0 = 0`), where the evidence of the paper is `∞`: hence `EReal`. Lemma
   `lem:laplace` can use `supermartingale_predictorLikelihoodRatio` and
   `exp_mul_toReal_klDiv_le_mul_predictorLikelihoodRatio_laplacePredictor`.
7. **Prior evidence.** `IsPriorEvidence` is about one horizon; the statements ask for it at every `T ≥ T_0`.
   In (G3), "a variable with countably many values" is a measurable map to `ℕ`.
8. **Schedules.** The horizon `T` of a schedule is a real number, as in the paper, because the epochs of the
   anytime learner use `T = e^{L_u}`. The functions are total and constrained for `T ≥ T_0` only.
9. **Good event and slow schedules.** `goodStacks` is the condition on the stacks of one family of laws. The
   event `Ω_T` is this condition for the arms and for the sources; for other prior data only the arms are
   kept. (S4) is about the event with both, under the product of the law of the source space and of the law
   of the stacks of the arms. `IsCellPrecision` is shared by Lemma `lem:quant` and (S2).
10. **Price of goods.** `purchasePrice` and `priceOfGoods` are in `ℝ≥0∞`. The paper says that the least `β`
    exists, by compactness; the definition is the infimum and claims nothing. `Γ_{K-1}` is
    `priceOfGoods (Fintype.card α - 1)`.
11. **Examples.** Real means are projected on `[0, 1]`; the lemmas on the means show that the projection does
    nothing. In the three-scenario model the parameters `θ, ϑ_1, ϑ_2` and the arms `1, 2, 3` are `0, 1, 2`.
    In the common-shift model the set `𝒥 ⊂ [K]` is a `Set α`, and the sources are its elements.
12. **Total variation.** Mathlib's `tvDist P Q` is the total mass of `|P - Q|`, twice the paper's distance:
    the inequalities are written with `tvDist / 2`.
13. **Densities.** `λ_T(ϑ)` is P016's `priorLogRatio (P θ) (P ϑ)`, in `EReal`, `⊤` on the singular part. It is
    one version of the density; another one changes the events of these lemmas on a `ℙ_θ`-null set only.
    The change of measure is on the space of the stacks, as in P016's statement of the same name; the
    online randomisation is there explicit, and the learner is given by its choice functions.
14. **Regret against value.** The regret is real and the value is in `[0, ∞]`. The value is at most `H_θ`, by
    `lem:value`(b), so the lower bounds for source data use its `toReal`. The realised value may be `∞` on
    a null set, so `lower_finite` compares in `[0, ∞]`, with `ε log T` on the side of the regret, and
    `values_agree` writes `|a - b|` as `(a - b) + (b - a)` with the truncated subtraction. A probability
    that tends to `0` is a limit in `[0, ∞]` along the integers `T`.
15. **Quotients in `[0, ∞]`.** In `cor:product` and `prop:shift` the divergences in the denominators are
    positive and finite, so the quotients are those of the reals, and `sup ∅ = 0` is that of `[0, ∞]`.
16. **UCB1.** It is P006's `ucbAlg e`, where `e` is the order of the arms. The constant is chosen before
    `e`, `T` and `n`. The lemma does not use `ass:model`, so the statement does not assume it.
17. **Laplace evidence.** In (a), `p̂` is TauCeti's `empiricalFiniteMeasure` of the cells observed, and the
    inequality is in `EReal`. In (b), "all independent" is: the `ζ_{l,i}` are independent, and `ϖ` is
    independent of their family. `𝓕_n` is the σ-field generated by the map
    `ω ↦ (ϖ, (ζ_{l,i})_{l, i < n_l})`. The measurability of `E` and of `τ` on `E` follows from the hypothesis
    on `𝓕_n`, and is not assumed.
18. **On the good event.** "On `Ω_T`" is: at every point of the space whose stacks are in `goodStacks`, and
    not almost surely. The stacks are real numbers, with no hypothesis that they are in `[0, 1]`, since
    `goodStacks` and the evidence only read their cells. In `source_evidence_ge` the sizes are any function
    of the source space, which is "for arbitrary sizes".
19. **Bidding and purchases.** Goods, stages and exponents are indexed from 0 by `Fin d`, so `π_a` is
    `γ ^ (a + 1)`. The minima are written as infima; the statements do not claim that they are attained.
    In `monotone_purchases` the interval `I` is an order-connected set of integers.
20. **Upper limits.** The upper limits of a ratio `E_θ[R_T]/log T` are in `[0, ∞]`: a consistent learner may
    have an unbounded ratio, and a real `limsup` would then be a junk value.
21. **Frontier.** The model is `∃`, with the arms `Bool` and no source (`Empty`). The open subset
    `{θ_s}` is the range of an open embedding of `[0, 1]` in `Θ`, with values in `Θ_1`, which is open. "Every
    set `𝓜` as in (ii)" is: every meagre set outside which the two inequalities of (ii) hold for the
    learner of (iii).
22. **Unknown horizon.** In (i) the learner is chosen before the size rules and `θ`; the positive part is
    the truncated subtraction, and the mean a lower integral. In (ii) the source is `Unit`, the model is a
    `bernoulliSourceModel` on a finite `Θ`, and the paper's `σ` is `s`. The upper limit over the horizons
    with `V_θ(c_T) ≥ s` is along `atTop ⊓ 𝓟 {T | s ≤ v T}`. It supposes that there are infinitely many
    such horizons, which the paper leaves implicit; the statement claims it. The model does satisfy
    `ass:model`, which holds in the whole paper, and the statement claims it too.
23. **Three scenarios.** `ϱ_2` and `ϱ_3` are `r 1` and `r 2`. The upper limit is in `EReal`, since the
    difference may be negative or unbounded. The learner is consistent for the sizes of the proposition.
24. **Robust plan.** The constraint is written with `information`, at the sizes `min (c j) w`, plus the term
    of `k⋆`. The variables are indexed by all the arms, as in decision 2, and only those of the arms
    `k ≠ k⋆` are bounded by `X_ε`.

25. **Plan-Test-Commit on stacks.** The loop is a function of the stacks of the arms, of the horizon, of the
    tolerance and of the value `γ` of the prior evidence: `ptcState … X i` is the state (counts, `r`, plan with
    its arm, phase) at the start of the iteration `i`. After the end of the exploration the state is
    constant. The test, the plan and the pulls of one iteration are those of alg:ptc. The first
    optimal arm is the first maximiser of the means in the order `e : Fin K ≃ α` of the arms, which is also
    the order of UCB1.
26. **The learner round by round.** At each round the learner recomputes the states from the rewards that it
    has observed, finds the first iteration whose pulls are not all made, and pulls an arm with the most
    pulls left: the paper does not fix the order of the pulls inside an iteration, and the regret of the
    exploration does not depend on it. "Forget all the observations" is: UCB1 reads only the part of the
    history that follows the exploration.
27. **Fixed rules and measurability.** "By a fixed rule" is `Classical.epsilon`, a choice that depends only on the
    set of the admissible estimates, or plans. The infimum of the costs of the real plans is written as a
    bound against each of them. A learner is a family of kernels, so its choices must be measurable:
    `PriorDataAlgorithm.ofArms` returns a fixed arm where they are not, and `measurable_ptcArm` proves that
    they are, for every prior evidence. This uses (G3), as in the paper: for a finite `Θ` the sets of
    estimates and plans take finitely many values, and otherwise everything but UCB1 is a function of a
    countable variable.
28. **Every slow schedule.** The paper fixes the schedule of `lem:schedule`. The statements hold for every slow
    schedule `S`, since the proofs use only that it is slow, and for every order `e` of the arms. When the
    paper says that a horizon or the tolerances depend only on some data, the quantifiers say it: they are
    chosen after `S`, and in `value_almost`, `one_plan` and `one_tolerance` before `e` and the size rule.
29. **Limits in mean.** `E_θ[(R_T/log T - V)_+]` is a lower integral of `ENNReal.ofReal (R_T/log T - V.toReal)`,
    and `E_θ|R_T/log T - V|` one of the absolute value. The value and the closed value are at most `H_θ` by
    `lem:value`(b), so `toReal` is exact.
30. **Bad events.** The probability space of `bad_events` is P016's stack model, with a randomisation of any law,
    which the learner ignores. An event that depends on more than the prior data, such as the condition of
    the good event on the source stacks, is covered by taking a larger variable for the prior data: the
    evidence stays a prior evidence. The constant `C_θ` of `lem:ucb` is any `C` with the property of `ucb_regret`.
31. **The good event for one run.** `one_plan` and `one_tolerance` are claims at every point of the good event, as
    in decision 18. `one_plan` is about any prior data, so its good event is the condition on the arms only
    (`def:good`); this contains the event of the paper for source data.
32. **Finite classes.** The likelihood ratios of `mixtureEvidence` are the exponentials of P016's
    `priorLogRatio`, `∞` on the singular part. The ratio of `ϑ` to itself is `1` at every point, as in the paper;
    the density of Mathlib is `1` almost everywhere only, and (G2) is about every point. That it is a prior
    evidence is a claim of `finite_upper`, and also the lemma `isPriorEvidence_mixtureEvidence`, which makes the
    learner measurable. The realised value may be `∞` on a null set, so the difference is in `[0, ∞]`, as in
    decision 14.
33. **Versions of the densities.** In `literal_failure`, "the version that is continuous on `[0, 1]`" is two
    claims: a family of continuous versions exists, and claim (i) holds for every such family. The function
    `λ_T` is then the sum over the samples of the logarithms, in `[-∞, ∞]`, which is the formula of
    `cite:INC-P016-lem:source-lr`. The model and `θ` are chosen before `c`.
34. **Constant parameters.** The laws are Bernoulli, so the model is a `bernoulliSourceModel`, and `ass:model` is
    not a hypothesis. `κ_∘` is an infimum in `[0, ∞]`, equal to `∞` for the empty set; the set is finite, so
    a nonempty one contains it. The paper's `ρ` is `r`, since `ρ` is the size rule in Lean. The probability of a
    wrong commitment is in the stack model, as in decision 30.
35. **Corollaries.** The limits of `E_θ[R_T]/log T` are in `[0, ∞]`, as in decision 20. In `no_prior_data` the type
    of the sources is empty, so there is one value of the source data. In `source_budget` the mean sizes are
    integrals in `[0, ∞]` over the source space: a size that is not integrable does not satisfy the bound.
    "Attains this value" is the convergence of the ratio to `V_θ(c̄)`; the paper's `c̄` is `b`.
36. **Epochs.** The rounds are numbered from 0, so the epoch `u ≥ 1` is the set of the rounds `n` with
    `⌊e^{L_{u-1}}⌋ ≤ n < ⌊e^{L_u}⌋`, and the first `T_0` rounds are called the epoch 0. The values of the schedule
    in the epoch `u` are those at the real horizon `e^{L_u}` (decision 8). The epoch `u_T` of the paper's round
    `T` is `epochOf (T - 1)`. The statements are about the epochs `u ≥ 1`, those of the paper.
37. **Missing evidence.** It may be negative, so it is a real number, written with the `toReal` of the
    divergences, which are finite by `ass:model`. The purchases are vectors `x : α → ℝ≥0` over all the arms, as in
    decision 2: the coordinate of `k̂` is free, and its cost is `0`.
38. **Paths.** `IsEpochPath` says what `lem:paths` gives for the epochs where `S_{v,u}(θ')` is not empty; these are
    an interval, since the sets do not increase with `u`. A path is one of these families, chosen by
    `Classical.epsilon`, as in decision 27. That one exists is `lem:paths` (`monotone_purchases`), and the definition
    does not claim it. The truncation at `√w_u L_u` is a part of the definition, so the paths are finite.
39. **The anytime learner.** It is a function of the source data and of the history: at each round it recomputes
    the estimates and the targets of the epochs, and then its phase. "Arm 1" is the first arm of the order `e`,
    which is also the order of UCB1. The paper does not fix the order of the pulls inside (E1) and (E3): the learner pulls the first arm with the most pulls left. "UCB1, started without
    memory" reads only the rounds after its start. The estimate and the target of the epoch `u` of a run are
    read in the history until the end of this epoch.
40. **Measurability.** The phase is a function of the sizes, of the arms pulled and of finitely many cells, which take
    countably many values; `measurable_aptArm` proves the remark that follows def:apt. The horizon acts through
    the source data only, so `anytimePlanTestCommit` is one learner, a constant sequence in decision 4.
41. **Good, safe and close.** These are properties of the stacks, as in decision 18, and of the sizes for
    `IsEpochClose`. The number `η_v` is `w_v^{-3}`.
42. **Late explorations.** `aptLateRegret` counts the rounds of the explorations before the horizon `T` only. The
    paper lets the learner play until the end of the epoch `u_T`, which gives a larger `R°_T`: the inequality of
    `late_explorations` is the stronger one, and it implies that of the paper. In (b), the hypothesis on UCB1 is for every
    horizon and at every point, which is what `lem:purchases`(a) gives; `Q_T` is a measurable function of the source
    point and of the stacks of the arms.
43. **Constants.** The numbers `u_ε` and `u'_ε` are functions of `ε`, and they are chosen, like `u_1`, `u_2` and `C`,
    before the sizes, the order of the arms, the horizon and the stacks. The minimum of the cost over
    `S_{v,u}(θ')` is an infimum in `[0, ∞]`.
44. **In expectation** (after `thm:main`). The two means of the difference are integrals in `ℝ`: the regret of `T`
    rounds is at most `T`, and the value is at most `H_θ`. The lower limit is in `EReal`, as in decision 23, since it may be
    `∞`. "More than the bound at the mean size" is a claim of its own, for each `T ≥ 2`: the value at the mean sizes is
    at most the mean of the value. The mean sizes are in `[0, ∞]`; a size rule may have an infinite mean, and the claim
    still holds, by truncation of the sizes and the continuity of the value on `[0, ∞]^𝒥`.
45. **Countable `Θ_1`** (after `thm:almost`). The statement is `value_almost` with "for every `θ ∈ Θ_1`" in place of
    "for `π`-almost every `θ`", and without the measure. Countable means finite or infinite countable.
46. **Two horizons** (`lem:goods`, Step 4). `Γ(p_1, p_2)` is `purchasePrice` of a family of two points. Since it is an infimum
    (decision 10), the path of cost at most `4/3` is claimed too. Step 4 has costs equal to `4/3` times those of the
    points, which `exists_pair_purchase` proves; the sentence of `oq:arms` and SC3 ask only for the inequality.

## Back-translations

The frozen statements, read from Lean alone. In all of them, `M` is a structured model: a type `Θ` of
parameters and, for each `θ`, laws on `[0, 1]` for the arms and for the sources. There are `K ≥ 2` arms and
finitely many sources, possibly none; `Θ` is a compact metric space; and all the divergences
`κ_k(θ, ϑ)`, `κ'_j(θ, ϑ)` are finite and continuous in the pair (except in the two statements on the common
shift, where this is proved). `Θ_1` is the set of the `θ` for which every arm but `k⋆` has a positive gap.
"Consistent" is: for every `ϑ ∈ Θ` and `α > 0`, the mean regret under `ϑ` is `o(T^α)`. "None" means no
difference but those of form, listed in the docstrings and in the decisions above. That `Θ` is nonempty is
never a hypothesis: it follows from `θ ∈ Θ`, and `mean_tv_kl`, `model_continuous`,
`value_semicontinuous`, `cell_precision`, `slow_schedule`, `source_prior_evidence`, `generic_lower` and
`price_upper` hold for an empty `Θ` too.

- `regular_of_dense`: let `θ ∈ Θ_1`. If, for every set `S` of sources, each point of `𝓐̄_θ` with
  `κ'_j(θ, ·) = 0` on `S` is a limit of points of `𝓐_θ` with the same property, then `V_θ(c) = V̄_θ(c)` for
  every `c ∈ [0, ∞]^𝒥`. The same conclusion holds if `𝓐_θ = 𝓐̄_θ`, and if `Θ` is finite. Differences with
  `lem:regular`: none.
- `mean_tv_kl`: for all `θ, ϑ` and `k`, the means of the arm `k` differ by at most half of the total mass of
  `|ν_{θ,k} - ν_{ϑ,k}|`, which is at most `√(κ_k(θ, ϑ)/2)`. Differences with the first sentence of
  `lem:cont`: none.
- `model_continuous`: as `ϑ → θ`, the laws of each arm and of each source under `ϑ` tend in total variation
  to those under `θ`; the mean of each arm and the best mean are continuous in `θ`; for each `k`, the set of
  the `θ` for which `k` has a positive gap is open, and so is `Θ_1`; `1` plus the supremum of all the
  divergences is finite. Differences with the rest of `lem:cont`: the maximum over `Θ × Θ` is a supremum.
- `information_ge`: let `θ ∈ Θ_1` and `ϑ ∈ 𝓐̄_θ`. The sum of `κ_k(θ, ϑ)` over the arms `k ≠ k⋆` is at least twice
  the square of the smallest positive gap under `θ`. Differences with `lem:value`(a): none.
- `value_attained`: let `θ ∈ Θ_1` and `𝒟 ⊆ 𝓐̄_θ`. The function `c ↦ W_θ(𝒟; c)` on `[0, ∞]^𝒥` is nonincreasing
  for the coordinatewise order. For every `c`, `W_θ(𝒟; c) ≤ H_θ`, and some finite `x ≥ 0` satisfies all the
  constraints of `𝒟`, has the cost `W_θ(𝒟; c)`, and has `x_k ≤ H_θ/Δ_min` for `k ≠ k⋆`. Differences with
  `lem:value`(b): none.
- `value_convex`: under the same hypotheses, `W_θ(𝒟; ·)` is convex on `[0, ∞)^𝒥` and lower semicontinuous on
  `[0, ∞]^𝒥`. Differences with `lem:value`(c): none.
- `value_continuous`: if moreover `𝒟` is closed, `W_θ(𝒟; ·)` is continuous on `[0, ∞]^𝒥`. Differences with
  `lem:value`(d): none.
- `value_semicontinuous`: let `c ∈ [0, ∞)^𝒥` and `g ∈ [0, 1]`. On `Θ_1`, the functions `θ ↦ Φ^g_θ(c)` and
  `θ ↦ V̄_θ(c)` are upper semicontinuous, and `V_θ(c) ≤ V^♯_θ(c) ≤ V̄_θ(c)`. Differences with `lem:usc`: none.
- `change_of_measure`: let `θ ∈ Θ_1`, `ϑ ∈ Θ`, `T ≥ 1`. The prior data have the law `P ϑ` under `ϑ`, an
  independent variable has the law `Q`, and the stacks of the arms are independent of them; the arm of
  each round is a measurable function of the prior data, of this variable and of the past. For every
  measurable set `E` of values of (prior data, variable, history of `T` rounds) and every real `z`, the
  probability under `θ` that these data are in `E` and that `λ_T(ϑ)` plus the log-likelihood ratios of the
  rewards received is at most `z` is at most `e^z` times the probability of `E` under `ϑ`. Differences with
  `lem:change`: none.
- `exchange_prior`: let `θ ∈ Θ_1`, `ϑ ∈ 𝓐_θ`, `δ ∈ (0, 1)`, `B > 0`, any prior data and a consistent learner.
  The probability under `θ` that `λ_T(ϑ) + ∑_{k≠k⋆} κ_k(θ, ϑ) N_k(T) ≤ (1 - δ) log T` and that
  `N_k(T) ≤ B log T` for each `k ≠ k⋆` tends to `0`. Differences with `lem:exchange`(a): none.
- `exchange_source`: the same with source data whose sizes are size rules, and a set `S` of sources with
  `κ'_j(θ, ϑ) = 0`: `λ_T(ϑ)` is replaced by `∑_{j∉S} κ'_j(θ, ϑ) N'_j(T)`, and `N'_j(T) ≤ B log T` is added for
  each `j ∉ S`. Differences with `lem:exchange`(b): none.
- `lower_truncated`: let the sizes be size rules, `θ ∈ Θ_1`, `B > 0`, `ε > 0` and a consistent learner. The
  probability under `θ` that `R_T < (V_θ(c) - ε) log T` tends to `0`, where `c_j` is `N'_j(T)/log T` if this
  is at most `B` and `∞` otherwise. Differences with `lem:truncated`: none.
- `lower_source`: let the sizes be size rules, `θ ∈ Θ_1`, `ε > 0` and a consistent learner. For every `B > 0`,
  the probability under `θ` that `R_T < (V_θ(c_T) - ε) log T` and all the ratios `c_{T,j}` are at most `B`
  tends to `0`. If `θ` is regular, the probability of the first event alone tends to `0`. Differences with
  `lem:lower`: none.
- `lower_finite`: let `Θ` be finite, any prior data, `θ ∈ Θ_1`, `ε > 0` and a consistent learner. The
  probability under `θ` that `R_T + ε log T < v_T` tends to `0`, where `v_T` is the least cost of an `x ≥ 0`
  with `∑_{k≠k⋆} x_k κ_k(θ, ϑ) + λ_T(ϑ) ≥ log T` for every `ϑ ∈ 𝓐_θ`. Differences with `lem:lower-finite`:
  none.
- `values_agree`: let `Θ` be finite, source data whose sizes are size rules, and `θ ∈ Θ_1`. The mean under `θ`
  of `|v_T/log T - V_θ(c_T)|` tends to `0`. Differences with `lem:agree`: none.
- `product_value`: let `Θ` be a product over the arms of compact metric spaces, with one source for each arm,
  such that the laws of the arm `k` and of the source `k` are equal under two parameters with the same
  coordinate `k`. For `θ ∈ Θ_1` and `c ∈ [0, ∞)^K`, `V_θ(c)` is the sum over `k ≠ k⋆` of `Δ_k` times the
  supremum of `(1 - c_k κ'_k(θ, ϑ))_+/κ_k(θ, ϑ)` over the `ϑ` with `μ_k(ϑ) > μ⋆(θ)`. Differences with
  `cor:product`: none.
- `shift_regular`: let `μ̲ ∈ (0, 1/2)`, `b̄ > 0` and a set `𝒥` of arms. In the common-shift model all the
  divergences are finite and continuous. If `θ = (μ, b) ∈ Θ_1` has all the `μ_k` and `μ_k + b` in
  `(μ̲, 1 - μ̲)`, `|b| < b̄` and `b - Δ_k ≠ -b̄` for each `k ≠ k⋆`, then `θ` is regular. Differences with
  the first claim and (i) of `prop:shift`: none.
- `shift_value`: for such a `θ`, without the last condition: `V_θ(0) = ∑_{k≠k⋆} Δ_k/kl(μ_k, μ_{k⋆})`; if `𝒥` is
  the set of the arms `k ≠ k⋆`, the value at infinite sizes is the least of the
  `Δ_k/kl(μ_k, μ_k + Δ_min)`, `k ≠ k⋆`, when `b - Δ_min > -b̄`, and `0` when `b - Δ_min < -b̄`; if `𝒥` is the
  set of all the arms, it is `0`. Differences with `prop:shift`(ii)-(iv): none.
- `ucb_regret`: for any structured model (the divergences are arbitrary) and any `θ`, there is a constant `C`
  such that, for every order of the arms and all `T ≥ 3` and `1 ≤ n ≤ T`, the mean regret of UCB1 after `n`
  rounds is at most `C log T`. Differences with `lem:ucb`: none.
- `laplace_lower`: let `h ≥ 1`, `n ≥ 1`, `y_1, …, y_n ∈ [0, 1]` and a law `P` on `[0, 1]`. The Laplace evidence
  of the `y_i` against `P` on the `2^h` cells is at least `n` times the divergence from the law of the
  cells under `P` of their empirical law, minus `2^h log(n + 1)`. Differences with `lem:laplace`(a): none.
- `laplace_exp`: let a finite family of sequences of laws `P_l` on `[0, 1]`, and `ϖ`, all the variables being
  independent; `E` and `τ` such that `E ∩ {τ = n}` depends only on `ϖ` and on the first `n_l` variables of
  each sequence `l`. The mean over `E` of the exponential of the sum over `l` of the evidence of the first
  `min(τ_l, m)` variables against `P_l` is at most `1`. Differences with `lem:laplace`(b): none.
- `cell_precision`: for every `η > 0`, from some level `h_0` on, each level `h` has a `ρ > 0` such that, for
  every arm and every source: a probability vector on the cells within `ρ` of the law of the cells under
  `θ'` has a divergence from that under `ϑ` of at least the true divergence minus `η`; and if the laws of the
  cells under `θ'` and `θ''` are within `2ρ`, the divergences from any `ϑ`, and for the arms the means,
  differ by at most `η`. Differences with `lem:quant`: none.
- `slow_schedule`: every such model has a slow schedule. Differences with `lem:schedule`: none.
- `evidence_ge`: let the schedule be slow, `θ ∈ Θ` and `T ≥ T_0` real. Then
  `w_T^{-3} m_T + 2^{h_T} log(m_T + 1) ≤ 3 log T/w_T²`. If the frequencies of the cells of the stacks of the
  arms are within `ρ_T` of their laws under `θ` for all sizes from `n_0` to `m_T`, then for each arm `k`,
  each `ϑ` and each such size `n`, the evidence of the first `n` rewards against `ϑ` is at least
  `n κ_k(θ, ϑ)` minus the left side above. The same holds for the sources. Differences with `lem:evid`: none.
- `source_prior_evidence`: let the sizes be size rules, any schedule and an integer `T ≥ T_0`. The evidence
  of the source data satisfies (G1), (G2) and (G3). Differences with the first claim of `lem:source`: none.
- `source_evidence_ge`: let the schedule be slow, `θ ∈ Θ` and `s_T = |𝒥| (3 + 2κ̄)/w_T²`. Then `s_T → 0`, and for
  every integer `T ≥ T_0`, any sizes, and any source samples in the good event, the evidence of the source
  data against each `ϑ` is at least `(∑_j min(c_{T,j}, w_T) κ'_j(θ, ϑ)) log T - s_T log T`. Differences with
  the second claim of `lem:source`: none.
- `exact_upper`: let the sizes be size rules, any slow schedule and any order of the arms. `Plan-Test-Commit` with
  the evidence of the source data and the tolerance `0` is consistent. For every `θ ∈ Θ_1` the mean under `θ`
  of `(R_T/log T - V̄_θ(c_T))_+` tends to `0`, and for every regular `θ` so does that of
  `|R_T/log T - V_θ(c_T)|`. Differences with `thm:main`(ii) and the second claim of (iii): none.
- `value_pointwise`: under the same hypotheses, for `θ ∈ Θ_1` there are `g_T ∈ [0, 1]` with `g_T → 0` such that
  the learner with these tolerances is consistent and the mean under `θ` of `(R_T/log T - V_θ(c_T))_+` tends
  to `0`. Differences with `thm:pointwise`: none.
- `value_almost`: let `μ` be a finite Borel measure on `Θ_1` and any slow schedule. There are `g_T ∈ [0, 1]` with
  `g_T → 0` such that, for every order of the arms, the learner with these tolerances is consistent for all
  size rules, and, for all `θ` outside a `μ`-null set and all size rules, the mean under `θ` of
  `(R_T/log T - V_θ(c_T))_+` tends to `0`. Differences with `thm:almost`: none.
- `bad_events`: let any schedule, `T ≥ T_0`, any prior evidence, `θ ∈ Θ`, and `g ∈ [0, 1]` at most each positive
  gap under `θ`. In the stack model under `θ`: almost surely the loop ends, with at most `K m_T` pulls in all;
  the probability that the learner commits to an arm of positive gap is at most `1/T`; and for every
  measurable `F` that contains, up to a null set, the event that the loop ends with UCB1, the mean over `F`
  of `R_T` is at most `(K m_T + C log T) ℙ(F) + 1`, for every `C` such that UCB1 has a mean regret of at most
  `C log T'` after `n ≤ T'` rounds. Differences with the first claims of `lem:risk`: none.
- `ptc_consistent`: let any schedule with `w_T ≤ log T` for large integers `T`, any prior data with a prior evidence
  at each `T ≥ T_0`, and `g_T ∈ [0, 1]` with `g_T → 0`. The learner is consistent. Differences with the last claim
  of `lem:risk`: none.
- `one_plan`: let the schedule be slow and `θ ∈ Θ_1`. There is a `T_1` such that, for every order of the arms,
  `T ≥ T_1`, prior evidence, value of the prior data and `g ∈ [0, 1]`, and for all the stacks of the arms in
  the good event: if integers `n_k` from `n_0` to `m_T` satisfy
  `∑_k n_k κ_k(θ, ϑ) + G(ϑ) ≥ (1 + 2ξ_T) log T` for each `ϑ` where `k⋆` has a positive gap of at least `g`, then
  the learner commits to `k⋆` and `R_T ≤ ∑_k Δ_k n_k + K + 4K w_T^{-3} m_T`. Differences with `lem:run`: none.
- `one_tolerance`: let the schedule be slow, `θ ∈ Θ_1`, `g ∈ [0, 1]` and `ε > 0`. There is a `T_1` such that, for every
  order of the arms, all size rules, `T ≥ T_1` and all the stacks of the sources and of the arms in the good
  event, the learner with the tolerance `g` and the evidence of the source data has
  `R_T ≤ (Φ^g_θ(c_T) + 2ε) log T` and commits to `k⋆`. Differences with `lem:tolerance`: none.
- `finite_upper`: let `Θ` be finite, any slow schedule, any order of the arms and any prior data. For each `T`,
  the logarithm of the mean over `ϑ' ∈ Θ` of the likelihood ratios of `ϑ'` to `ϑ`, that of `ϑ` to itself being
  `1`, satisfies (G1), (G2) and (G3). `Plan-Test-Commit` with this evidence and the tolerance `0` is consistent,
  and for every `θ ∈ Θ_1` the mean under `θ` of `|R_T - v_T|`, divided by `log T`, tends to `0`, where `v_T` is
  the realised value of `lower_finite`. Differences with `thm:finite`(ii): none; (i) is `lower_finite`.
- `literal_failure`: there are a model with two arms and one source, with finite and continuous divergences, and
  a regular `θ`, such that each density of the source law under `θ` with respect to that under `ϑ` has a
  version continuous on `[0, 1]`, and for every `c > 0`, with the sizes `⌈c log T⌉`: for all families of such
  versions and every `T ≥ 2`, almost surely under `θ`, the realised value computed with the sum of their
  logarithms at the samples is `∞`; for every slow schedule and order of the arms, `Plan-Test-Commit` is
  consistent and the mean under `θ` of `|R_T/log T - V_θ(c)|` tends to `0`; and `V_θ(c) < V_θ(0) < ∞`.
  Differences with `prop:literal`: none.
- `fixed_parameters`: let `Θ` be finite, Bernoulli laws with means in `(0, 1)`, size rules, `w ≥ 1` and `r > 0`.
  `Plan-Test-Commit` with cells of level `1`, the factor `w`, the radius `r` and the tolerance `0` is consistent,
  and for `T ≥ T_0` and every `θ` it commits to an arm of positive gap with probability at most `1/T`. Let
  `θ ∈ Θ_1` and let `κ₀` be the infimum of the positive numbers among the `κ_{k⋆}(θ, ϑ)` and `κ'_j(θ, ϑ)`,
  `ϑ ∈ 𝓑_{k⋆}`. If `w κ₀ > 1 + w^{-1/2}` and `w > (1 + w^{-1/2}) H_θ/Δ_min`, the upper limit of the mean under `θ`
  of `(R_T/log T - V_θ(c_T))_+` is at most `V_θ(0)/√w`. Differences with `prop:fixed`: none.
- `no_prior_data`: without sources, let `θ ∈ Θ_1`. For every consistent learner the lower limit of
  `E_θ[R_T]/log T` is at least `V_θ`. For every slow schedule and order of the arms, the upper limit of this
  ratio for `Plan-Test-Commit` is at most `V̄_θ`, and if `θ` is regular the mean under `θ` of
  `|R_T/log T - V_θ|` tends to `0`. Differences with `cor:noprior`: none.
- `source_budget`: let `θ` be regular and `b ∈ [0, ∞)^𝒥`. For all size rules whose mean sizes under `θ` are at most
  `b_j log T` for `T ≥ 2`, and every learner consistent for them, the lower limit of `E_θ[R_T]/log T` is at
  least `V_θ(b)`. For the sizes `⌊b_j log T⌋`, every slow schedule and order of the arms, this ratio tends to
  `V_θ(b)` for `Plan-Test-Commit`. Differences with `cor:budget`: none.
- `robust_plan`: let `θ ∈ Θ_1` and a closed set `𝒟` in the closure of the set of the parameters where `k⋆(θ)` has a
  positive gap; let `𝒟_0` be the part of `𝒟` where `κ_{k⋆}(θ, ·) = 0`. For every `ε > 0` there are positive
  `w_ε`, `X_ε`, `ζ_ε` such that, for all `w ≥ w_ε` and `c ∈ [0, ∞]^𝒥`, some `x ≥ 0` with `x_k ≤ X_ε` for `k ≠ k⋆`
  costs at most `W_θ(𝒟_0; c) + ε` and has, for every `ϑ ∈ 𝒟`, `w κ_{k⋆}(θ, ϑ) + ∑_{k≠k⋆} x_k κ_k(θ, ϑ) +
  ∑_j min(c_j, w) κ'_j(θ, ϑ) ≥ 1 + ζ_ε`. Differences with `lem:plan`: none.
- `fractional_bidding`: let `d ≥ 1`, `γ > 1`, `β > 0` and a nonnegative `d × d` array `q_k(a)`, nondecreasing in
  `a`, with `∑_{k≥a} q_k(a) ≥ 1` and `∑_k γ^k q_k(a) ≤ β γ^a` for each `a`. Then `β` is at least
  `d inf_{n≥1}(γ^n/n)/((γ - 1)d + 1)`. Differences with `lem:bidding`: none.
- `goods_values`: `Γ_1 = 1`, `Γ_2 = 4/3`, and for `d ≥ 1`, `Γ_d ≤ Γ_{d+1}` and
  `max(2d/(d + 1), e(1 - 3/(2√d))) ≤ Γ_d ≤ e`. Differences with `lem:goods` and `thm:price`(iii): none.
- `monotone_purchases`: let `d ≥ 1`, positive weights `δ_k`, an interval `I` of integers, and nonempty closed
  convex subsets `S_u` of `[0, ∞)^d`, `u ∈ I`, nonincreasing in `u` and stable by the addition of nonnegative
  vectors. There are `z_u ∈ S_u`, nondecreasing in `u ∈ I`, of weighted cost at most `Γ_d` times the infimum
  of the costs over `S_u`. Differences with `lem:paths`: none.
- `generic_lower`: let the sizes be deterministic with `n_j(T)/log T → c_j` finite, and a consistent learner.
  The set of the `θ ∈ Θ_1` where the upper limit of `E_θ[R_T]/log T` is less than `V^♯_θ(c)` is meagre in `Θ_1`.
  Differences with `thm:generic`: none.
- `no_uniform_learner`: there are a model with two arms and no source, with finite and continuous divergences,
  and an open embedding `s ↦ θ_s` of `[0, 1]` in `Θ`, with values in `Θ_1`, such that: for irrational `s`,
  `V_{θ_s} = 0` and some consistent learner has `E_{θ_s}[R_T]/log T → 0`; for every consistent learner, outside
  a meagre set of `s`, `V̄_{θ_s}` is positive and at most the upper limit of `E_{θ_s}[R_T]/log T`; one consistent
  learner has `E_{θ_s}[R_T]/log T → 0` for almost every `s`, and for it every such meagre set has a complement
  of measure `0`. Differences with `prop:frontier`: none.
- `price_upper`: there is one learner, the same for all the horizons, such that for all size rules it is
  consistent and, for `θ ∈ Θ_1`, the mean under `θ` of `(R_T/log T - Γ_{K-1} V̄_θ(c_T))_+` tends to `0`.
  Differences with `thm:price`(i): none.
- `price_lower`: for `K ≥ 2` arms and `β < Γ_{K-1}`, there are a finite model with Bernoulli laws and one
  source, with finite and continuous divergences, a `θ ∈ Θ_1`, deterministic sizes and `s > 0`, such that
  `V_θ(c_T) ≥ s` for infinitely many `T` and every consistent learner that is the same for all the horizons
  has an upper limit of `E_θ[R_T]/(V_θ(c_T) log T)`, along these `T`, of at least `β`. Differences with
  `thm:price`(ii): two claims that the paper leaves implicit (decision 22).
- `three_scenarios`: in the three-scenario model, with the sizes `⌈log T_i/κ'_1(θ, ϑ_2)⌉` for
  `T_i ≤ T < T_{i+1}`, `T_i = 2^{4^i}`, and `0` for `T < T_1`, every consistent learner that is the same for all
  the horizons has an upper limit of `E_θ[R_T]/log T - V_θ(c_T)` of at least
  `(1/(ϱ_3 - ϱ_2) + 2/ϱ_2)⁻¹`, and this number is larger than `0.06`. Differences with `prop:three`: none.

- `short_explorations`: let the schedule be slow. For every order of the arms, all source data and all stacks of
  the arms, and for each epoch `u ≥ 1` of the run of `Anytime Plan-Test-Commit`: the number of rounds of the epoch
  in which the learner explores is at most `K(m_u + 1)`, which is at most `e^{L_u/2}`, which is less than
  `⌊e^{L_u}⌋ - ⌊e^{L_{u-1}}⌋`. For `u ≥ 2` and each arm, the target of the epoch `u` is `1 - α_u` times the sum over
  `1 ≤ v ≤ u - 1` of `a_{u-1,v}` times the path at `u` of the estimate of the epoch `v`, plus `α_u` times the path at
  `u` of the estimate of the epoch `u`; and it is at least `1 - α_u` times the target of the epoch `u - 1`.
  Differences with `lem:explore`: none.
- `late_explorations`: let the schedule be slow, the sizes size rules, and any order of the arms. With `u_T` the
  epoch of the `T`-th round, `L_{u_T}/log T → 1`. The learner is consistent. Let `θ ∈ Θ_1` be such that, from some
  epoch on, UCB1 is played in no safe epoch, for any horizon, source point and stacks. Then there are
  measurable `Q_T ≥ 0` with `R_T ≤ R°_T + Q_T` at every point for `T > T_0`, whose mean under `θ` divided by `log T` tends
  to `0`. Here `R°_T` is the sum of the gaps of the arms pulled before the horizon in the explorations of the
  epochs `u ≤ u_T` with `L_u > √L_{u_T}`, if all the epochs `1 ≤ u ≤ u_T` with `L_u ≥ L_{u_T}^{1/4}` are good, and `0`
  otherwise. Differences with `lem:epochs`: `R°_T` leaves out the rounds after the horizon, which is stronger, and
  the hypothesis on UCB1 is for every horizon and at every point, not almost surely (decision 42).
- `close_estimate`: let the schedule be slow and `θ ∈ Θ_1`. There are `u_1` and, for `ε > 0`, `u_ε ≥ u_1` such that,
  for all sizes `n`, `u ≥ u_1`, `1 ≤ v ≤ u` with `L_v ≥ √L_u`, and `θ'` that is `v`-close to `θ`: `θ' ∈ Θ_1` has the same
  best arm; its gaps are within `2w_v^{-3}` of those of `θ`, and `2w_v^{-3}` is at most half of the smallest positive gap; the
  missing evidences of `θ'` and `θ` in the epoch `u` against each `ϑ` differ by at most
  `(2(1 + |𝒥|) + 2|𝒥|κ̄) L_u/w_u²`; `S_{v,u}(θ')` is not empty, and if `u ≥ u_ε` the infimum over it of the cost with the
  gaps of `θ'` is at most `(V̄_θ(n/L_u) + ε) L_u`. Differences with `lem:cost`: none.
- `sufficient_purchases`: let the schedule be slow and `θ ∈ Θ_1`. There are `C ≥ 1`, `u_2` and, for `ε > 0`, `u'_ε` such
  that, for every order of the arms, all size rules, every horizon `T`, every source point and all stacks of the
  arms, and every safe epoch `u ≥ max(1, u_2)`: the estimate of the epoch exists and has the best arm `k⋆`, and
  UCB1 is not played in the epoch; the target of each arm `k ≠ k⋆` is at most `C L_u`; and if `u ≥ u'_ε`, the sum of
  the gaps under `θ` times the targets is at most `(Γ_{K-1} V̄_θ(N'(T)/L_u) + ε) L_u`. Differences with
  `lem:purchases`: none.

The next ones are claims of the text that follows the results (SC1 to SC3 of `statement-corrections.md`).

- `expected_regret`: let the sizes be size rules and `θ` regular. For every consistent learner, the lower limit in
  `[-∞, ∞]` of `E_θ[R_T]/log T - E_θ[V_θ(c_T)]` is at least `0`. For `Plan-Test-Commit` with the evidence of the source
  data, the tolerance `0`, any slow schedule and any order of the arms, this difference tends to `0`. For every
  learner and every `T ≥ 2`, `V_θ` at the vector of the means under `θ` of the `c_{T,j}`, in `[0, ∞]`, is at most
  `E_θ[V_θ(c_T)]`. Differences with the paragraph "In expectation" after `thm:main`: none.
- `value_countable`: let `Θ_1` be countable and any slow schedule. There are `g_T ∈ [0, 1]` with `g_T → 0` such that,
  for every order of the arms and all size rules, `Plan-Test-Commit` with these tolerances is consistent and, for
  every `θ ∈ Θ_1`, the mean under `θ` of `(R_T/log T - V_θ(c_T))_+` tends to `0`. Differences with the sentence "In
  particular, if `Θ_1` is countable…" after `thm:almost`: none.
- `pair_price`: let `d ≥ 1` and two points `p_1`, `p_2` of `[0, ∞)^d` with `|p_1|_1 ≤ |p_2|_1`. The infimum of the
  `β ≥ 1` for which a path exists is at most `4/3`, and there are `z_1 ≤ z_2` with `z_1` in the convex hull of
  `{p_1, p_2}` plus the orthant, `z_2` in `p_2` plus the orthant, and `|z_i|_1 ≤ (4/3) |p_i|_1`. Differences with the
  sentence of `oq:arms` on pairs: none; with Step 4 of `lem:goods`: the costs are inequalities (decision 46).

## Plan of the next pull requests

None: every result of the paper has its frozen statements, and so do the three claims of the text (SC1 to SC3). All of
them are proved.

## Open problems

None so far.
