# Blueprint of P019-sequential-to-batched

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 27 results to freeze (theorems, propositions, corollaries and lemmas, the cited results
excepted) and 21 definitions. They do not fit in one pull request (AGENTS.md §6.1), so the statements
are split. The first pull request (#708) adds the definitions that do not depend on the algorithm
(classes, boxes, regular pairs, best constants, guards, fragile classes, long batches), the parameters
and the duels, and the tool for the learners' internal randomisation. The second one adds the
algorithm: the schedules, the learner `Lift` and its six versions, the mean costs and the failures of
the tests, and the worst-case factor. Neither freezes a statement. The third one freezes the results that
need no other definition: the transfer theorem, its corollary, the lower bounds, the regular pairs, the
results of Subsection `sec:between` and Proposition `prop:free` (14 statements), with their witnesses.
The fourth one freezes the theorems on `Lift` (`thm:schedule`, `thm:exact`, `thm:price`) and `lem:params`
(8 statements), with the witnesses of a strong guard, of an admissible schedule and of a fragile class.
The fifth one freezes the lemmas of the appendix on the duels and on `Lift` (`lem:chain` to `lem:plan`),
`lem:lln` and `lem:boxlower` (14 statements). It adds no definition.
The sixth one freezes `lem:levels`, `prop:guards` and `cor:ends` (13 statements), with one definition, the
numbers of future ends that suffice for the exact constant.
The seventh one freezes the two reductions of the appendix, `lem:pairbox` and `lem:unlift` (2 statements), with
the definitions of the two boxes `def:pairbox` and `def:unlift`.
The eighth one freezes `cor:families` (5 statements), with the indices of three published policies. Every result of
the paper is then frozen.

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
| def:pairbox | definition | Incognita.BatchedBandits.pairBox, Incognita.BatchedBandits.PairBox.next, Incognita.BatchedBandits.PairBox.play, Incognita.BatchedBandits.PairBox.vote, Incognita.BatchedBandits.PairBox.level | new (`Incognita/BatchedBandits/PairBox.lean`, with the common parts of the two boxes in `StackLearner.lean`); modelling decisions 25 and 26 |
| cite:Ram26-thm6 | definition | Incognita.BatchedBandits.SampleSets, Incognita.BatchedBandits.SampleSets.IsTypical | new (`PairBox.lean`): the sets $\mathcal T_n(P)$ and their properties, a hypothesis of `pair_box`; modelling decision 26 |
| def:unlift | definition | Incognita.BatchedBandits.unliftBox, Incognita.BatchedBandits.UnliftBox.next, Incognita.BatchedBandits.UnliftBox.play, Incognita.BatchedBandits.UnliftBox.verdict, Incognita.BatchedBandits.UnliftBox.rank | new (`Incognita/BatchedBandits/UnliftBox.lean`); modelling decisions 25 and 27 |
| cor:ends | definition | Incognita.BatchedBandits.exactFutureEnds | new (`Incognita/BatchedBandits/FutureEnds.lean`): $k^\star(\mathcal F)$ is the least element of this set; modelling decision 23 |
| cor:families | definition | Incognita.StochasticBandits.expFamilyIndex, Incognita.StochasticBandits.chkIndex, Incognita.StochasticBandits.kinfIndex | new (`Incognita/StochasticBandits/FirstOrderIndices.lean`): the indices of KL-UCB [CGMMS13], of the policy of [CHK18] and of KL_inf-UCB [AJK21]; modelling decision 28 |
| cor:families | definition | Incognita.StochasticBandits.IsIMED, Incognita.StochasticBandits.IsIndexPolicy, Incognita.StochasticBandits.anytimeLevel, Incognita.StochasticBandits.klucbKurtThreshold | reused from P004, P009 and P005; modelling decision 28 |
| thm:main | frozen | Incognita.Statements.P019.main_three_ends | (i); proof: Incognita.P019.main_three_ends |
| thm:main | frozen | Incognita.Statements.P019.main_no_end | (ii); proof: Incognita.P019.main_no_end |
| thm:main | frozen | Incognita.Statements.P019.main_optimal_box | (iii), its three claims; proof: Incognita.P019.main_optimal_box |
| cor:equiv | frozen | Incognita.Statements.P019.exists_box_iff | proof: Incognita.P019.exists_box_iff |
| thm:lower | frozen | Incognita.Statements.P019.lower_liminf | (i); proof: Incognita.P019.lower_liminf |
| thm:lower | frozen | Incognita.Statements.P019.lower_limsup | (ii); proof: Incognita.P019.lower_limsup |
| prop:regular | frozen | Incognita.Statements.P019.regular_convex | (i); proof: Incognita.P019.regular_convex |
| prop:regular | frozen | Incognita.Statements.P019.regular_family | (ii); proof: Incognita.P019.regular_family |
| prop:regular | frozen | Incognita.Statements.P019.regular_gaussian | (iii); proof: Incognita.P019.regular_gaussian |
| prop:pair | frozen | Incognita.Statements.P019.sequential_constant | proof: Incognita.P019.sequential_constant |
| thm:between | frozen | Incognita.Statements.P019.between_bounds | (i); proof: Incognita.P019.between_bounds |
| thm:between | frozen | Incognita.Statements.P019.between_regular | (ii); proof: Incognita.P019.between_regular |
| thm:between | frozen | Incognita.Statements.P019.between_three_laws | (iii); proof: Incognita.P019.between_three_laws |
| prop:free | frozen | Incognita.Statements.P019.finite_means | proof: Incognita.P019.finite_means |
| thm:exact | frozen | Incognita.Statements.P019.exact_strong_guard | (i); proof: Incognita.P019.exact_strong_guard |
| thm:exact | frozen | Incognita.Statements.P019.exact_guard | (ii); proof: Incognita.P019.exact_guard |
| thm:exact | frozen | Incognita.Statements.P019.exact_fragile | (iii), first claim; proof: Incognita.P019.exact_fragile |
| thm:exact | frozen | Incognita.Statements.P019.exact_fragile_growth | (iii), second claim ("More precisely"); proof: Incognita.P019.exact_fragile_growth |
| thm:schedule | frozen | Incognita.Statements.P019.schedule_transfer | proof: Incognita.P019.schedule_transfer |
| lem:params | frozen | Incognita.Statements.P019.params_bounds | proof: Incognita.P019.params_bounds |
| thm:price | frozen | Incognita.Statements.P019.price_lower | (i); proof: Incognita.P019.price_lower |
| thm:price | frozen | Incognita.Statements.P019.price_upper | (ii); proof: Incognita.P019.price_upper |
| lem:chain | frozen | Incognita.Statements.P019.chain_law | (i); proof: Incognita.P019.chain_law |
| lem:chain | frozen | Incognita.Statements.P019.chain_samples | (ii); proof: Incognita.P019.chain_samples |
| lem:chain | frozen | Incognita.Statements.P019.chain_cost_mono | (iii); proof: Incognita.P019.chain_cost_mono |
| lem:votes | frozen | Incognita.Statements.P019.votes | (i)–(iii), with one $b_0$; proof: Incognita.P019.votes |
| lem:oneduel | frozen | Incognita.Statements.P019.one_duel | its two claims; proof: Incognita.P019.one_duel |
| lem:errors | frozen | Incognita.Statements.P019.errors | proof: Incognita.P019.errors |
| lem:gain | frozen | Incognita.Statements.P019.gain_size | (i); proof: Incognita.P019.gain_size |
| lem:gain | frozen | Incognita.Statements.P019.gain_summable | (ii); proof: Incognita.P019.gain_summable |
| lem:gain | frozen | Incognita.Statements.P019.gain_rejection | (iii); proof: Incognita.P019.gain_rejection |
| lem:service | frozen | Incognita.Statements.P019.service | the round $t$, (i) and (ii); modelling decision 20; proof: Incognita.P019.service |
| lem:leader | frozen | Incognita.Statements.P019.wrong_leader | modelling decision 20; proof: Incognita.P019.wrong_leader |
| lem:plan | frozen | Incognita.Statements.P019.planning | modelling decisions 20 and 21; proof: Incognita.P019.planning |
| lem:lln | frozen | Incognita.Statements.P019.maximal_lln | proof: Incognita.P019.maximal_lln |
| lem:boxlower | frozen | Incognita.Statements.P019.box_lower | its two claims; proof: Incognita.P019.box_lower |
| lem:levels | frozen | Incognita.Statements.P019.levels_three | (i), $\mathtt{Lift}_3$; proof: Incognita.P019.levels_three |
| lem:levels | frozen | Incognita.Statements.P019.levels_two_factor | (ii), $\mathtt{Lift}_2^{X,\varepsilon}$; proof: Incognita.P019.levels_two_factor |
| lem:levels | frozen | Incognita.Statements.P019.levels_zero_factor | (iii), $\mathtt{Lift}_0^{X,\varepsilon}$; proof: Incognita.P019.levels_zero_factor |
| lem:levels | frozen | Incognita.Statements.P019.levels_zero | (iv), $\mathtt{Lift}_0^\varepsilon$; proof: Incognita.P019.levels_zero |
| lem:levels | frozen | Incognita.Statements.P019.levels_zero_guard | (v), $\mathtt{Lift}_0^\Psi$; proof: Incognita.P019.levels_zero_guard |
| lem:levels | frozen | Incognita.Statements.P019.levels_two_guard | (vi), $\mathtt{Lift}_2^\Psi$; proof: Incognita.P019.levels_two_guard |
| prop:guards | frozen | Incognita.Statements.P019.guard_bounded | (a), laws on $[0,1]$; proof: Incognita.P019.guard_bounded |
| prop:guards | frozen | Incognita.Statements.P019.guard_heavy_tails | (a), heavy tails; proof: Incognita.P019.guard_heavy_tails |
| prop:guards | frozen | Incognita.Statements.P019.guard_gaussian | (b); proof: Incognita.P019.guard_gaussian |
| prop:guards | frozen | Incognita.Statements.P019.guard_exp_family | (c); modelling decision 22; proof: Incognita.P019.guard_exp_family |
| cor:ends | frozen | Incognita.Statements.P019.ends_no_end | (i), its two classes; proof: Incognita.P019.ends_no_end |
| cor:ends | frozen | Incognita.Statements.P019.ends_gaussian | (ii); proof: Incognita.P019.ends_gaussian |
| cor:ends | frozen | Incognita.Statements.P019.ends_exp_family | (iii); modelling decision 22; proof: Incognita.P019.ends_exp_family |
| lem:pairbox | frozen | Incognita.Statements.P019.pair_box | its two claims; modelling decision 26; proof: Incognita.P019.pair_box |
| lem:unlift | frozen | Incognita.Statements.P019.unlift | its two claims; modelling decision 27; proof: Incognita.P019.unlift |
| cor:families | frozen | Incognita.Statements.P019.families_bounded | (a), with the sentence "In each case"; modelling decisions 28 and 29; proof: Incognita.P019.families_bounded |
| cor:families | frozen | Incognita.Statements.P019.families_exp_family | (b), with the same sentence; modelling decisions 22, 28 and 29; proof: Incognita.P019.families_exp_family |
| cor:families | frozen | Incognita.Statements.P019.families_gaussian | (c), with the same sentence; modelling decisions 28 and 29; proof: Incognita.P019.families_gaussian |
| cor:families | frozen | Incognita.Statements.P019.families_heavy_tails | (d), with the same sentence; modelling decisions 28 and 29; proof: Incognita.P019.families_heavy_tails |
| cor:families | frozen | Incognita.Statements.P019.families_transfer | the sentence "So Theorem `thm:main`(iii) holds for every instance and every sub-optimal arm"; modelling decision 30; proof: Incognita.P019.families_transfer |
| lem:lln | lemma | Incognita.tendsto_measure_exists_mul_add_lt_sum_range | reused (`Incognita/ForMathlib/Probability/StrongLawDeviation.lean`), in a form that implies the paper's: $\mathbb P(\exists n,\ S_n>n(v+\delta)+\beta)\to0$ as $\beta\to\infty$, applied with $\delta=\zeta/(2c)$ and $\beta=\zeta L/2$. The proof of `thm:lower` uses its case of log-likelihood ratios, `Incognita.tendsto_infinitePi_exists_lt_sum_llr` |
| lem:params | lemma | Incognita.P019.beta_mono, Incognita.P019.duelLength_mono, Incognita.P019.duelLength_le, Incognita.P019.numDuels_mono, Incognita.P019.le_numDuels_mul_beta, Incognita.P019.numDuels_le, Incognita.P019.maxSamples_mono, Incognita.P019.maxSamples_le | the parts of the lemma (`Incognita/P019/DuelParams.lean`), used by `Incognita.P019.params_bounds`; $T_j\ge3$ is `Lift.three_le_duelLength` |
| lem:chain | lemma | Incognita.P019.exists_duelShape, Incognita.P019.iIndepFun_chainCost, Incognita.P019.iIndepFun_duelPulls (i), Incognita.P019.chainCost_congr (ii) | the steps of the lemma (`Incognita/P019/DuelLaw.lean`), used by `chain_law`, `chain_samples` and `chain_cost_mono`; the independence is `ProbabilityTheory.iIndepFun_comp_restartPoint` (`Incognita/ForLML/Probability/RestartIndep.lean`) |
| lem:votes | lemma | Incognita.P019.exists_votes_le | the three bounds for independent events, without measurability (`Incognita/P019/Votes.lean`); used by `votes` and `one_duel` |
| lem:oneduel | lemma | Incognita.P019.exists_measureReal_wrongVerdict_le | the first claim (`Incognita/P019/DuelErrors.lean`) |
| lem:errors | lemma | Incognita.P019.eventually_votes_le (Step 1), Incognita.P019.measureReal_sum_duelPulls_le, Incognita.P019.exists_atypical_le (Step 2) | for two arms, `c` being worse than `d` (`Incognita/P019/DuelErrors.lean`); `errors` adds the union bound over the pairs |
| lem:service | lemma | Incognita.P019.leader_congr, Incognita.P019.isRejected_congr, Incognita.P019.target_congr, Incognita.P019.isBelowTarget_hist_iff, Incognita.P019.two_mul_numDuels_le_target | the equivalence of modelling decision 11 (the decisions on `histStack` are those on the true stacks), then the bound of (ii) (`Incognita/P019/LiftRuns.lean`) |
| lem:leader | lemma | Incognita.P019.gap_leader_eq_zero | the remark on votes (`Incognita/P019/LiftRuns.lean`) |
| lem:boxlower | lemma | Incognita.P019.inv_klDiv_le_liminf_of_box | the bound for one alternative (`Incognita/P019/ThreeLaws.lean`), used by `box_lower` and by `inv_klDiv_le_sequentialConstant` |
| lem:gain | lemma | Incognita.P019.eventually_mul_beta_le_expectedCost | (i), Step 1 (`Incognita/P019/GuardSize.lean`) |
| lem:gain | lemma | Incognita.P019.exists_mul_le_numDuels_mul, Incognita.P019.measureReal_guardFailure_le, Incognita.P019.summable_maxSamples_mul | (ii), Steps 1 and 3 (`Incognita/P019/GuardGain.lean`), used by `gain_summable` |
| lem:gain | lemma | Incognita.P019.mul_measure_iUnion_le_of_le_prod, Incognita.P019.mul_measure_rejection_le, Incognita.P019.exists_rejection_le | (iii), Steps 4 and 5 (`GuardGain.lean`), used by `gain_rejection` |
| thm:schedule | lemma | Incognita.P019.pullCount_le_of_forall_le (Step 1), Incognita.P019.eventually_stop_mul_wrongLeader_le (Step 2), Incognita.P019.eventually_target_le_or, Incognita.P019.exists_guardFailure, Incognita.P019.summable_failures (Step 3), Incognita.P019.eventually_numDuels_mul_le (Step 4), Incognita.P019.eventually_log_le_level (Step 5), Incognita.P019.lintegral_pullCount_lift_le | the steps of the theorem (`Incognita/P019/ScheduleTransfer.lean`), used by `schedule_transfer`; the last one is the passage from the runs to the expectation |
| lem:plan | lemma | Incognita.P019.tendsto_testLevel, Incognita.P019.testCost_le_of_target_le (Step 1), Incognita.P019.eventually_numMeanDuels_mul_le (Step 2) | `tendsto_testLevel` is in `Incognita/P019/GuardSize.lean`, the others in `Planning.lean` and `DuelParams.lean` |
| lem:levels | lemma | Incognita.P019.infoModel_lift, Incognita.P019.infoModel_lift_of_batch, Incognita.P019.doubling_t_eq_of_t_eq, Incognita.P019.infoModel_lift_uninformed | Step 1 (`Incognita/P019/LiftInfo.lean`), used for the six learners |
| lem:levels | lemma | Incognita.P019.eventually_mul_maxSamples_lt, Incognita.P019.isAdmissible_of_batch (Step 2), Incognita.P019.tendsto_forecastLevel_div (Step 7) | (i), (ii) and (vi) (`Incognita/P019/Levels.lean`) |
| lem:levels | lemma | Incognita.P019.eventually_ratio_doubling, Incognita.P019.tendsto_ratio_doubling (Step 3), Incognita.P019.tendsto_uninformedLevel_div, Incognita.P019.isAdmissible_uninformed (Steps 4 to 6) | (iii), (iv) and (v) (`Incognita/P019/LevelsDoubling.lean`) |
| thm:main, thm:exact | lemma | Incognita.limsup_ofReal_div_le | the change of normalisation (`Incognita/ForMathlib/Topology/ENNRealLimsup.lean`), used by the four upper bounds of `Incognita/P019/MainUpper.lean` |
| thm:main, thm:price | lemma | Incognita.P019.isConsistentAtBatchEnds_of_limsup_lt_top, Incognita.P019.lower_liminf_of_isBigO, Incognita.P019.le_liminf_div_log_t, Incognita.P019.consistent_and_classPriceFactor_le, Incognita.P019.limsup_lift_div_log_t_add_two_le | the consistency from the upper bounds on all the instances, the lower bounds that it gives, and the factor of one learner (`Incognita/P019/OptimalBox.lean`), used by `main_optimal_box` and `price_upper` |
| cor:equiv | lemma | Incognita.P019.exists_learner_of_box ((a) to (b)), Incognita.P019.isLogarithmicBox_of_isBigO ((b) to (a)) | the two directions (`Incognita/P019/Equivalence.lean`), used by `exists_box_iff` |
| cor:families | lemma | Incognita.P019.isLawClass_mean_lt_and_isRegularPair ((a) and (d)), Incognita.P019.isLawClass_expFamily, Incognita.P019.isRegularPair_expFamily ((b)) | the four sets are classes and their pairs are regular (`Incognita/P019/FamiliesTransfer.lean`), used by `families_transfer`; (c) is `regular_gaussian` |
| cor:families | lemma | Incognita.P019.dInf_unitLaws_mean_lt_one, Incognita.P019.isOptimalBox_of_isIMED | (a) (`Incognita/P019/ImedBounded.lean`), used by `families_bounded`; the bound on IMED is P004's `imed_limsup` |
| cor:families | lemma | Incognita.P019.integral_pullCount_le_of_isIndexPolicy, Incognita.P019.expFamilyIndex_eventually_le, Incognita.P019.isOptimalBox_expFamilyIndex | (b), also for an open interval of parameters (`Incognita/P019/KlucbExpFamily.lean`), used by `families_exp_family` and `ends_exp_family` |
| cor:families | lemma | ProbabilityTheory.iIndepFun.indepFun_sum_sum_sub_sq_gaussianReal (copy of a theorem of LMLExplore's `main`, `Incognita/ForMathlib/Probability/Distributions/Gaussian/SampleVariance.lean`), Incognita.P019.indepFun_mean_sum_sq_sub_mean, Incognita.P019.integral_exp_neg_mul_sum_sq_sub_mean, Incognita.P019.measureReal_student_le | (c), the mean and the variance of a Gaussian sample (`Incognita/P019/SampleVariance.lean`), used by `families_gaussian` |
| cite:CHK18-thm5, cor:families | lemma | Incognita.P019.exists_sum_measureReal_chkIndex_le_le, Incognita.P019.exists_sum_measureReal_lt_chkIndex_le, Incognita.P019.chkIndex_eventually_le, Incognita.P019.isOptimalBox_chkIndex | (c), the upper bound of [CHK18, Theorem 5] for every rule on the ties (`Incognita/P019/ChkGaussian.lean`), used by `families_gaussian` and `ends_gaussian` |
| cor:families | lemma | Incognita.P019.isOptimalBox_of_eventually_le | an optimal box from the bounds on the instances $(P,Q)$ and $(Q,P)$, for any class (`KlucbExpFamily.lean`), used for (a) and (b) |
| cor:ends | lemma | Incognita.P019.isLeast_exactFutureEnds_zero, Incognita.P019.isLeast_exactFutureEnds_two | for a class with regular pairs and an optimal box: $k^\star=0$ with a strong guard, $k^\star=2$ with a guard if the class is fragile (`Incognita/P019/FutureEnds.lean`), used by `ends_exp_family` |
| prop:guards | lemma | Incognita.P019.detects_gaussian (G1), Incognita.P019.reserve_gaussian (G2), Incognita.P019.isFragile_gaussianLaws | (b) (`Incognita/P019/GuardGaussian.lean`), used by `guard_gaussian`; the deviations of the means are `Incognita.measureReal_pi_sum_ge_le` (`Incognita/ForMathlib/Probability/Moments/SubGaussianPi.lean`) |
| prop:guards | lemma | Incognita.P019.exists_weightedStatistic, Incognita.P019.detects_weighted (G1), Incognita.P019.isGuard_weighted (G2), Incognita.P019.isStrongGuard_weighted, Incognita.P019.exists_measureReal_abs_mean_sub_ge_le, Incognita.P019.exists_reserve | (a) for the laws on $[0,1]$, and (c) (`Incognita/P019/GuardTilt.lean`), used by `guard_bounded` and `guard_exp_family`; the bound of $\mathcal K$ for (a) is `Incognita.P019.dInf_mean_lt_lt` (`Incognita/P019/FamiliesTransfer.lean`) |
| prop:guards | lemma | Incognita.P019.exists_guard_expFamily (the guards), Incognita.P019.exists_forall_mul_le_klDiv, Incognita.P019.isFragile_expFamily (the fragility) | (c) (`Incognita/P019/GuardExpFamily.lean`), used by `guard_exp_family` |
| prop:guards | lemma | Incognita.P019.abs_mean_clamp_sub_le, Incognita.P019.measureReal_atypical_le, Incognita.P019.exists_upperEstimator (the estimator), Incognita.P019.exists_tilt_slope, Incognita.P019.eventually_tilt_mem, Incognita.P019.exists_tilt_reserve (G2) | (a) for heavy tails (`Incognita/P019/HeavyTailsEstimator.lean`, `GuardHeavyTails.lean`), used by `guard_heavy_tails` |
| lem:pairbox | lemma | Incognita.P019.integral_pullCount_stackLearner_le, Incognita.P019.integral_pullCount_le_of_phases (Step 1), Incognita.P019.nextRequest_chainArm | for every learner that decides on the stacks (`Incognita/P019/StackRuns.lean`): its counts are bounded on the true stacks, phase by phase; the first request of a chain that is not known is among the samples that the chain reads |
| lem:pairbox | lemma | Incognita.P019.play_cases (Step 1), Incognita.P019.exists_measureReal_passes_le, Incognita.P019.eventually_measureReal_confirmed_le (Step 2), Incognita.P019.numDuels_mul_log_le, Incognita.P019.integral_sum_duelPulls (Step 3), Incognita.P019.tendsto_measureReal_not_confirmed (Step 4) | the pulls of a phase, and the costs and probabilities of its points 1 to 3 (`Incognita/P019/PairBoxCosts.lean`) |
| lem:pairbox | lemma | Incognita.P019.integral_pullCount_pairBox_le, Incognita.P019.exists_phaseCost_zero, Incognita.P019.exists_phaseCost_one | the sum over the phases, and the cost of a phase when the first or the second arm is the worse one (`Incognita/P019/PairBoxRate.lean`), used by `pair_box` |
| cite:Ram26-thm6, prop:pair | lemma | Incognita.P019.exists_tendsto_step, Incognita.P019.exists_family_lt_integral_sub_log, Incognita.P019.measureReal_pi_le_exp, Incognita.P019.exists_isTypical | typical sets for every law on $\mathbb R$ (`Incognita/P019/TypicalSets.lean`), from TauCeti's Donsker–Varadhan formula `TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp` |
| prop:pair | lemma | Incognita.P019.exists_forall_pairBox_phase_long, Incognita.P019.sequentialConstant_le_inv | the phases of `def:pairbox` are long enough from some rank on, then the upper bound for each $\zeta<\mathcal K(P,m(Q))$ (`Incognita/P019/SequentialConstant.lean`), used by `sequential_constant` |
| lem:unlift | lemma | Incognita.BatchedBandits.identDistrib_action_truncate, Incognita.P019.iIndepFun_verdict, Incognita.P019.measureReal_verdict_eq_le (Step 1), Incognita.P019.verdict_congr, Incognita.P019.unlift_play_cases (Steps 2 and 3), Incognita.P019.measureReal_chainRead_ge_le (Step 3) | the trials and the pulls of a phase (`Incognita/P019/Unlift.lean`); the first lemma is general (`Incognita/BatchedBandits/TruncatedArray.lean`): the actions of a batched learner keep their law when the rewards that it does not read are replaced by a constant |
| lem:unlift | lemma | Incognita.P019.tendsto_rank, Incognita.P019.eventually_unlift_price (Step 4), Incognita.P019.eventually_unlift_exponents, Incognita.P019.exists_unlift_events, Incognita.P019.exists_unlift_count_le | the cost of a phase and the sum over the phases (`Unlift.lean`), used by `unlift` |
| thm:between | lemma | Incognita.P019.limsup_div_log_le_of_ends, Incognita.P019.boxConstant_pairBandit_le, Incognita.P019.gridConstant_le, Incognita.P019.mul_sequentialConstant_le | (i), its right and left inequalities (`Incognita/P019/Between.lean`), used by `between_bounds` and `between_regular` |

### Checks of the definitions

| Definition | Checks |
|---|---|
| `IsLawClass` | witnesses `isLawClass_gaussianLaws`, `Incognita.P019.isLawClass_bernLaws`; exclusion `not_isLawClass_of_zero_mem` |
| `Algorithm.mixture` | `lintegral_hist_mixture` (Kuhn's theorem: it gives the histories the law of the randomised learner, in every environment), `isBatched_mixture`, `infoModel_mixture` |
| `pairBandit` | `pairBandit_zero`, `pairBandit_one`, `pairBandit_mem_productClass` |
| `IsLogarithmicBox` | witness `isLogarithmicBox_of_forall_integral_eq` (all the laws of the class have the same mean, a degenerate case) and `Incognita.P019.isLogarithmicBox_klucb` (KL-UCB, on every class of laws on $[0,1]$); exclusion `not_isLogarithmicBox_const` (the box that always pulls the first arm) |
| `boxRate`, `IsOptimalBox`, `boxConstant` | witness `Incognita.P019.isOptimalBox_klucb` (KL-UCB, on the Bernoulli laws of mean smaller than 1); `boxConstant_le_of_isOptimalBox` (the remark after Definition `def:box`: $C_a\le1/\mathcal K_a$ for an optimal box) |
| `Grid.HasLongBatches` | `HasLongBatches.tendsto_length_div_log` (it implies the condition of P014's `gridClass`); witness `hasLongBatches_doublyExp`; exclusion `not_hasLongBatches_sequential` |
| `IsRegularPair` | witness `Incognita.P019.isRegularPair_bernLaws`; exclusion `not_isRegularPair_singleton` (a simple case of "In a finite class, no pair is regular") |
| `sequentialConstant`, `gridConstant` | `sequentialConstant_eq_top`, `gridConstant_eq_top` (the convention $\inf\emptyset=\infty$) |
| `IsGuard`, `IsStrongGuard` | witness `Incognita.P019.isStrongGuard_meanGuard` (on the Bernoulli laws of mean smaller than 1); exclusion `not_isGuard_zero` (the zero statistic is not a guard) |
| `IsFragile` | witness `Incognita.P019.isFragile_fragileLaws`; exclusion `not_isFragile_singleton` |
| `Lift.beta` to `Lift.maxSamples` | `Lift.three_le_duelLength` ($T_j\ge3$, in Lemma `lem:params`), `Lift.parameters_one` (the level 1) |
| `chainRead`, `chainCost` | `chainRead_fst`, `chainRead_fst_add_snd` (Lemma `lem:chain`(ii)), `duelCost_le`; the measurability lemmas `measurable_duelCost` to `measurable_chainVerdict` |
| `LiftSchedule.IsSchedule` | witnesses `isSchedule_threeEnds`, `isSchedule_twoEnds`, `isSchedule_forecast`, `isSchedule_uninformed`: the schedules of the six learners are schedules on every grid |
| `LiftSchedule.IsAdmissible` | witness `Incognita.P019.isAdmissible_threeEnds_dexpTwo` (the schedule of `Lift_3` on the grid $2^{2^{\ell-1}}$) |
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
| `exactFutureEnds` | witness `Incognita.P019.zero_mem_exactFutureEnds` (no future end is needed for the class $\{\delta_0,\delta_{1/2}\}$, where the constant is $x^2/\infty=0$); `exactFutureEnds_mono` (the set is closed upwards, since $\mathcal M_k\subset\mathcal M_{k'}$). No exclusion is proved: that $1$ is not in the set for the Gaussian laws is a part of the frozen `ends_gaussian` |
| `phaseIndex` | `phaseIndex_eq` (the phase $k$ is $E_k\le n<E_{k+1}$); `Grid.batchOf_eq_phaseIndex_add_one`, `LiftSchedule.IsSchedule.period_eq_phaseIndex`, `phaseIndex_phaseStart` (relations to the batch of a round, to the period of a schedule and to LMLExplore's `PhasedElimination.phaseIndex`, in `Incognita/BatchedBandits/RelationsP019.lean`) |
| `chainArm`, `nextRequest` | `card_chainArm_eq` (the requests of a chain are the elements that `chainRead` counts); `nextRequest_of_forall`, `nextRequest_of_isLeast` (the two cases) |
| `SampleSets.IsTypical` | witness `SampleSets.isTypical_dirac`: for $\delta_y$, the sets of the one sample $(y,\dots,y)$ |
| `UnliftBox.rank` | `UnliftBox.rank_eq`, `UnliftBox.rank_eq_of_forall` (the two cases of the definition of $\ell(j)$) |
| `pairBox`, `unliftBox` | no check beyond their measurability and the witnesses of the hypotheses: that they are logarithmic boxes is the content of the frozen `pair_box` and `unlift` |
| `kinfIndex` | `klucbKurtIndex_eq_kinfIndex` (P005's index is the case of the class $\mathcal H_\kappa$); `kinfIndex_eq_top_iff` (for a class of bounded means, only an arm not pulled yet has the index $\infty$) |
| `expFamilyIndex` | `klucbFamIndex_eq_expFamilyIndex` (LMLExplore's index is the case of its level), `expFamilyIndex_gaussianReal` (the Gaussian index for the variance 1), `anytimeLevel_neg_three` (the level of [CGMMS13]); `measurable_expFamilyIndex`, so a learner follows it |
| `chkIndex` | `variance_empiricalLaw_hist` ($S_a^2$ is the mean of the squared deviations), `chkIndex_eq_top_iff` (the first three pulls); `measurable_chkIndex`, so a learner follows it |

The witnesses of the hypotheses of the frozen statements are in `Incognita/P019/Witnesses.lean`, those of
`pair_box` and `unlift` in `Incognita/P019/WitnessesBoxes.lean`, and those of `cor:families` in
`Incognita/P019/WitnessesFamilies.lean`. Most of them
use one class, `bernLaws` (the laws $\mathrm{Ber}(q)$, $q\in[0,1)$), KL-UCB as the box, and the instance
$(\mathrm{Ber}(0.7),\mathrm{Ber}(0.5))$. The other ones:

- the strong guard `meanGuard` of `bernLaws`: $\Psi(y;z)=n\,(1+\log\frac1{1-\bar z})$ if
  $\bar y<\bar z<1$, and $0$ otherwise (the paper's guard of `prop:guards`(a), without its condition that the
  samples are in $[0,1]$, which always holds here);
- the fragile class `fragileLaws`, of laws on $[0,1]$: with $y_i=1/(i+3)$ and
  $M=\sum_{i\ge0}2^{-i-1}\delta_{y_i}$, the laws $P_i=\delta_{y_i}$, $Q=\delta_{1/2}$,
  $P^-=\frac14M+\frac34\delta_0$ and $P^+=\frac14M+\frac34\delta_1$. Here
  $\mathcal K(P_i,m(Q))=\mathrm{KL}(P_i,P^\pm)=\log4+(i+1)\log2$. The hypothesis of
  `exact_fragile_growth` on the learner holds for `firstRewardAlg`, which pulls the arm of law $P_i$ at most
  $t_1$ times;
- the lemmas on `Lift` (`planning_satisfiable`): the constants $c_{c,o}$ of $\mathcal B^4_j$ come from the
  strong guard `meanGuard` (`exists_guard_constants`), and a run of `Lift` exists for all seeds and stacks
  (`exists_lift_run`, by recursion on the rounds);
- `votes`, `one_duel` and `maximal_lln`: the coordinates of an infinite product of probability measures;
- `lem:levels` (`levels_two_guard_satisfiable`): the grid $2^{2^{\ell-1}}$, whose ratios tend to $2$, satisfies the
  conditions of the six parts, with $X=2$;
- the exponential families (`ends_exp_family_satisfiable`): $\rho=\mathcal N(0,1)$, with $\Theta=(0,\infty)$ for the
  first case and $\Theta=\mathbb R$ for "otherwise". `guard_bounded` and `guard_gaussian` have no hypothesis;
- `pair_box` and `unlift` use the class `threeLaws`, of the laws $\delta_0$, $\delta_{1/2}$ and $\mathrm{Ber}(3/4)$. For
  `pair_box`: KL-UCB, the pair $(\delta_0,\delta_{1/2})$, whose constant is $\log4>\zeta=1$, and $\delta=1/2$. For
  `unlift`: the grid $2^{2^{\ell-1}}$, of limit $2$, and the learner of `thm:between`(iii)
  (`exists_isLogarithmicOnGrid_of_oneSided`). Both witnesses prove that the phases are long enough from some rank
  on (`exists_pairBox_phase_long`, `exists_unliftBox_phase_long`, the latter on every grid);
- `families_transfer` uses the laws $\mathcal N(\mu,1)$, which are the exponential family of $\mathcal N(0,1)$,
  the instance $(\mathcal N(0,1),\mathcal N(1,1))$, and LMLExplore's asymptotically optimal UCB, which is an optimal
  box on this class (`isOptimalBox_ucbF`). `families_bounded` and `families_gaussian` have no hypothesis, and those of
  `families_exp_family` and `families_heavy_tails` are on $\rho$, $\gamma$ and $D$ only. Their witnesses also give
  a box that follows the policy, except for `families_heavy_tails`: that `kinfIndex` is measurable is not proved yet,
  and the existence of such a box is a part of the frozen conclusion.

`non_vacuity` is empty in the catalogue entries of the definitions that no frozen statement names.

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

15. **Form of the bounds.** The bounds on `limsup` and `liminf` are inequalities in `ℝ≥0∞`, on `ENNReal.ofReal`
    of the quotient, and $1/\mathcal K_a$ is `(dInf F (ν a) m⋆)⁻¹`. The older papers write "for every `c < L`,
    eventually `c < …`" in `ℝ`; here the constants $C_a$, $\mathfrak c$ and $\mathfrak c_g$ are already in
    `ℝ≥0∞`. "$O(\log t)$" is Mathlib's `=O[atTop]`.
16. **Convexity** of a class is `Convex ℝ≥0∞ F`: `ℝ≥0∞` acts on measures, and two weights of sum 1 are at
    most 1.
17. **No guard.** `lift` has an argument `Ψ`. In `schedule_transfer`, "there is no guard, and $\varphi_k=0$"
    is `Ψ = 0` and `D.conf k = 0` for `k ≥ 1`, as in the definitions of the learners without a guard.
18. **The data of a fragile class.** The second claim of `thm:exact`(iii) is about the laws $P_i$ and $Q$ of
    Definition `def:fragile`. `IsFragile F` hides them behind existential quantifiers, so
    `exact_fragile_growth` has them as variables, with the conditions of `IsFragile`.
19. **The law of the seeds and the stacks** in the lemmas on the duels is
    `(Lift.seedLaw α).prod (streamMeasure ν)`. LML's stream `x` has the indices in the order (number, arm),
    so the stacks of the pair `p` are `fun a i ↦ p.2 i a`.
20. **Runs of `Lift`.** `lem:service`, `lem:leader` and `lem:plan` are claims about every outcome, not about
    probabilities. They are stated for fixed seeds `u` and stacks `X` and a trajectory `ω` whose actions are
    those of `Lift.next` and whose rewards are read in order in the stacks: these two conditions determine
    `ω`. The proof of `thm:schedule` must transfer them to `trajMeasure (lift …)`. The leader, the
    rejections and the targets are those of the true stacks `X`, as in the paper, while `Lift.next` computes
    them on `histStack`; so the proofs need the equivalence of decision 11 in Lean. The constants $\alpha$
    (here `A`) and $k_0$ of (S1)–(S2) are variables with these conditions, since the lemmas name them. In
    `lem:service` and `lem:leader` the box, `Ψ` and the schedule have no other hypothesis than (S1)–(S2).
21. **The guard in the lemmas.** `lem:gain` is for the cases (b) and (c) of `thm:schedule`. The constants
    $c_{c,o}$ are any `b` with (G1), larger than $\mathcal K(\nu_c,m^\star)$ if the guard is strong, as in
    Definition `def:bad`. In (ii) the schedule plays no role, and both cases say that `Ψ` is a guard. In
    (iii) $\eta$ and $C_1$ "depend on $\nu$ and $\Psi$ only": they are chosen before the box, $\beta_0$, the
    grid and the schedule. In `lem:plan`, $\mathcal B^4_j$ is a variable `B₄`, empty in the case (a).
22. **The classes of `prop:guards` and `cor:ends`.** The laws on $[0,1]$ are `unitLaws`, the heavy-tailed ones
    are P007's `momentLaws γ D`, the Gaussian ones are `gaussianLaws`, each with the paper's condition on the
    mean. The law $P_\theta$ of an exponential family is LMLExplore's `ρ.expFamily id θ`, the normalised
    $e^{\theta y}\rho(dy)$, and $\Theta$ is a non-empty open order-connected set contained in
    `integrableExpSet id ρ`: an open interval, bounded or not, on which the densities exist. A canonical regular
    family is one whose natural parameter set `integrableExpSet id ρ` is open (it is always an interval), and
    the full family is the case $\Theta=$ `integrableExpSet id ρ`. "$\rho$ is not a point mass" is LMLExplore's
    condition that the identity is not `ρ`-almost everywhere constant. `cor:ends`(iii) does not have this
    hypothesis, so the statement only asks for $\rho\ne0$: for a point mass, the class has one law and the
    atom condition holds, so the claim is $k^\star=0$, which is true since no arm is sub-optimal.
23. **The number $k^\star(\mathcal F)$.** `exactFutureEnds α F` is the set of the natural numbers `k` for which a
    learner of $\mathcal M_k$ has the limit of `cor:ends`. The statements say `IsLeast … 0` and `IsLeast … 2`
    instead of an equality for an infimum, whose value on the empty set would be `0`. The set depends on the
    arms `α`; "whatever $K$" is the quantifier on `α` in the statements.
24. **The lemma on the levels.** "Its schedule is admissible" is `IsSchedule g` and `IsAdmissible K β₀`: (S2)
    depends on $\beta_0$, which is any real at least 1. Every limit in `t` is over all the rounds. The
    claims are about the schedule only, so the box is arbitrary; "for every guard `Ψ`" is "for every class
    and every guard for it".
25. **The two boxes are stack learners.** `stackLearner P f` draws the seeds once and plays a function of the
    seeds, of the observed stacks completed by `0`, and of the counts. It is one LML algorithm, a mixture
    (decision 3). "When a duel needs an element of a stack that is not known yet, it pulls this arm" is
    `nextRequest`: the steps of the chain are followed in order up to the first element that is not known. Up to
    that step the chain depends on observed rewards only, so the completed values play no role. Each round
    computes the whole phase again from the stacks; the points of a phase are nested conditions.
26. **The box for one pair.** The sets $\mathcal T_n(P)$ come from a cited lemma, which the definition uses only
    through its two properties. They are variables of `pairBox`, and the properties are the hypothesis
    `SampleSets.IsTypical`. So `pair_box` does not depend on the cited result, and is for all such sets. The
    integer $k_0$ "fixed below" is a variable with the condition that the paper gives for it: each phase $k\ge k_0$
    has enough rounds for the points 1 to 3, counted in the worst case ($2\lceil\sqrt j\,\rceil$ for the screening,
    $\lceil(1+\delta)j/\zeta\rceil+j^2$ for the confirmation, $V_j$ for the vote). The box reads the stack of the
    first arm before that of the second one: the paper does not fix this order.
27. **The box made from a batched learner.** $\ell_0$ and $n_0$ are variables with the conditions of the
    definition. A trial is a duel of `π` of length $t_{\ell(j)+1}$, and the trials of a level are a chain. The
    actions of the batch $\ell(j)+2$ are those of the same run continued, on stacks where the elements that the
    trial did not read are `0` (Mathlib's `Set.indicator`, for `Set.Iio a`). `IsBatched` says that the policy
    does not depend on these rewards, but the array model chooses a function of the seeds for each history: this
    function could depend on them, so the definition fixes their values. The box then uses observed rewards only.

28. **The policies of `cor:families`.** The boxes are cited algorithms, and the corollary only names them. Each one is a
    property of a learner for two arms: after every history, it pulls an arm of best index. For (a) it is P004's
    `IsIMED`, whose divergence term is $0$ for the arms of largest empirical mean: this is the paper's convention on
    ties. For (b) it is the index policy for `expFamilyIndex ρ` with the level $f(t)=\log t+3\log\log t$ of [CGMMS13]
    ($f(t)=f(3)$ for $t<3$), $t$ being the number of rounds played; LMLExplore's `klucbFam` has another level,
    so it is not used. For (c) it is the index policy for `chkIndex`, [CHK18, (13)]. For (d) it is Algorithm 1 of
    [AJK21] with batches of one sample: the index policy for `kinfIndex` on the class `momentLaws γ D`, with the
    threshold $\log t+2\log\log t+2\log(1+N_a)+1$, $t$ being the number of the round to play, from $1$. This
    threshold is P005's `klucbKurtThreshold`, which replaces $t$ by $\max(t,3)$. For two arms this changes nothing,
    since the index is used from the third round on. [AJK21] takes the laws of mean at least $\mu$ in
    $\mathcal K_{\inf}$, and `dInf` those of mean larger than $\mu$. The index is the same, since the infimum of
    [AJK21] is attained.
29. **"There is an optimal box. The box is ..."** is written: some learner follows the policy, and every learner that
    follows it is an optimal box. So the claim is for every rule on the ties (and, in (c), for every order of the first
    pulls), and it is not empty. The existence is the measurability of the index.
30. **The sentence on `thm:main`(iii)** is one statement, `families_transfer`, for a class that is one of the four
    (a disjunction) and for any optimal box on it. Its conclusion is that of `main_optimal_box`, without the hypothesis
    that the pair is regular. It follows from `main_optimal_box` and the first claims of the four other statements.

## Back-translations

### Frozen statements

Read from Lean alone. `F` is a non-empty set of probability measures with finite means, `ν` a kernel with all
its laws in `F`, `a` an arm with a positive gap, $m^\star$ the largest mean of `ν`, $\mathcal K_a$ is
`dInf F (ν a) m⋆`, $N_a(t)$ the number of pulls of `a` in the first `t` rounds, and `K ≥ 2` the number of arms.

- `main_three_ends`: let `box` be logarithmic on `F`, `β₀ ≥ 1` and `e` a numbering of the arms. The family
  `liftThree e box β₀` is in $\mathcal M_3$ (each member is batched on its grid). For every grid whose ratios
  are eventually below a constant and that has long batches, every `ν` and `a`, the limsup over $\ell$ of
  $E[N_a(t_\ell)]/\log t_{\ell+2}$ is at most `boxConstant box ν a`. Differences with `thm:main`(i): none but the
  form.
- `main_no_end`: with the same data and `ε > 0`, the family `liftZero e box β₀ ε` is in $\mathcal M_0$, and for
  every `x ≥ 1`, every grid whose ratios tend to `x`, every `ν` and `a`, the limsup over all the rounds `t` of
  $E[N_a(t)]/\log t$ is at most $(1+\varepsilon)x^2$ times `boxConstant box ν a`. Differences with
  `thm:main`(ii): none but the form.
- `main_optimal_box`: let `box` be optimal on `F` and `(ν a, m⋆)` a regular pair. (1) On every grid with
  eventually bounded ratios and long batches, $E[N_a(t_\ell)]/\log t_{\ell+2}$ tends to $1/\mathcal K_a$ for
  `liftThree`. (2) For every `ε > 0`, `x ≥ 1` and grid of limit `x`, for `liftZero`, the liminf of
  $E[N_a(t_\ell)]/\log t_\ell$ is at least $x^2/\mathcal K_a$ and its limsup at most
  $(1+\varepsilon)x^2/\mathcal K_a$. (3) On every grid as in (1) or as in (2), every learner batched on it and
  consistent at its ends on the instances of `F` has a limsup of $E[N_a(t_\ell)]/\log t_{\ell+2}$ at least
  $1/\mathcal K_a$. Differences with `thm:main`(iii): the inequality `liminf ≤ limsup` is left out, since it
  always holds; "no learner has a limsup smaller than" is written "every learner has a limsup at least".
- `exists_box_iff`: `F` has a logarithmic box if and only if, for every `K ≥ 2`, there is a family of learners
  for the arms `Fin K`, in $\mathcal M_0$, such that $E[N_a(t)]=O(\log t)$ for every grid whose ratios tend to
  some `x ≥ 1`, every `ν` and `a`. Differences with `cor:equiv`: none but the form.
- `lower_liminf`: let `π` be batched on `g` and consistent at its ends on the instances of `F`, and
  `(ν a, m⋆)` a regular pair. If $E[N_a(t_{\ell+1})]=O(\log t_{\ell+2})$, the liminf of
  $E[N_a(t_\ell)]/\log t_{\ell+2}$ is at least $1/\mathcal K_a$. `lower_limsup`: with the same data, if the ratios
  of `g` are eventually below a constant, the limsup is at least $1/\mathcal K_a$. Differences with
  `thm:lower`: none but the form.
- `regular_convex`: if `F` is convex, `P ∈ F`, $m(P)<u$ and `dInf F P u` is finite, then `(P, u)` is a regular
  pair of `F`. This is `prop:regular`(i).
- `regular_family`: let `Θ` be an open order-connected set of reals and `p` a function such that the laws
  `p θ`, `θ ∈ Θ`, form a class, their mean is continuous and strictly increasing on `Θ`, their divergences are
  finite and jointly continuous on `Θ × Θ`, and $\theta'\mapsto\mathrm{KL}(p_\theta,p_{\theta'})$ is non-decreasing on
  the $\theta'\ge\theta$ of `Θ`. For `θ, ϑ ∈ Θ` with $m(p_\theta)<m(p_\vartheta)$, the pair of `p θ` and
  $m(p_\vartheta)$ is regular and its `dInf` is $\mathrm{KL}(p_\theta,p_\vartheta)$. This is `prop:regular`(ii).
- `regular_gaussian`: for `v > 0` and `m < u`, the pair of $\mathcal N(m,v)$ and `u` is regular in the set of the
  Gaussian laws of positive variance, and its `dInf` is $\frac12\log(1+(u-m)^2/v)$. This is
  `prop:regular`(iii).
- `sequential_constant`: for `P, Q ∈ F` with $m(P)<m(Q)$, `sequentialConstant F P Q` is at least
  $1/$`dInf F P m(Q)`, and equal to it if `F` has a logarithmic box. Differences with `prop:pair`: none.
- `between_bounds`: for a grid for two arms whose ratios tend to `x ≥ 1` and `P, Q ∈ F` with $m(P)<m(Q)$,
  `gridConstant F g P Q` is between `x` and $x^2$ times `sequentialConstant F P Q`. `between_regular`: it is
  $x^2$ times this constant if `(P, m(Q))` is regular or if `F` is convex. Differences with
  `thm:between`(i)–(ii): none but the form.
- `between_three_laws`: with the same grid, $1/2<h<1$ and `F` the set of $\delta_0$, $\delta_{1/2}$ and
  $(1-h)\delta_0+h\delta_1$, `sequentialConstant` at $(\delta_0,\delta_{1/2})$ is $1/\log(1/(1-h))$ and
  `gridConstant` is `x` times it. Differences with `thm:between`(iii): none.
- `finite_means`: for every real function `w`, positive on $[1,\infty)$ and tending to infinity, there is a family
  of learners in $\mathcal M_0$ such that, for every grid with eventually bounded ratios, every kernel `ν` of
  probability measures with a finite mean and every arm `a` of positive gap, $E[N_a(t)]\le w(t)\log t$ for `t`
  large. Differences with `prop:free`: `w` is defined on all the reals, and its values below 1 play no role.
- `schedule_transfer`: let `box` be logarithmic on `F`, `β₀ ≥ 1`, `e` a numbering of the arms, `g` a grid and `D`
  four sequences that form a schedule on `g`, admissible for `K` and `β₀`. Let `Ψ` be a two-sample statistic such
  that `Ψ = 0` and all the confidences of index `k ≥ 1` are `0`, or `Ψ` is a guard for `F` and the confidences tend
  to `0`, or `Ψ` is a strong guard for `F`. Then the limsup over all the rounds `t` of $E[N_a(t)]/$`D.level t`,
  for the learner `lift e box β₀ Ψ D`, is at most `boxConstant box ν a`. Differences with `thm:schedule`: none but
  the form (decision 17).
- `exact_strong_guard`: with `box`, `β₀` and `e` as above and `Ψ` a strong guard for `F`, the family
  `liftZeroGuard e box β₀ Ψ` is in $\mathcal M_0$ and, for every `x ≥ 1`, every grid whose ratios tend to `x`, every
  `ν` and `a`, the limsup over all the rounds `t` of $E[N_a(t)]/\log t$ is at most $x^2$ times
  `boxConstant box ν a`. This is `thm:exact`(i).
- `exact_guard`: the same for a guard `Ψ` and the family `liftTwoGuard e box β₀ Ψ`, in $\mathcal M_2$, on the grids
  whose ratios tend to `x` and that have long batches, for the limsup over $\ell$ of
  $E[N_a(t_\ell)]/\log t_\ell$. This is `thm:exact`(ii).
- `exact_fragile`: let `F` have a logarithmic box and be fragile, and `x ≥ 1`. There is no family `π` in
  $\mathcal M_1$ such that, for every grid whose ratios tend to `x` and that has long batches, every `ν` and `a`, the
  limsup of $E[N_a(t_\ell)]/\log t_\ell$ is at most $x^2/\mathcal K_a$. This is the first claim of
  `thm:exact`(iii).
- `exact_fragile_growth`: let `F` have a logarithmic box, `x ≥ 1`, and let `Q`, `Pm`, `Pp`, `G` and `P i`, `i ≥ 0`,
  satisfy the conditions of a fragile class. Let `π` be a family in $\mathcal M_1$ such that, for these grids, for
  every `i` and every instance whose arm `a` has the law `P i` and whose other arms have the law `Q`, the limsup of
  $E[N_a(t_\ell)]/\log t_\ell$ is at most $x^2/$`dInf F (P i) m(Q)`. Then, for every `f : ℕ → ℝ`, positive from 1
  on, with $\log f(t)=o(\log t)$, there are such a grid, an instance of laws of `F` and an arm `c` of positive gap
  with $E[N_c(t_\ell)]\ge f(t_\ell)$ for infinitely many $\ell$. Differences with the second claim of
  `thm:exact`(iii): the data of the fragile class are variables (decision 18), $\mathcal K_a$ is written with
  $m^\star=m(Q)$, and the positivity of `f`, which the paper's $\log f$ needs, is a hypothesis.
- `params_bounds`: for `β₀ ≥ 1`, the five sequences `Lift.beta β₀`, `Lift.duelLength β₀`, `Lift.numDuels β₀`,
  `Lift.numMeanDuels` and `Lift.maxSamples β₀` are non-decreasing on the integers `j ≥ 1`, and for these `j`:
  $T_j\ge3$, $T_j\le2e^{\beta_0}j^{1/16}$, $j/\beta_j\le m_j\le4j$ and $V_j\le32e^{\beta_0}j^{17/16}$.
  Differences with `lem:params`: none.
- `price_lower`: let `X ≥ 1`, `k` a natural number and `π` a family in $\mathcal M_k$ that is consistent at the batch
  ends, on the instances of `F`, for every grid of `longGridClass K X`. If `(ν a, m⋆)` is a regular pair and
  $\mathcal K_a>0$, then `classPriceFactor F π ν a X` is at least $X^2$ if `k ≤ 1`, $X$ if `k = 2` and `1` if
  `k ≥ 3`. Differences with `thm:price`(i): none but the form.
- `price_upper`: let `X ≥ 1`, `box` optimal on `F`, `β₀ ≥ 1` and `ε > 0`. The families `liftZeroFactor e box β₀ X ε`
  (in $\mathcal M_0$ and in $\mathcal M_1$), `liftTwoFactor e box β₀ X ε` (in $\mathcal M_2$) and
  `liftThree e box β₀` (in $\mathcal M_3$) are consistent at the batch ends for every grid of `longGridClass K X`
  and, for the same `ν` and `a` as in `price_lower`, their `classPriceFactor` is at most $(1+\varepsilon)X^2$,
  $(1+\varepsilon)X$ and `1`. Differences with `thm:price`(ii): none but the form.

In the statements below, a seed `u` and stacks `X` have the law of decision 19, and "for `j` (or `k`) large" is
uniform in everything that is quantified after it.

- `chain_law`: for a box, `β₀ ≥ 1`, an instance `ν`, arms `c ≠ d` and a level `j ≥ 1`, the pairs (number of pulls
  of `c`, verdict) of the duels `κ = 0, 1, …` of the chain `(c, d)` are independent, and each has the law of
  $(N,\mathbb 1(N\le T_j/2))$, where $N$ is the number of pulls of the arm `0` in $T_j$ rounds of the box on
  $(\nu_c,\nu_d)$. This is `lem:chain`(i).
- `chain_samples`: for the same data, all `u` and `X` and every `n`, let `r` be the number of pulls of `c` in the
  first `n` duels. These duels read `r` elements of the stack of `c` and $nT_j-r$ of the stack of `d`, both at
  most $nT_j$, and their numbers of pulls are the same for all stacks that have the same first `r` and
  $nT_j-r$ elements. Differences with `lem:chain`(ii): the last claim says "the first elements" without the
  definition of a chain.
- `chain_cost_mono`: $\xi_j(c,d)$ is non-decreasing on `j ≥ 1`. This is `lem:chain`(iii).
- `votes`: for `κ₀ ≥ 1` there is a real `b₀` such that, for `b ≥ b₀`, $\eta=b^{-1/2}$, integers `j ≥ 1` and
  $m\ge(1+2\eta)j/b$ and `4m` independent Boolean variables, each true with the same probability
  $q\le4\kappa_0be^{-b}$: at least $(1-\eta)m$ of the first `m` are true with probability at most
  $e^{-(1+\eta/4)j}$, at least `2m` of the `4m` with probability at most $e^{-3j/2}$, and more than $\eta m$ of
  the first `m` with probability at most $e^{-m/(2b)}$. Differences with `lem:votes`: none.
- `one_duel`: for a box logarithmic on `F` and `P, Q ∈ F` of different means, there is `κ₀ ≥ 1` such that, for
  every `β₀ ≥ 1`: for `j ≥ 1`, the event that "$N\le T_j/2$" and "$m(P)<m(Q)$" are not equivalent has probability
  at most $4\kappa_0\beta_je^{-\beta_j}$; and for `j` large, the three bounds of `votes` with $b=\beta_j$,
  $\eta=\eta_j$, $m=m_j$ hold for the number of such events among $4m_j$ independent copies of $N$.
  Differences with `lem:oneduel`: `κ₀` does not depend on `β₀`, which the paper says too; the second claim is
  about copies of $N$, on any probability space, instead of the runs themselves.
- `errors`: for a box logarithmic on `F`, an instance `ν` of laws of `F` and `j` large, `wrongVote`,
  `wrongVerdicts` and `atypicalCost` have probabilities at most $K^2e^{-3j/2}$, $K^2e^{-(1+\eta_j/4)j}$ and
  $e^{-j^{1/3}}$. Differences with `lem:errors`: none.
- `gain_size`: let `D` be an admissible schedule on a grid and `Ψ` a guard, with confidences that tend to 0, or a
  strong guard; let `b` be constants as in decision 21. For `k` large, outside `guardFailure` at the level
  $i_k$, the size of the test of `c` against `o` is $S_{i_k}(c,o)$ for all arms `c` of positive gap and `o` of
  gap 0. This is `lem:gain`(i).
- `gain_summable`: for a guard `Ψ`, the same `b` and an integer `A ≥ 1`, the series of $V_{Aj}$ times the
  probability of `guardFailure` at the level `j` converges. This is `lem:gain`(ii).
- `gain_rejection`: for a guard `Ψ` and an instance `ν`, there are $0<\eta\le1/4$ and a real $C_1$ such that, for
  every logarithmic box, `β₀ ≥ 1` and admissible schedule with confidences that tend to 0 or any confidences if
  `Ψ` is strong, for `k` large, `wrongRejection` has probability at most
  $C_1\exp(-(1+\eta\varphi_k+\eta_{i_k}/4)i_k)$. This is `lem:gain`(iii).
- `service`: for a run of `Lift` (decision 20) with (S1)–(S2) from `k₀` on, and `k ≥ k₀`: some round
  $t\in(s_k,s_{k+1}]$ has a level at least $i_{k+1}$ and every count at $s_{k+1}$ is at least the target at the
  level of `t`; the leader at $s_k$ and the arms not rejected at $s_k$ have at least $V_{i_{k+1}}$ samples at
  $s_{k+1}$; every arm has at least $2m_{i_{k+1}}$. Differences with `lem:service`: none but the form.
- `wrong_leader`: for such a run and `k ≥ k₀ + 1`, if the leader at $s_k$ has a positive gap, then `(u, X)` is in
  `wrongVote` at the level $i_k$ or $i_{k-1}$, or in `wrongRejection` at the level $i_{k-1}$ with the confidence
  $\varphi_{k-1}$. Differences with `lem:leader`: none but the form.
- `planning`: in the setting of `schedule_transfer`, with constants `A`, `k₀` of (S1)–(S2) and an arm `a` of
  positive gap: for `k` large and every run of `Lift`, if the leaders at $s_{k-1}$ and $s_k$ have gap 0 and
  `(u, X)` is in neither `atypicalCost` nor `B₄` for every level `j` with $i_{k-1}\le j\le Ai_k$, then for every
  $t\in(s_k,s_{k+1}]$ the target of `a` at the level of `t` is at most $m(\bar\xi+3)$ at this level.
  Differences with `lem:plan`: none but the form.
- `maximal_lln`: for i.i.d. integrable variables of mean `v ≥ 0` and `c, ζ > 0`, the probability that some `n ≤ cL`
  has $S_n>(cv+\zeta)L$ tends to 0 as the real `L` tends to infinity. Differences with `lem:lln`: none.
- `box_lower`: for a box logarithmic on `F` and `P, Q ∈ F` with $m(P)<m(Q)$, the liminf of $E[N_1(T)]/\log T$ on
  the instance `(P, Q)` is at least $1/$`dInf F P m(Q)`, and this `dInf` is positive. Differences with
  `lem:boxlower`: none.
- `levels_three`: for a numbering `e` of `K ≥ 2` arms, any box and `β₀ ≥ 1`, the family `liftThree e box β₀` is in
  $\mathcal M_3$. On every grid with eventually bounded ratios and long batches, the four sequences `threeEnds g`
  form a schedule that is admissible for `K` and `β₀`, and their level at the round $t_\ell$ is
  $\lceil\log t_{\ell+2}\rceil$ for every $\ell\ge1$. Differences with `lem:levels`(i): none but the form.
- `levels_two_factor`: for `X ≥ 1` and `ε > 0`, `liftTwoFactor e box β₀ X ε` is in $\mathcal M_2$. On every grid with
  long batches and limsup of the ratios at most `X`, `twoEnds g X ε` is an admissible schedule whose level at
  $t_\ell$ is $\lceil(1+\varepsilon)X\log t_{\ell+1}\rceil$ for $\ell\ge1$. This is `lem:levels`(ii).
- `levels_zero_factor`: for the same `X` and `ε`, `liftZeroFactor e box β₀ X ε` is in $\mathcal M_0$. On every grid
  with limsup of the ratios at most `X`, without a condition on the batches, the schedule without future ends of
  constant factor `X` is admissible and its level at `t`, divided by $\log t$, tends to $(1+\varepsilon)X^2$. This
  is `lem:levels`(iii).
- `levels_zero`: for `ε > 0`, `liftZero e box β₀ ε` is in $\mathcal M_0$. For every `x ≥ 1` and every grid whose
  ratios tend to `x`, the schedule without future ends, whose factors are the ratios of the doubled grid, is
  admissible and the limsup of the level at `t` over $\log t$ is at most $(1+\varepsilon)x^2$. This is
  `lem:levels`(iv). `levels_zero_guard`: the same for `liftZeroGuard e box β₀ Ψ`, `Ψ` a guard of some class, with
  `ε = 0`, confidences `1` and the bound $x^2$. This is `lem:levels`(v).
- `levels_two_guard`: for `Ψ` a guard of some class, `liftTwoGuard e box β₀ Ψ` is in $\mathcal M_2$. For every
  `x ≥ 1` and every grid with long batches whose ratios tend to `x`, `forecast g` is an admissible schedule, its
  confidences tend to 0 and its level at $t_\ell$ over $\log t_\ell$ tends to $x^2$. This is `lem:levels`(vi).
- `guard_bounded`: the set of the probability measures on $[0,1]$ of mean smaller than 1 has a strong guard.
  `guard_heavy_tails`: for `γ, D > 0`, so does the set of the probability measures with
  $\int|y|^{1+\gamma}dP\le D$ and mean smaller than $D^{1/(1+\gamma)}$. Together they are `prop:guards`(a).
- `guard_gaussian`: the set of the Gaussian laws of positive variance has a guard and is fragile. This is
  `prop:guards`(b).
- `guard_exp_family`: let `ρ` be a measure on the reals for which the identity is not almost everywhere constant,
  and `Θ` a non-empty open order-connected set of reals at which $e^{\theta y}$ is `ρ`-integrable. The set `F` of the
  normalised laws $e^{\theta y}\rho(dy)$, $\theta\in\Theta$, has a guard. If `Θ` is bounded below, or if the
  support of `ρ` has a least element of positive mass, `F` has a strong guard. If neither holds, `F` is
  fragile. Differences with `prop:guards`(c): none but the form (decision 22).
- `ends_no_end`: for `K ≥ 2` arms, `0` is the least element of `exactFutureEnds` for the class of `guard_bounded`,
  and for the one of `guard_heavy_tails` for all `γ, D > 0`. `ends_gaussian`: `2` is its least element for the
  Gaussian laws of positive variance. These are `cor:ends`(i) and (ii).
- `ends_exp_family`: let `ρ` be non-zero with an open set of reals at which $e^{\theta y}$ is integrable, and let
  `Θ` be a non-empty open order-connected subset of it. For `K ≥ 2` arms and the same `F`, the least element is
  `0` if one of the two conditions of `guard_exp_family` holds, and `2` if neither does. Differences with
  `cor:ends`(iii): none but the form (decision 22).
- `pair_box`: let `box` be logarithmic on `F`, `P, Q ∈ F` with $m(P)<m(Q)$, `LP` and `LQ` measurable sets of samples
  of each size, typical for `P` and for `Q`, `β₀ ≥ 1`, $0<\zeta<$ `dInf F P m(Q)`, $0<\delta<1$ and `k₀ ≥ 1` such
  that each phase $k\ge k_0$ has at least
  $2\lceil\sqrt j\,\rceil+\lceil(1+\delta)j/\zeta\rceil+j^2+V_j$ rounds, $j=j_{k+1}$. Then
  `pairBox box LP LQ β₀ ζ δ k₀` is logarithmic on `F`, and its rate at `(P, Q)` is at most $(1+\delta)^2/\zeta$.
  Differences with `lem:pairbox`: none but the form (decision 26).
- `unlift`: let `g` be a grid for two arms whose ratios tend to `x > 1`, `π` logarithmic on `g` for `F`, `ℓ₀ ≥ 1` with
  $t_{\ell+2}-t_{\ell+1}\ge t_{\ell+2}/2$ for $\ell\ge\ell_0$, and `n₀ ≥ 1` such that
  $\lceil e^{n+1}\rceil-\lceil e^n\rceil\ge4m'_{n+1}t_{\ell(n+1)+1}$ for $n\ge n_0$. Then `unliftBox g π ℓ₀ n₀` is
  logarithmic on `F` and, for all `P, Q ∈ F` with $m(P)<m(Q)$, its rate at `(P, Q)` is at most $1/x$ times the limsup
  over $\ell$ of $E[N_1(t_\ell)]/\log t_\ell$ for `π` on `(P, Q)`. Differences with `lem:unlift`: none but the form
  (decision 27).
- `families_bounded`: let `F` be the set of the probability measures on $[0,1]$ with mean smaller than 1. For all
  `P, Q ∈ F` with $m(P)<m(Q)$, `(P, m(Q))` is a regular pair of `F`. Some learner for two arms satisfies `IsIMED`, and
  every learner for two arms that satisfies it is an optimal box on `F`. Differences with `cor:families`(a): none
  but the form (decisions 28 and 29).
- `families_exp_family`: let `ρ` be a non-zero measure on the reals, for which the set of the $\theta$ such that
  $e^{\theta y}$ is integrable is open and not empty, and `F` the set of the normalised laws $e^{\theta y}\rho(dy)$
  for these $\theta$. The same claim on the pairs holds. For every kernel `ν` of laws of `F` on a finite type, every
  arm `a` of positive gap and every arm `o` of gap 0, `dInf F (ν a) m⋆` $=\mathrm{KL}(\nu_a,\nu_o)$. Some learner for
  two arms always pulls an arm of largest `expFamilyIndex ρ` with the level $\log t+3\log\log t$ at
  $t=\max(n,3)$, and every such learner is an optimal box on `F`. Differences with `cor:families`(b): none but the form
  (decisions 22, 28 and 29).
- `families_gaussian`: the same for the set `F` of the Gaussian laws of positive variance, with
  `dInf F (ν a) m⋆` $=\frac12\log(1+\Delta_a^2/\mathrm{Var}(\nu_a))$ and the index `chkIndex`. Differences with
  `cor:families`(c): none but the form (decisions 28 and 29).
- `families_heavy_tails`: for `γ, D > 0`, the claim on the pairs for the set `F` of the probability measures with
  $\int|y|^{1+\gamma}dP\le D$ and mean smaller than $D^{1/(1+\gamma)}$. Some learner for two arms always pulls an arm of
  largest `kinfIndex` for the class without the condition on the mean and the threshold
  $\log t+2\log\log t+2\log(1+N_a)+1$ at $t=\max(n+1,3)$, and every such learner is an optimal box on `F`.
  Differences with `cor:families`(d): none but the form (decisions 28 and 29).
- `families_transfer`: let `F` be one of these four sets, for some `ρ` as above in the second case and some `γ, D > 0`
  in the fourth one, `box` optimal on `F`, `β₀ ≥ 1`, `K ≥ 2` arms, `ν` an instance of laws of `F` and `a` an arm of
  positive gap. Then the three claims of `main_optimal_box` hold. Differences with the sentence of `cor:families`: none
  but the form (decision 30).

### Definitions

The definitions of this paper, read back from Lean alone:

- `kinfIndex F g n h a`: `∞` if the arm `a` is not in the history `h` of `n` rounds. Otherwise, with `N` its number of
  pulls and `P` the uniform law on its `N` rewards, the supremum in `[-∞, ∞]` of the reals `μ` such that
  `N · dInf F P μ ≤ max(g n N, 0)`.
- `expFamilyIndex ρ ℓ n h a`: `∞` if `a` is not in `h`. Otherwise, LMLExplore's upper confidence level of the
  exponential family of `ρ`, at the empirical mean of `a` and for the budget `max(ℓ n / N, 0)`.
- `chkIndex n h a`: `∞` if `a` has less than 3 pulls in `h`. Otherwise, with `m` and `v` the mean and the variance of the
  uniform law on its `N` rewards, `m + √v · √(n^{2/(N-2)} - 1)`.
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
- `exactFutureEnds α F`: the natural numbers `k` for which one family `π` in `𝓜_k`, for the arms `α`, satisfies,
  for every real `x ≥ 1`, every grid with long batches whose ratios tend to `x`, every instance `ν` of laws of
  `F` and every arm `a` of positive gap: `E[N_a(t_ℓ)] / log t_ℓ` tends to `x² / dInf F (ν a) m⋆`, in `[0, ∞]`.
- `stackLearner P f`: a seed `u` of law `P` is drawn once; at the round `n`, the arm is `f n` of `u`, of the rewards of
  each arm in the order of its pulls before `n`, followed by zeros, and of the counts before `n`.
- `SampleSets.IsTypical L P`: the probability that `n` independent samples of `P` are in `L n` tends to 1, and for every
  probability measure `R` and every finite `c < KL(P, R)`, the probability for `n` samples of `R` is at most
  `e^{-c n}` for `n` large.
- `pairBox box LP LQ β₀ ζ δ k₀`: with `j_k = ⌈(1 + δ)^k⌉`, it pulls the arm `0` in the rounds `n < ⌈e^{j_{k₀}}⌉`. At a
  round with `⌈e^{j_k}⌉ ≤ n < ⌈e^{j_{k+1}}⌉` and `j = j_{k+1}`: an arm with less than `⌈√j⌉` pulls is pulled, the arm `0`
  first. If the first `⌈√j⌉` rewards of the two arms are in `LP` and `LQ`, the arm `0` is pulled up to
  `⌈(1 + δ) j / ζ⌉` pulls, then the arm `1` up to `j²`; if these rewards are in `LP` and `LQ`, the arm `1` is pulled. If
  one of the two conditions fails, it pulls the arm of the first unknown element that `4 m_j` duels of `box` need; if
  there is none, the arm `1` if more than `2 m_j` verdicts say that the arm `0` is worse, and the arm `0` otherwise.
- `unliftBox g π ℓ₀ n₀`: it pulls the arm `0` in the rounds `m < ⌈e^{n₀}⌉`. At a round with `⌈e^n⌉ ≤ m < ⌈e^{n+1}⌉` and
  `j = n + 1`: it pulls the arm of the first unknown element that `m'_j` runs of `π` of length `t_{ℓ(j)+1}` need. If
  there is none, it pulls the arm `1` if at least `(1 - η'_j) m'_j` verdicts say that the arm `0` is worse, the arm `0`
  if at least `(1 - η'_j) m'_j` say the contrary; otherwise it does the same with `4 m'_j` runs, and then pulls the arm
  `1` if more than half of the verdicts say that the arm `0` is worse, and the arm `0` otherwise. The verdict of a run
  is that the arm `0` is worse if at most half of the actions in the batch `ℓ(j) + 2` of the same run, continued with
  rewards `0`, are the arm `0`.

## Plan of the next pull requests

Done: `thm:main`, `cor:equiv`, `thm:lower`, `prop:regular`, `prop:pair`, `thm:between`, `prop:free`,
`thm:schedule`, `thm:exact`, `thm:price`, `lem:params`, `lem:chain`, `lem:votes`, `lem:oneduel`, `lem:errors`,
`lem:gain`, `lem:service`, `lem:leader`, `lem:plan`, `lem:lln`, `lem:boxlower`, `lem:levels`, `prop:guards`,
`cor:ends`, `lem:pairbox`, `lem:unlift`, `cor:families`.

Every result of the paper is frozen: no other statement is planned.

`def:medians` has no Lean definition: it is the learner of the proof of `prop:free`, which no statement names.

## Notes on the proofs

- `thm:lower` (`Incognita/P019/LowerBound.lean`): the steps 1 to 3 are the paper's
  (`exists_tendsto_measureReal_lt_sum_llr`, `exists_tendsto_measureReal_inter_le`,
  `exists_tendsto_measureReal_counts_le`, `eventually_measureReal_count_le`). The event $E_\ell$ is
  $\{t_{\ell+2}\le2N_a(t_{\ell+2})\}$, on the count since the first round instead of the count in batch
  $\ell+2$, so the case $t_{\ell+2}<2t_{\ell+1}$ of Step 4 needs no separate argument.
- `prop:regular` (`Incognita/P019/RegularPairs.lean`): the paper's proofs, with the common step in
  `exists_close_of_curve`. In (ii), neither the continuity of the mean nor the hypothesis that $\Theta$ is
  an interval is used. The value in (iii) is P007's `kinf_gaussian`.
- `prop:free` (`Incognita/P019/BlockLeader.lean`, `Incognita/P019/FiniteMeans.lean`): the three steps are
  the paper's (`le_pullCount_of_explore`; `exists_blockLeader` and `eventually_streamMeasure_leader_le`;
  `integral_pullCount_le_add_tsum`), for a simpler learner than that of `def:medians`, which the frozen
  statement does not fix. The leader is the arm that beats the most arms by a majority of the votes of
  the blocks, instead of the arm with the largest median. It is computed at every end of $g$, not on the
  thinned grid $(r_k)$, and the errors are summed over the rounds instead of the periods. The target is
  $v(n)=q(n)^2\lfloor\log_2n\rfloor$, with integers $q\to\infty$, $q^2\le\omega/4$, and
  $q(\lfloor s/2\rfloor)\lfloor\log_2\lfloor s/2\rfloor\rfloor$ blocks of $q(\lfloor s/2\rfloor)$ samples
  at the end $s$.
- `thm:between`(iii) (`Incognita/P019/OneSidedLearner.lean`, `Incognita/P019/ThreeLaws.lean`): a direct
  proof, which uses neither (i) nor `prop:pair`. The learner (`exists_algorithm_of_oneSided`) is the one
  of `prop:free` with another leader, the arm with the largest sample, and about
  $(1+\varepsilon)\frac xD\log n$ samples at the round $n$, $D=\log\frac1{1-h}$; its errors have a finite sum.
  The paper takes $\varepsilon=0$ and treats $x=1$ apart; with $\varepsilon>0$ one learner serves every $x\ge1$,
  and the sequential grid gives the box. Both lower bounds use the one alternative $(Q_h,\delta_{1/2})$:
  LMLExplore's Lai–Robbins bound for a box (`inv_klDiv_le_sequentialConstant`, a case of `lem:boxlower`),
  and P012's `single_confusing_bound` on the grid (`div_klDiv_le_gridConstant`).
- `thm:between`(i) and (ii) (`Incognita/P019/Between.lean`): the paper's proofs. For $x=1$, the passage from the batch
  ends to all the rounds is proved for every limit $x$ (`limsup_div_log_le_of_ends`), with the factor $x$.
- `lem:params` (`Incognita/P019/DuelParams.lean`): the monotonicity of $m_j$ compares $\beta_i$ and $\beta_j$,
  $i\le j$, by the factor $\theta=(j/i)^{1/16}$, with $\theta^2\le j/i$, instead of a logarithmic derivative.
- `thm:price`(i) (`Incognita/P019/PriceLower.lean`): the learner is run on one grid, the limit grid of P014
  (`P014.exists_doubling_frequently`), instead of the paper's finite sequences of ends. At infinitely many
  $\ell$, its count at $t_\ell$ is that of a grid that doubles from $\ell$ on, which contradicts
  `lower_liminf`. For $k\ge3$, `lower_limsup` on any grid of the class.
- `thm:exact`(iii) (`Incognita/P019/FragileGrid.lean`, `FragileStage.lean`, `ExactFragile.lean`): the steps are
  the paper's, with three differences. (1) The stages are finite sets of ranks, as in P014, instead of
  finite sequences of ends: after the $n$-th rank of the set the exponent is $x+1/n$, and the index $i$ is
  chosen after this excess (`exists_grid_frequently_of_excess`). (2) The change of measure is that of `thm:lower`,
  with error terms that depend neither on the grid nor on the learner
  (`exists_tendsto_forall_measureReal_counts_le`), and the decision of Step 4 is read on the count of the arm
  up to $t_{\ell+2}$. (3) The first claim uses $f(t)=e^{\sqrt{\log t}}$ instead of $(\log t)^2$, which vanishes at
  $t=1$, and $\mathcal K_c>0$ comes from `inv_klDiv_le_sequentialConstant` (`dInf_ne_zero_of_box`).
- `lem:chain` (`Incognita/P019/DuelLaw.lean`): a chain is LMLExplore's round restarted on the unread entries
  of a table (`exists_duelShape`), and the independence is `ProbabilityTheory.iIndepFun_comp_restartPoint`,
  instead of the paper's induction on the number of duels. The law of a duel is that of the numbers of pulls in
  LML's array model.
- `lem:votes` (`Incognita/P019/Votes.lean`): the paper's union bound for (i) and (ii). For (iii) the same bound,
  $2^mq^{\eta m}\le e^{-m}\le e^{-m/(2b)}$, replaces Hoeffding's inequality.
- `lem:oneduel` and `lem:errors` (`Incognita/P019/DuelErrors.lean`): the paper's proofs. In the
  second claim of `one_duel`, the numbers of pulls are only almost everywhere measurable (`HasLaw`), so its
  proof uses `exists_votes_le` and not `votes`. With $m(\nu_c)<m(\nu_d)$, `eventually_votes_le` gives the
  vote of $4m_j$ duels for the chains $(c,d)$ and $(d,c)$ (used for $\mathcal B^1_j$), at least $(1-\eta_j)m_j$
  wrong verdicts among $m_j$ for $(d,c)$ (for $\mathcal B^2_j$), and more than $\eta_jm_j$ for $(c,d)$ (for
  $\mathcal B^3_j$). The three exponents of $\mathcal B^3_j$ are compared with $j^{3/8}$
  (`exists_exponents_atypical`), then with $j^{1/3}$.
- `lem:lln` (`Incognita/P019/MaximalLln.lean`): from `Incognita.tendsto_measure_exists_mul_add_lt_sum_range` (see the
  table).
- `lem:boxlower` and `lem:gain`(i) (`Incognita/P019/GuardSize.lean`): the paper's proofs. The $o(1)$ of Step 2 is a
  margin $\delta>0$: for some $L<1/\mathcal K(\nu_c,m^\star)$, $\varphi_k+\delta\le c_{c,o}L$ for $k$ large
  (`exists_guard_margin`).
- `lem:service` and `lem:leader` (`Incognita/P019/LiftRuns.lean`): the paper's proofs, after the equivalence of
  decision 11. A condition of `Lift` that is true on one of the two stacks bounds the samples that its duels read
  by the counts, so the duels are the same on the other one (`duelPulls_congr`, from `chainCost_congr`).
- `lem:plan` (`Incognita/P019/Planning.lean`): the paper's proof. Step 2 uses $\xi_j\le T_j$ instead of the
  logarithmic bound (`eventually_numMeanDuels_mul_le`, in `DuelParams.lean`).
- `lem:gain`(ii) (`Incognita/P019/GuardGain.lean`): the paper's proof. The size of the test is replaced by each
  of its at most $V_j$ possible values, and (G1) is applied to each one.
- `lem:gain`(iii) (`GuardGain.lean`): the change of law is made on the disjoint events "the size of the test is $n$",
  each of which depends on $n$ samples of the rejected arm and $V_j$ samples of the others
  (`mul_measure_iUnion_le_of_le_prod`), and not with a stopping time.
- `thm:schedule` (`Incognita/P019/ScheduleTransfer.lean`): the paper's steps, on the runs for given seeds and stacks,
  then `Learning.lintegral_hist_mixture` for the expectation. Three differences. (1) Step 2 counts the rounds of all the
  periods $k$ in which $\mathcal B^1_{i_k}\cup\mathcal B^1_{i_{k-1}}\cup\mathcal R_{k-1}$ occurs, instead of those whose
  leader is $a$; by `wrong_leader` these events contain the wrong leaders. (2) The events are replaced by measurable
  ones of the same probability (`toMeasurable`), so their measurability is not proved. (3) Without a guard,
  $\mathcal B^4_j$ is empty (`exists_guardFailure`).
- `lem:levels` (`Incognita/P019/LiftInfo.lean`, `Levels.lean`, `LevelsDoubling.lean`): the paper's steps, with two
  lemmas of admissibility, one for the schedules in which every end is a decision end (`isAdmissible_of_batch`) and one
  for the schedules on the doubled grid (`isAdmissible_uninformed`). The second one treats (iii), (iv) and (v)
  together: the factors tend to $x$, the ratios of the doubled grid are at most $x+o(1)$, and $\varepsilon>0$ or
  $\varphi>0$. In the three cases it gives the limit $\lambda_t/\log t\to(1+\varepsilon)x^2$
  (`tendsto_uninformedLevel_div`), a little more than the upper limits of (iv) and (v).
- `thm:main`(i), (ii) and `thm:exact`(i), (ii) (`Incognita/P019/MainUpper.lean`): the paper's proofs. The constant
  $C_a$ can be $\infty$ in `limsup_ofReal_div_le`, so its finiteness is not needed.
- `thm:main`(iii) and `thm:price`(ii) (`Incognita/P019/OptimalBox.lean`): the paper's proofs. The upper bounds on all
  the instances of the class and $C_a<\infty$ (`boxConstant_lt_top`) give counts $O(\log t_\ell)$, so consistency at
  the batch ends, and then `lower_liminf` and `lower_limsup` apply.
- `cor:equiv` (`Incognita/P019/Equivalence.lean`): (b) is `main_no_end` with $\varepsilon=1$. For the converse, the
  learner of (b) for $K=2$ is run on the sequential grid, whose ratios tend to 1.
- `families_transfer` (`Incognita/P019/FamiliesTransfer.lean`): the pairs are regular by `regular_convex`,
  `regular_family` and `regular_gaussian`. For (a) and (d), one lemma treats the laws of mean smaller than $M$ of a
  convex class that contains $\delta_M$. Its parts on the classes and the pairs are also parts of the four other
  statements of `cor:families`.
- `families_bounded` (`Incognita/P019/ImedBounded.lean`): the bound of [HT15] is P004's `imed_limsup`, with the
  information constant over the laws on $(-\infty,1]$. It is equal to the one over the laws on $[0,1]$ of mean smaller
  than 1 (`dInf_unitLaws_mean_lt_one`): the map $x\mapsto\max(x,0)$ sends a competitor to a competitor with a larger mean
  and a smaller divergence (data processing), and the image $\delta_1$ has an infinite divergence.
- `families_exp_family` (`Incognita/P019/KlucbExpFamily.lean`): the bound of [CGMMS13] is proved at the first order only,
  by LMLExplore's argument for its own level (`KLUCBFam.integral_pullCount_eventually_le`), for a level $\ell$ and a rule
  on the ties that are general. The level has to be non-decreasing, with $\sum_te^{-\ell(t)}<\infty$ and
  $\ell(t)/\log t\to1$: the underestimation of the better arm costs at most
  $e^{-\ell(t)}/d(\mu_b-\varepsilon,\mu_b)$ at the round $t$.
- `ends_exp_family` (`Incognita/P019/FutureEnds.lean`): the upper bounds are `exact_strong_guard` and `exact_guard` for the
  box KL-UCB, with the lower bound of `thm:lower`; `exact_fragile` excludes $k=0$ and $k=1$. If $\rho$ is a point mass
  (which `guard_exp_family` excludes), the class has one law and $k^\star=0$.
- `families_gaussian` (`Incognita/P019/SampleVariance.lean`, `ChkGaussian.lean`): the bound of [CHK18] is proved at the
  first order only, for any rule on the ties. For $s$ samples of $\mathcal N(\mu,\sigma^2)$ of mean $\bar X$ and standard
  deviation $S$, $\bar X$ is independent of $S$ (Fisher). Given $S$, the Gaussian tail of $\bar X$ and
  then $\mathbb E e^{-\lambda sS^2}=(1+2\lambda\sigma^2)^{-(s-1)/2}$ give
  $\mathbb P(\mu-\bar X\ge\varepsilon+xS)\le e^{-s\varepsilon^2/(2\sigma^2)}(1+x^2)^{-(s-1)/2}$, without a power of $s$. For
  the width $x=\sqrt{t^{2/(s-2)}-1}$ the last factor is $t^{-1-1/(s-2)}$, whose sum over $t$ is at most $s-1$: the better
  arm is underestimated in a bounded expected number of rounds.
- `ends_gaussian` (`ChkGaussian.lean`): the paper's proof, by `isLeast_exactFutureEnds_two`, with `guard_gaussian`.
- `prop:guards`(b) (`Incognita/P019/GuardGaussian.lean`): the paper's proof, with the constant 1 in (G1).
- `prop:guards`(a), laws on $[0,1]$, and (c) (`Incognita/P019/GuardTilt.lean`, `GuardExpFamily.lean`): one guard for
  both, $\Psi(y;z)=q(\bar z)\,n\,(1+\bar z-\bar y)$ if $\bar y<\bar z$ and $0$ otherwise. For $[0,1]$ the weight is
  $q(x)=1+\log\frac1{1-x}$, without the paper's condition that the samples are in $[0,1]$. In (G2), $R'$ is an
  exponential tilt of $R$ in both cases, instead of the density $1+s(r-y)$ for $[0,1]$. The deviations are Chernoff's
  bound of LMLExplore. For (c) the weights are $1$ (a guard), $1+\theta-\inf\Theta$, and
  $1+\psi(\theta)-\theta y_0-\log\rho\{y_0\}$ for an atom at the least element $y_0$ of the support, as functions of the
  mean (`exists_weight`).
- `prop:guards`(a), heavy tails (`Incognita/P019/HeavyTailsEstimator.lean`, `GuardHeavyTails.lean`): the paper's proof,
  with three differences. (1) The guard looks at one level $\tau_n=n^{1/(8(1+\gamma))}$ of the clamp $\chi_\tau$: for
  $t\le\tau$ and every sample, the means of $\chi_t$ and $\chi_\tau$ differ by at most the mean of
  $|\chi_\tau|^{1+\gamma}$ divided by $t^\gamma$, so there is no union bound over the levels. (2) The truncated moment is
  $\Phi_\kappa=|\chi_\kappa|^{1+\gamma}$. (3) In $R'=(1+s(v_0+l(\int\Phi_\kappa dR-\Phi_\kappa)))R$, the coefficient $l$
  comes from the covariance of $\Phi_{\kappa_1}$ and $\Phi$ at one fixed $\kappa_1$, which is at most that of
  $\Phi_\kappa$ and $\Phi$ for $\kappa\ge\kappa_1$: the moment of $R'$ is at most $D$, and not equal to it.
- `prop:guards`(c), fragility: with $Q=G=P_{\theta_1}$ and $P_i=P_{\theta_1-1-i}$, both limits follow from
  $A(1+m(P_{\theta_1})-m(P_\theta))\le\mathrm{KL}(P_\theta,P_{\theta_1})$ for $\theta$ small, for every $A$
  (`exists_forall_mul_le_klDiv`). If the means are bounded below, a bounded divergence would make their infimum $L$ an
  atom and the least element of the support, by dominated convergence in $\int e^{\theta(y-L)}d\rho$.
- `lem:pairbox` (`Incognita/P019/StackRuns.lean`, `PairBoxCosts.lean`, `PairBoxRate.lean`): the paper's steps, with
  three differences. (1) Step 1 has one sum instead of two: in a phase with a wrong leader, the count of the worse arm
  is at most the end of the phase, and this case is one term of the cost of the phase. (2) The phases do not have to be
  long enough for the points 1 to 3, so the proof does not use the condition on $k_0$. (3) In Step 4 the variance of
  $D'_j$ is replaced by `measureReal_sum_duelPulls_le` (Hoeffding's inequality):
  $\mathbb E[D'_j\mathbf 1(\Gamma_j)]\le v\,\mathbb P(\Gamma_j)+V_j\,\mathbb P(D'_j\ge v)$ with $v=4m_j(\xi_j+1)$.
- `cite:Ram26-thm6` and `prop:pair` (`Incognita/P019/TypicalSets.lean`, `SequentialConstant.lean`): the typical sets
  compare the empirical means of the first $r_n$ functions of a countable family of bounded step functions with their
  expectations, instead of the frequencies of the sets of a countable algebra. By the Donsker–Varadhan formula, for all
  laws $P$, $R$ and every $c<\mathrm{KL}(P,R)$, one function $\varphi$ of the family satisfies
  $c<\int\varphi\,dP-\log\int e^\varphi dR$, and Markov's inequality for $e^{\sum_i\varphi(y_i)}$ gives the bound
  under $R$. Then $\delta\to0$ and $\zeta\to\mathcal K(P,m(Q))$ in `pair_box`.
- `lem:unlift` (`Incognita/P019/Unlift.lean`): the paper's steps, with three differences. (1) The verdict is a function
  of the samples read, with the other rewards set to $0$; `identDistrib_action_truncate` gives its law. (2) The count
  in a phase of level $j$ is at most $c_1j$ outside two events whose total cost is at most $\varepsilon$, for every
  $\varepsilon>0$ and $j$ large, so the sum over the phases is at most $\varepsilon\log t+O(1)$. (3) In a phase too
  short for the trials, a count is at most the end of the phase, so the proof does not use the condition on $n_0$. It
  does not use $\ell_0\ge1$, $n_0\ge1$ or that $F$ is a class either.

## Open problems

- The optimal boxes of Corollary `cor:families` are IMED, KL-UCB and the policies of two papers, whose
  bounds are cited results. Those of IMED, KL-UCB and the policy of [CHK18] are in Lean (`families_bounded`,
  `families_exp_family`, `families_gaussian`); the proof of `families_heavy_tails` needs that of [AJK21]. By
  `isOptimalBox_of_eventually_le`, it is enough to bound $\mathbb E N_a(T)$ on the two-armed instances.
- `ends_no_end` follows from `isLeast_exactFutureEnds_zero`: for the laws on $[0,1]$ with `families_bounded` and
  `guard_bounded`, and for the heavy tails with `guard_heavy_tails`, once `families_heavy_tails` is proved.
- `families_heavy_tails` also needs that `kinfIndex (momentLaws γ D)` is measurable. P005 proves it for its class
  (`Incognita/P005/WellDefined.lean`).
- No node read so far was found ambiguous or false.
