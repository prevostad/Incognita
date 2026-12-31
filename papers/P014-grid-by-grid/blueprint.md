# Blueprint of P014-grid-by-grid

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 38 results to freeze (theorems, corollaries and lemmas, cited results excepted), the
lemmas of its appendices included. They are frozen over several statements pull requests (AGENTS.md
§6.1, at most about 800 lines of Lean each). The first one (this table's first version) adds the
learners: the algorithm `TwoAhead` (Definition `def:algo`), the informed learners (Definition
`def:informed`) and the uninformed learners (Definition `def:thinned`), with their checks. The second
one adds the classes of grids and the worst-case factors (Definitions `def:price` and `def:groups`),
Assumption `ass:level`, the constants (Definition `def:const`) and the benchmark for any batch lengths
(Definition `def:bench`). The third one adds the last definitions: the plans and Assumption `ass:plan`,
the learner `Prepare`, the learner that sees the grid up to a power, and the sub-grid. None of the three
freezes a statement. The fourth one freezes the seven results on the lower bounds and on any grid:
Theorems `thm:short` and `thm:dichotomy`, Corollaries `cor:critical`, `cor:infinite` and `cor:liminf`,
Lemmas `lem:change` and `lem:typical`. The fifth one freezes the law on the grids with bounded ratios and
the price of information: Theorems `thm:main`, `thm:conv`, `thm:price` and `thm:adapt`, Corollary
`cor:three` and Lemma `lem:member`. The sixth one freezes the regret for any batch lengths, the groups of short
batches and the price of a horizon: Theorems `thm:allgrids`, `thm:groups`, `thm:units` and `thm:horizon`, Corollary
`cor:logbatch`, Lemmas `lem:bench`, `lem:subgrid` and `lem:sees`. The seventh one freezes the explicit bound for
`TwoAhead` and its lemmas: Theorem `thm:explicit`, Corollary `cor:uniform`, Lemmas `lem:service`, `lem:leader`,
`lem:decomp`, `lem:targets`, `lem:tail`, `lem:kdev`, `lem:asym`, `lem:informed` and `lem:thinned`. The eighth one, the last,
freezes the lemmas on `Prepare`: Lemmas `lem:prep-service`, `lem:prep-leader`, `lem:prep-counts`, `lem:prep-bad`, `lem:prep-path`
and `lem:sharing`. Every result of the paper then has its frozen statements. A ninth one adds the claims made in the text that
follows `thm:main`, `thm:horizon`, `thm:allgrids` and `cor:infinite` (entries SC1 to SC4 of `statement-corrections.md`), with no
new definition.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:instance | definition | Incognita.BatchedBandits.unitLaws, Incognita.BatchedBandits.unitBandits, Bandits.gap, Incognita.BatchedBandits.minGap | reused from P006 and LML, except `minGap`, new (`Incognita/BatchedBandits/TwoAheadBound.lean`); $\mathcal P$ = `unitBandits α`, $\Delta_b$ = `gap ν b`, $\underline\Delta$ = `minGap ν` |
| def:kinf | definition | LMLExplore.Bandits.dInf | reused (LMLExplore), as in P006; $\mathcal K_{\inf}(Q,\mu)$ = `dInf unitLaws Q μ`, in `ℝ≥0∞` |
| def:learner | definition | Learning.Algorithm, Learning.trajMeasure, Learning.pullCount | reused (LML), as in P006 |
| def:grid | definition | Incognita.BatchedBandits.Grid, Incognita.BatchedBandits.Grid.ratio, Incognita.BatchedBandits.Grid.logEnd, Incognita.BatchedBandits.Grid.batchOf | reused from P006 |
| def:infomodel | definition | Incognita.BatchedBandits.IsBatched, Incognita.BatchedBandits.InfoModel | reused from P006 |
| def:consistent | definition | Incognita.BatchedBandits.IsConsistentAtBatchEnds | reused from P006 |
| def:algo | definition | Incognita.BatchedBandits.twoAhead, Incognita.BatchedBandits.TwoAhead.next, Incognita.BatchedBandits.TwoAhead.IsInput, Incognita.BatchedBandits.TwoAhead.leader, Incognita.BatchedBandits.TwoAhead.kinfHat, Incognita.BatchedBandits.TwoAhead.IsRejected, Incognita.BatchedBandits.TwoAhead.target, Incognita.BatchedBandits.TwoAhead.IsBelowTarget, Incognita.BatchedBandits.TwoAhead.margin, Incognita.BatchedBandits.bestSampled, Incognita.BatchedBandits.empKinf | new (`Incognita/BatchedBandits/EmpiricalArms.lean`, `TwoAhead.lean`); modelling decisions 1 to 6 |
| def:informed | definition | Incognita.BatchedBandits.ta3, Incognita.BatchedBandits.ta2, Incognita.BatchedBandits.Grid.levelThree, Incognita.BatchedBandits.Grid.levelTwo, Incognita.BatchedBandits.Grid.informedNet | new (`Incognita/BatchedBandits/TwoAheadLearners.lean`); modelling decision 7 |
| def:thinned | definition | Incognita.BatchedBandits.taThinned, Incognita.BatchedBandits.ta0, Incognita.BatchedBandits.ta0Adaptive, Incognita.BatchedBandits.lastRatio, Incognita.BatchedBandits.levelOn, Incognita.BatchedBandits.Grid.factorThin, Incognita.BatchedBandits.Grid.factorSeq, Incognita.BatchedBandits.Grid.factorPrefix, Incognita.BatchedBandits.Grid.factorStep, Incognita.BatchedBandits.Grid.factorLevel, Incognita.BatchedBandits.Grid.factorNet, Incognita.BatchedBandits.Grid.endFrom | new (`Incognita/BatchedBandits/TwoAheadLearners.lean`); modelling decisions 8 to 10 |
| def:price | definition | Incognita.BatchedBandits.gridClass, Incognita.BatchedBandits.worstFactor, Incognita.BatchedBandits.priceFactor | new (`Incognita/BatchedBandits/GridClasses.lean`); modelling decision 11 |
| def:groups | definition | Incognita.BatchedBandits.groupedGridClass, Incognita.BatchedBandits.groupPriceFactor, Incognita.BatchedBandits.Grid.IsLongEnd, Incognita.BatchedBandits.Grid.longRank, Incognita.BatchedBandits.Grid.longEnd, Incognita.BatchedBandits.Grid.groupIndex | new (`Incognita/BatchedBandits/GridClasses.lean`); modelling decisions 11 and 12 |
| ass:level | assumption | Incognita.BatchedBandits.TwoAhead.LevelFits | new (`Incognita/BatchedBandits/TwoAheadBound.lean`); modelling decision 14 |
| def:const | definition | Incognita.BatchedBandits.TwoAhead.series, Incognita.BatchedBandits.TwoAhead.kappaBar, Incognita.BatchedBandits.TwoAhead.zetaBar, Incognita.BatchedBandits.TwoAhead.rhoBar, Incognita.BatchedBandits.TwoAhead.leaderConst, Incognita.BatchedBandits.TwoAhead.devConst, Incognita.BatchedBandits.TwoAhead.devRate, Incognita.BatchedBandits.TwoAhead.remainder, Incognita.BatchedBandits.TwoAhead.instanceRemainder | new (`Incognita/BatchedBandits/TwoAheadBound.lean`); modelling decision 14 |
| def:bench | definition | Incognita.BatchedBandits.benchmark, Incognita.BatchedBandits.Grid.IsWindow, Incognita.BatchedBandits.Grid.windowRanks, Incognita.BatchedBandits.Grid.windowLevel, Incognita.BatchedBandits.sharingValue, Incognita.BatchedBandits.sharingSet | new (`Incognita/BatchedBandits/Benchmark.lean`); modelling decisions 15 and 16 |
| def:plan | definition | Incognita.BatchedBandits.IsPlan, Incognita.BatchedBandits.Grid.IsHurried | new (`Incognita/BatchedBandits/Plan.lean`); modelling decision 17 |
| ass:plan | assumption | Incognita.BatchedBandits.Grid.PlanFits, Incognita.BatchedBandits.Grid.fullSpeed | new (`Incognita/BatchedBandits/Plan.lean`); modelling decision 17 |
| def:prepare | definition | Incognita.BatchedBandits.prepare, Incognita.BatchedBandits.Prepare.next, Incognita.BatchedBandits.Prepare.Input, Incognita.BatchedBandits.Prepare.gridInput, Incognita.BatchedBandits.Prepare.Input.net, Incognita.BatchedBandits.Prepare.Input.hurriedNet, Incognita.BatchedBandits.Prepare.Input.reference, Incognita.BatchedBandits.Prepare.Input.played, Incognita.BatchedBandits.Prepare.Input.kinfHat, Incognita.BatchedBandits.Prepare.Input.IsRejected, Incognita.BatchedBandits.Prepare.Input.request, Incognita.BatchedBandits.Prepare.Input.missing, Incognita.BatchedBandits.Prepare.Input.IsTurn, Incognita.BatchedBandits.Prepare.Input.arm, Incognita.BatchedBandits.Prepare.Input.Follows, Incognita.BatchedBandits.LastRounds.IsBefore, Incognita.BatchedBandits.LastRounds.roundsAfter, Incognita.BatchedBandits.LastRounds.IsTurn | new (`Incognita/BatchedBandits/LastRounds.lean`, `Prepare.lean`); modelling decisions 18 to 20 |
| def:horizonlearner | definition | Incognita.BatchedBandits.prepareHorizon, Incognita.BatchedBandits.horizonNext, Incognita.BatchedBandits.horizonInput, Incognita.BatchedBandits.Grid.UsesRequests, Incognita.BatchedBandits.Grid.longIndex, Incognita.BatchedBandits.Grid.horizonPlan, Incognita.BatchedBandits.Grid.horizonTerm, Incognita.BatchedBandits.Grid.horizonSpeed, Incognita.BatchedBandits.Grid.sightBound, Incognita.BatchedBandits.Grid.LongEndLE | new (`Incognita/BatchedBandits/HorizonLearner.lean`); modelling decision 21 |
| def:subgrid | definition | Incognita.BatchedBandits.Grid.subGrid, Incognita.BatchedBandits.Grid.keptRank, Incognita.BatchedBandits.Grid.keptStep, Incognita.BatchedBandits.Grid.farRank, Incognita.BatchedBandits.Grid.criticalRank, Incognita.BatchedBandits.Grid.IsCritical, Incognita.BatchedBandits.Grid.skipWidth | new (`Incognita/BatchedBandits/SubGrid.lean`); modelling decision 22 |
| def:Q | definition | Incognita.BatchedBandits.tiltedMeasure, Incognita.BatchedBandits.logLikelihoodRatio | reused from P012 (`Incognita/BatchedBandits/TiltedMeasure.lean`), at the rank $\ell+1$; $S(\nu)$ is P012's `allLawsConstant ν` |
| thm:main | frozen | Incognita.Statements.P014.main_lower, Incognita.Statements.P014.main_upper, Incognita.Statements.P014.main_regret_lower, Incognita.Statements.P014.main_regret_upper, Incognita.Statements.P014.learners_infoModel | (i); (ii); (iii) lower bound; (iii) limit; $\mathsf{TA}_3\in\mathcal M_3$ in (ii); proofs: the same names in Incognita.P014 |
| thm:main | frozen | Incognita.Statements.P014.main_limsup_lower | the text after the theorem (SC1): (i) with a $\limsup$, without the condition of logarithmic counts; proof: Incognita.P014.main_limsup_lower |
| thm:short | frozen | Incognita.Statements.P014.skip_short_batches | proof: Incognita.P014.skip_short_batches |
| cor:critical | frozen | Incognita.Statements.P014.critical_batch_lengths | proof: Incognita.P014.critical_batch_lengths |
| thm:dichotomy | frozen | Incognita.Statements.P014.dichotomy_lower, Incognita.Statements.P014.dichotomy_upper, Incognita.Statements.P014.dichotomy_upper_prepare | (i); (ii); (ii) for the learner `Prepare`, with its consistency (two sentences after the theorem); proofs: the same names in Incognita.P014 |
| cor:infinite | frozen | Incognita.Statements.P014.infinite_ratio_lower, Incognita.Statements.P014.infinite_ratio_upper, Incognita.Statements.P014.infinite_ratio_parity, Incognita.Statements.P014.infinite_ratio_example | (i), (ii), (iii) and the example of a grid after the corollary; proofs: the same names in Incognita.P014 |
| cor:infinite | frozen | Incognita.Statements.P014.infinite_ratio_no_benchmark | the text after the corollary (SC4): no sequence is a lower bound for all the learners that one of them attains; modelling decision 49; proof: Incognita.P014.infinite_ratio_no_benchmark |
| cor:liminf | frozen | Incognita.Statements.P014.liminf_attained, Incognita.Statements.P014.liminf_lower | the learner; the two lower bounds; proofs: the same names in Incognita.P014 |
| lem:change | frozen | Incognita.Statements.P014.change_of_measure | proof: Incognita.P014.change_of_measure |
| lem:typical | frozen | Incognita.Statements.P014.likelihood_ratio_typical | proof: Incognita.P014.likelihood_ratio_typical |
| thm:price | frozen | Incognita.Statements.P014.price_lower, Incognita.Statements.P014.price_attained, Incognita.Statements.P014.price_regret_lower, Incognita.Statements.P014.price_regret_attained | (i); (ii); (iii) lower bound; (iii) equality; proofs: the same names in Incognita.P014 |
| thm:adapt | frozen | Incognita.Statements.P014.adapt_lower, Incognita.Statements.P014.adapt_upper | (i) and (ii); (iii); proofs: the same names in Incognita.P014 |
| cor:three | frozen | Incognita.Statements.P014.three_ends_necessary, Incognita.Statements.P014.three_ends_sufficient | (i) and (ii); (iii); proofs: the same names in Incognita.P014 |
| thm:conv | frozen | Incognita.Statements.P014.convergent_uninformed, Incognita.Statements.P014.learners_infoModel | the limits; $\mathsf{TA}_0\in\mathcal M_0$; proofs: the same names in Incognita.P014 |
| lem:member | frozen | Incognita.Statements.P014.learners_infoModel | proof: Incognita.P014.learners_infoModel |
| thm:groups | frozen | Incognita.Statements.P014.groups_lower, Incognita.Statements.P014.groups_upper | (i) and the lower bound of (iii); (ii) and the limit of (iii); modelling decision 33; proofs: the same names in Incognita.P014 |
| thm:allgrids | frozen | Incognita.Statements.P014.allgrids_lower, Incognita.Statements.P014.allgrids_upper | (i); (ii); proofs: the same names in Incognita.P014 |
| thm:allgrids | frozen | Incognita.Statements.P014.allgrids_common_value | the text after the theorem (SC3), first sentence: the common value of the two benchmarks is optimal; modelling decision 46; proof: Incognita.P014.allgrids_common_value |
| thm:allgrids | frozen | Incognita.Statements.P014.allgrids_benchmarks_agree | the text after the theorem (SC3), second sentence: when the two benchmarks agree; modelling decision 47; proof: Incognita.P014.allgrids_benchmarks_agree |
| cor:logbatch | frozen | Incognita.Statements.P014.logbatch | modelling decision 34; proof: Incognita.P014.logbatch |
| thm:units | frozen | Incognita.Statements.P014.units_lower, Incognita.Statements.P014.units_attained | the lower bound; the learner $\mathsf{TA}_0^X$; proofs: the same names in Incognita.P014 |
| thm:horizon | frozen | Incognita.Statements.P014.horizon_lower, Incognita.Statements.P014.horizon_upper | (i); (ii); the notion "sees up to the power $Y$" is Incognita.BatchedBandits.SeesUpToPower (`Incognita/BatchedBandits/GridClasses.lean`), modelling decision 13; proofs: the same names in Incognita.P014 |
| thm:horizon | frozen | Incognita.Statements.P014.horizon_lower_long_batches | the text after the theorem (SC2): (i) on the grids of $\mathcal G_X$; modelling decision 48; proof: Incognita.P014.horizon_lower_long_batches |
| lem:bench | frozen | Incognita.Statements.P014.benchmark_properties | modelling decision 35; proof: Incognita.P014.benchmark_properties |
| lem:subgrid | frozen | Incognita.Statements.P014.subgrid_properties | proof: Incognita.P014.subgrid_properties |
| lem:sees | frozen | Incognita.Statements.P014.horizon_sees | modelling decision 36; proof: Incognita.P014.horizon_sees |
| thm:explicit | frozen | Incognita.Statements.P014.explicit_bound | the setting of `TwoAhead`, modelling decision 37; proof: Incognita.P014.explicit_bound |
| cor:uniform | frozen | Incognita.Statements.P014.uniform_bound | proof: Incognita.P014.uniform_bound |
| lem:service | frozen | Incognita.Statements.P014.every_target_reached | modelling decision 38; proof: Incognita.P014.every_target_reached |
| lem:leader | frozen | Incognita.Statements.P014.suboptimal_leader_rare | proof: Incognita.P014.suboptimal_leader_rare |
| lem:decomp | frozen | Incognita.Statements.P014.count_decomposition | modelling decision 38; proof: Incognita.P014.count_decomposition |
| lem:targets | frozen | Incognita.Statements.P014.targets_le | modelling decision 39; proof: Incognita.P014.targets_le |
| lem:tail | frozen | Incognita.Statements.P014.wrong_estimates_rare | modelling decision 39; proof: Incognita.P014.wrong_estimates_rare |
| lem:kdev | frozen | Incognita.Statements.P014.empirical_divergence_tail | modelling decision 40; proof: Incognita.P014.empirical_divergence_tail |
| lem:asym | frozen | Incognita.Statements.P014.twoAhead_limsup | proof: Incognita.P014.twoAhead_limsup |
| lem:informed | frozen | Incognita.Statements.P014.informed_fit | modelling decision 37; proof: Incognita.P014.informed_fit |
| lem:thinned | frozen | Incognita.Statements.P014.uninformed_fit | modelling decision 41; proof: Incognita.P014.uninformed_fit |
| lem:prep-service | frozen | Incognita.Statements.P014.prepare_requests_met | modelling decision 42; proof: Incognita.P014.prepare_requests_met |
| lem:prep-leader | frozen | Incognita.Statements.P014.prepare_leader_rare | modelling decision 43; proof: Incognita.P014.prepare_leader_rare |
| lem:prep-counts | frozen | Incognita.Statements.P014.prepare_min_count | modelling decision 43; proof: Incognita.P014.prepare_min_count |
| lem:prep-bad | frozen | Incognita.Statements.P014.prepare_wrong_estimates_rare | modelling decision 43; proof: Incognita.P014.prepare_wrong_estimates_rare |
| lem:prep-path | frozen | Incognita.Statements.P014.prepare_count_le | modelling decision 44; proof: Incognita.P014.prepare_count_le |
| lem:sharing | frozen | Incognita.Statements.P014.prepare_sharing | modelling decision 45; proof: Incognita.P014.prepare_sharing |

### Checks of the definitions

| Definition | Checks |
|---|---|
| `bestSampled` | `bestSampled_spec` (a well-sampled arm of largest mean, the first one), `bestSampled_of_forall_lt` (no well-sampled arm: all the arms), `Incognita.P014.leader_eq_bestSampled` (P012's `BSP.leader` is the case of the threshold $\lceil U_\ell/2\rceil$) |
| `empKinf` | `empKinf_eq_dInf` (it is the paper's infimum at the empirical law), `empKinf_of_one_le` ($+\infty$ at level 1), `Incognita.P014.empKinf_eq_imedKinf` (at the cutoff `n`, it is P004's `imedKinf` for rewards at most 1) |
| `TwoAhead.IsInput` | witnesses `Incognita.P014.isInput_levelThree`, `isInput_levelTwo` (for $X\ge1$), `isInput_factorLevel` (for all factors): the four learners satisfy the conditions of Definition `def:algo` |
| `TwoAhead.IsRejected`, `TwoAhead.target` | the two remarks after Definition `def:algo`: `kinfHat_pos_of_isRejected`, `target_of_kinfHat_eq_top`; exclusion `not_isRejected_leader` |
| `TwoAhead.next`, `twoAhead` | the three cases of the rule: `next_of_lt`, `next_of_exists`, `next_of_forall_not`; `isBatched_twoAhead` |
| `Grid.levelThree`, `Grid.levelTwo` | `levelThree_t` ($h_\ell=\log t_{\ell+2}$), `levelTwo_t` ($h_\ell=X\log t_{\ell+1}$) |
| `Grid.informedNet` | `Incognita.P014.informedNet_spec` (the conditions of Definition `def:algo`), `informedNet_log` (at the level $\log t$, it is `Grid.netSize 2` cut to $\lfloor B_\ell/(2K)\rfloor$) |
| `Grid.factorNet` | `factorNet_one` (for factors equal to 1, it is `Grid.netSize 2` of the thinned grid) |
| `lastRatio` | `lastRatio_eq_ratio` (on the ends of a grid, it is the growth ratio `Grid.ratio`) |
| `Grid.endFrom` | `le_endFrom`, `endFrom_eq` (for $t_k<m\le t_{k+1}$ it is $t_{k+1}$), `thinSeq_succ_succ_eq_endFrom` (the search in the recursion of P011's `Grid.thinSeq`) |
| `Grid.factorSeq`, `Grid.factorThin` | the recursion of Definition `def:thinned`: `factorSeq_one`, `factorSeq_succ`; `factorThin_eq_self` (a grid with long batches is not thinned), `isFiner_factorThin` |
| `taThinned` | `isBatched_taThinned`: batched on `g`, not only on the thinned grid |
| `gridClass` | witness `doublyExp_mem_gridClass`; exclusion `sequential_notMem_gridClass`; `gridClass_mono` |
| `groupedGridClass` | `gridClass_subset_groupedGridClass` (the paper's remark, hence a witness); `groupedGridClass_mono` |
| `Grid.longEnd`, `Grid.groupIndex` | `Grid.groupIndex_spec` ($k(\ell)\ge1$ and $r_{k(\ell)}\ge t_\ell$); `eventually_longEnd_groupIndex_add_two` (the paper's remark: on $\mathcal G_X$, $r_{k(\ell)+2}=t_{\ell+2}$ for large $\ell$) |
| `worstFactor`, `priceFactor` | `worstFactor_const`, `worstFactor_mono`, `priceFactor_mono` (non-decreasing in $X$) |
| `SeesUpToPower` | `InfoModel.seesUpToPower_one` (a learner of $\mathcal M_0$ sees up to the power 1), `SeesUpToPower.mono` |
| `minGap` | `exists_gap_eq_minGap` (attained), `minGap_le` |
| `TwoAhead.LevelFits` | witness `Incognita.P014.exists_levelFits_doublyExp`; exclusion `TwoAhead.not_levelFits_const`; `TwoAhead.LevelFits.mono` |
| `TwoAhead.series` and the constants | `TwoAhead.summable_series`, `TwoAhead.series_zero_one`, `TwoAhead.rates_pos` (the three series of the remainder converge) |
| `sharingValue` | `sharingValue_singleton` (one arm; the remark after Corollary `cor:logbatch`) |
| `Grid.IsWindow` | witnesses `Grid.isWindow_const`, `Grid.isWindow_logEnd` |
| `Grid.windowLevel` | `Grid.exists_windowLevel_eq` (the maximum is attained), `Grid.log_t_add_two_le_windowLevel` (the paper's remark), `Grid.windowLevel_eq_log_t_add_two` (long batches) |
| `benchmark` | `benchmark_of_forall_eq` (the paper's formula when only one arm is sub-optimal) |
| `IsPlan` | witnesses `Grid.isPlan_two` ($\psi_\ell=\log t_{\ell+2}$ with the full speed), `Grid.isPlan_horizon` (the sequences of Definition `def:horizonlearner`) |
| `Grid.IsHurried` | the two options after Theorem `thm:dichotomy`: `Grid.not_isHurried_two` (no end is hurried for $\psi_\ell=\log t_{\ell+2}$), `Grid.isHurried_one` (every end is, for $\psi_\ell=\log t_{\ell+1}$) |
| `Grid.PlanFits` | witnesses `Grid.planFits_two` (every grid with $B_\ell/\log t_{\ell+2}\to\infty$), `Grid.planFits_two_doublyExp`; exclusion `Grid.not_planFits_const`; `Grid.PlanFits.mono` |
| `LastRounds.IsTurn` | `IsTurn.unique` (one arm at a time), `exists_isTurn_iff` (the last $\sum_c m_c$ rounds), `card_isTurn` ($c$ is pulled $m_c$ times), `IsTurn.lt_of_isBefore` (one after the other, in the order of `IsBefore`) |
| `Prepare.Input.net`, `hurriedNet` | `mul_net_le`, `hurriedNet_le_net`, `net_eq_informedNet` (for $\gamma_\ell\psi_\ell=h_{\ell-1}^2$ it is the net of the informed learners) |
| `Prepare.Input.IsRejected`, `request` | the remarks after Definition `def:prepare`: `kinfHat_pos_of_isRejected`, `request_of_kinfHat_eq_top`; exclusion `not_isRejected_reference`; `request_le_net` |
| `Prepare.Input.arm` | `arm_of_isTurn`, `arm_of_lt` (the played arm first); exclusion `not_isTurn_played`; `sum_missing_le` (the requests take at most half of the batch, so (d) can always be followed) |
| `prepare`, `Prepare.Input.Follows` | `isBatched_prepare`; `ae_follows_prepare` (`Prepare` follows its rules from rank 1 almost surely) |
| `Grid.longIndex` | `Grid.longIndex_spec` ($r_k<t\le r_{k+1}$ for $t=n+1$) |
| `Grid.horizonPlan` | `Grid.exists_horizonPlan_eq` (the maximum is one of the $\psi^\circ_i$), `Grid.isPlan_horizon` |
| `horizonInput`, `Grid.UsesRequests`, `prepareHorizon` | `played_horizonInput` (the played arm is the reference), `Grid.UsesRequests.longEnd_lt` ($t\ge r_{k+1}/2$ when (d) is used), exclusion `Grid.not_usesRequests` ($r_{k+1}=+\infty$), `isBatched_prepareHorizon` (on every grid) |
| `Grid.subGrid` | `Grid.isFiner_subGrid`, `Grid.subGrid_t_one`, `Grid.add_skipWidth_le` ($\tilde t_{k+1}\ge\tilde t_k+\varphi(\tilde t_k)$), `Grid.subGrid_eq_self` (every end critical: every end kept) |
| `Grid.skipWidth`, `Grid.farRank` | `Grid.skipWidth_le` ($\varphi(t)\le(\log t)^2$), `Grid.farRank_eq_endFrom` (the search of the thinned grids) |

`non_vacuity` is filled in the catalogue entries of the definitions that a frozen statement uses
(`IsPlan`, `Grid.PlanFits`, `Grid.IsHurried`, `prepare`, `ta3`, `ta2`, `ta0`, `ta0Adaptive`, `gridClass`,
`worstFactor`, `priceFactor`, `benchmark`, `sharingValue`, `sharingSet`, `Grid.IsWindow`, `Grid.windowLevel`,
`Grid.subGrid`, `Grid.skipWidth`, `Grid.IsCritical`, `Grid.keptRank`, `groupedGridClass`, `groupPriceFactor`,
`SeesUpToPower`, `prepareHorizon`, `twoAhead`, `TwoAhead.IsInput`, `TwoAhead.LevelFits`, `minGap`, the
statistics and the constants of `TwoAhead`, the levels and the nets of the learners, the thinned grid, the rules of
`Prepare` and its last rounds, and P012's `tiltedMeasure` and `logLikelihoodRatio`).

The witnesses are in `Incognita/P014/Witnesses.lean`, one lemma `Incognita.P014.<name>_satisfiable` per
frozen statement. The learner is HY with its default parameters. For `dichotomy_upper` the plan is
$\psi_\ell=\log t_{\ell+1}$, for which every end is hurried; the growth condition of `dichotomy_upper_prepare` holds for it. For Corollary `cor:infinite` the grid is the paper's
example, $t_1=3$ and $t_{\ell+1}=t_\ell^{\ell+1}$ (`Incognita.P014.factorialGrid`). For the lower bounds on the
price of information, $X=1$: the ratios of the grids of $\mathcal G_1$ tend to 1
(`Incognita.P014.tendsto_ratio_of_mem_gridClass_one`), so HY, which is in every $\mathcal M_k$, is consistent on all
of them, and its factor over $\mathcal G_1$ is finite (`Incognita.P014.hyFamily_price`). HY is also consistent on
all the grids of $\mathcal G^\circ_1$, for `units_lower` and `horizon_lower`. For `lem:bench`, `thm:allgrids` and `lem:subgrid`
the grid is the doubly exponential one, with the window $\vartheta_\ell=\log t_\ell$ (the constant window 1 in
`allgrids_lower`). For `cor:logbatch` the grid of the paper is constructed for all $c>0$, $x>1$ and $K$
(`Incognita.P014.exists_logBatchGrid`). For `thm:groups` the ends are 3, then $2^k$ and $2^k+1$ for $k\ge2$
(`Incognita.P014.shortBatchGrid`), and $r_k=2^k+1$: there is one batch of one round before each long batch, so
that the hypothesis of (iii) holds too. The statements on `TwoAhead` share one witness
(`Incognita.P014.explicit_bound_satisfiable`): the doubly exponential grid with the level of $\mathsf{TA}_3$ and the
nets $\lceil h_\ell^2\rceil$, $X=2$ and the rank $i_0$ of `Incognita.P014.exists_levelFits_doublyExp`. For `cor:uniform` and
`lem:thinned` the first end is 512 (`Incognita.P014.dexpWide`), so that every batch from the second one on is long enough;
the factors of `lem:thinned` are $y_k=2$, every end is kept, and the hypothesis of (ii) holds. The lemmas on the learners
that follow `Prepare` share one witness (`Incognita.P014.prepare_leader_rare_satisfiable`): `Prepare` itself, on the doubly
exponential grid with the plan $\psi_\ell=\log t_{\ell+1}$, for which every end is hurried. For `lem:sharing` the plan is
$\psi_\ell=\log t_{\ell+2}$, for which no end is hurried.

The witnesses of the statements on the text after the results are in `Incognita/P014/WitnessesRemarks.lean`. For
`allgrids_common_value` the grid is the doubly exponential one, with the windows 1 and $\log t_\ell$, for which the two
benchmarks agree. For `allgrids_benchmarks_agree` it is the grid of `cor:logbatch` with $c=1$ and $x=2$, for $C=2$ and
$\omega_\ell=t_\ell/\log t_\ell$, with short groups at infinitely many ends: this proves the sentence "The next corollary gives an
example" of the paper.

### Proofs

| Label | Lean name | Module and route |
|---|---|---|
| lem:change | Incognita.P014.change_of_measure | `Incognita/P014/ChangeOfMeasure.lean`; the paper's proof, from `setLIntegral_exp_neg_logLikelihoodRatio_le` (densities at every arm, any end $t_q$, $q\ge\ell$) |
| lem:typical | Incognita.P014.likelihood_ratio_typical | `Incognita/P014/Typical.lean`; the paper's proof |
| thm:short | Incognita.P014.skip_short_batches | `Incognita/P014/ShortBatches.lean`; Steps 3 and 4 of the paper, with the event $\{t_{q+1}\le2N_a(t_{q+1})\}$ in the place of $E^c$. The length of batch $q+1$ does not enter, so the cases $r=1$ and $r>1$ are treated together and Steps 1 and 2 are not needed |
| thm:dichotomy (i) | Incognita.P014.dichotomy_lower | `Incognita/P014/ShortBatches.lean`; `skip_short_batches` with $q_\ell=\ell+1$ |
| thm:main (i), (iii) lower bound | Incognita.P014.main_lower, Incognita.P014.main_regret_lower | `Incognita/P014/LowerBounds.lean`; `dichotomy_lower` at all the ranks; the bounded ratios are not used |
| cor:liminf, lower bounds | Incognita.P014.liminf_lower | `Incognita/P014/LowerBounds.lean`; P000's `one_batch_ahead` and `lower_liminf` |
| cor:infinite (i) | Incognita.P014.infinite_ratio_lower | `Incognita/P014/LowerBounds.lean`; the paper's proof; only $x_\ell\to\infty$ is used |
| cor:infinite, example | Incognita.P014.infinite_ratio_example | `Incognita/P014/FactorialGrid.lean`; for any grid with this recursion and $t_1\ge3$, hence also `factorialGrid` of the witnesses |
| cor:critical | Incognita.P014.critical_batch_lengths | `Incognita/P014/CriticalGrid.lean`; the paper's grid with $t_1\ge C+2$, for which every ratio is at most 2 |
| thm:adapt (i), (ii) | Incognita.P014.adapt_lower | `Incognita/P014/PriceLower.lean`; `ofReal_pow_le_priceFactor_one` with $r=1$ |
| thm:price (i) | Incognita.P014.price_lower | `Incognita/P014/PriceLower.lean`; `ofReal_le_worstFactor` for the count of one arm: for $k\le1$, `ofReal_pow_le_worstFactor_one` with $r=0$; for $k=2$, the same with $r=1$; for $k\ge3$, `main_lower` |
| thm:price (iii), lower bound | Incognita.P014.price_regret_lower | `Incognita/P014/PriceRegret.lean`; `ofReal_le_worstFactor` for the weights $w_c=\Delta_c/S(\nu)$ (`regret_weight_spec`) |
| cor:three (i), (ii) | Incognita.P014.three_ends_necessary | `Incognita/P014/PriceLower.lean`; the paper's proof, from `adapt_lower` |
| lem:service | Incognita.P014.TwoAhead.net_le_pullCount_leader, Incognita.P014.TwoAhead.net_or_le_pullCount | `Incognita/P014/TwoAheadRun.lean`; the paper's proof, from the rule at a round (`batch_rule`). The first lemma is (i) for the leader; the second one covers the other arms, open or rejected |
| lem:decomp | Incognita.P014.TwoAhead.pullCount_le_add_sum_add | `Incognita/P014/TwoAheadRun.lean`; induction on the batch, with any rank $i_1\ge1$ and any upper bound `M` of the targets in the place of their maximum; no assumption on the levels |
| lem:targets | Incognita.P014.TwoAhead.target_le, Incognita.P014.TwoAhead.target_le_net | `Incognita/P014/TwoAheadRun.lean`; the paper's proof. The first lemma is the case where neither $\mathcal E_i$ nor $\mathcal E_{i-1}$ holds, for any $k\ge2\underline\Delta^2$ in the place of $\mathcal K_a$; the second one is $n_{i,a}(u)\le U_{i+1}$, for the other case |
| lem:kdev | Incognita.P014.measure_exists_pullCount_eq_lt_abs_pseudoKinf_sub_le | `Incognita/P014/StackEvents.lean`; the paper's proof, stated on the runs: the event is that the divergence is wrong at some cutoff with $n$ pulls of the arm |
| lem:leader | Incognita.P014.TwoAhead.measureReal_subopt_leader_le | `Incognita/P014/TwoAheadLeader.lean`; the paper's proof and its constant $C_1$; the case distinction (`subopt_leader_cases`) is pathwise. The rank is $e=\ell+2$ with $\ell\ge i_0$ and $\ell\ge1$ |
| lem:tail, before the summation | Incognita.P014.TwoAhead.wrong_estimate_cases, Incognita.P014.measure_exists_pullCount_eq_lt_abs_sub_le | `Incognita/P014/TwoAheadTail.lean`, `StackEvents.lean`; the four causes of a wrong estimate on a run, and the terms of $P_2$ at each count (those of $P_1$ and $P_3$ are `lem:leader` and `lem:kdev`; those of $P_4$ are the library's `Incognita.P007.prob_exists_pullCount_eq_and_le_sumRewards_sub_le`) |
| lem:tail, the sums | Incognita.P014.TwoAhead.sum_subopt_leader_le, Incognita.P014.TwoAhead.sum_mean_dev_le, Incognita.P014.TwoAhead.sum_kinf_dev_le, Incognita.P014.TwoAhead.sum_mean_over_le | `Incognita/P014/TwoAheadExplicit.lean`; the contributions of $P_1$, $P_2$, $P_3$, $P_4$ to $\mathcal R(\nu,a,X)$, as sums weighted by $h^2$ and not as the integral of $yP_i(y)$; see the route below |
| thm:explicit | Incognita.P014.TwoAhead.integral_pullCount_le | `Incognita/P014/TwoAheadExplicit.lean`; the bound of the paper with its constants, for every $t\ge t_1$; see the route below. The frozen statement `explicit_bound` is this lemma |
| lem:asym | Incognita.P014.TwoAhead.eventually_integral_pullCount_div_lt | `Incognita/P014/TwoAheadLimits.lean`; from `integral_pullCount_le`, over all the rounds and not only the batch ends |
| lem:informed (i) | Incognita.P014.TwoAhead.exists_levelFits_levelThree | `Incognita/P014/TwoAheadLimits.lean`; the part common to (i) and (ii) is `exists_levelFits_informedNet`, for any level constant on the batches with (C1), (C2) and $h_\ell=O(\log t_\ell)$ |
| thm:main (ii), (iii) limit | Incognita.P014.main_upper, Incognita.P014.main_regret_upper | `Incognita/P014/MainUpper.lean`; the paper's proof: `lem:asym` and `lem:informed` for the upper bound, `main_lower` for the lower one. Consistency comes from the logarithmic counts |
| lem:service, lem:leader, lem:decomp, lem:targets, thm:explicit, lem:asym | Incognita.P014.every_target_reached, Incognita.P014.suboptimal_leader_rare, Incognita.P014.count_decomposition, Incognita.P014.targets_le, Incognita.P014.explicit_bound, Incognita.P014.twoAhead_limsup | `Incognita/P014/TwoAheadLemmas.lean`; the frozen statements, from the lemmas of the rows above, along almost every run (`TwoAhead.ae_run`). For `lem:decomp` the bound `M` of the targets is their maximum, since the targets grow with the round (`TwoAhead.target_mono`) |
| lem:kdev | Incognita.P014.empirical_divergence_tail | `Incognita/P014/TwoAheadEstimates.lean`; `measure_lt_abs_toReal_dInf_sub_le` (`StackEvents.lean`), the bound for independent rewards, from which the version on the runs follows |
| lem:tail | Incognita.P014.wrong_estimates_rare | `Incognita/P014/TwoAheadEstimates.lean`; the paper's proof: the four causes of `wrong_estimate_cases`, a union bound over the ranks for $P_1$ (`measure_exists_subopt_leader_le`) and over the counts for $P_2$, $P_3$, $P_4$ |
| lem:informed | Incognita.P014.informed_fit, Incognita.P014.TwoAhead.exists_levelFits_levelTwo | `Incognita/P014/InformedFit.lean`; the paper's proof; (ii) is the second lemma, from `exists_levelFits_informedNet` |
| cor:uniform | Incognita.P014.uniform_bound, Incognita.P014.TwoAhead.levelFits_levelThree | `Incognita/P014/InformedFit.lean`; the paper's proof: the second lemma checks (C1)-(C4) from an explicit rank, then `integral_pullCount_le` |
| lem:member, $\mathsf{TA}_3\in\mathcal M_3$ only | Incognita.P014.infoModel_ta3 | `Incognita/P014/ThreeEnds.lean`; the paper's proof, from `TwoAhead.next_eq_of_t_eq` (what `TwoAhead` reads of its inputs at a round), which serves the other learners too |
| lem:member | Incognita.P014.learners_infoModel, Incognita.P014.infoModel_ta2, Incognita.P014.infoModel_taThinned | `Incognita/P014/Membership.lean`; the paper's proof. The third lemma is for all factors $y$, hence for $\mathsf{TA}_0^X$ and $\mathsf{TA}_0$ |
| lem:thinned | Incognita.P014.uninformed_fit, Incognita.P014.eventually_log_factorSeq_succ_le, Incognita.P014.tendsto_log_factorSeq_succ_div | `Incognita/P014/UninformedFit.lean`, `ThinnedGrid.lean`; the paper's proof; the last two lemmas are the ratios of the thinned grid, for bounded and for convergent ratios of $g$ |
| thm:conv | Incognita.P014.convergent_uninformed, Incognita.P014.eventually_integral_pullCount_taThinned_div_lt | `Incognita/P014/ConvergentRatios.lean`; `lem:thinned`, `lem:asym` and a bound of the level by $(c+o(1))\log t$, for any bounded factors with $y_k^2\le c$ eventually. That the factors of $\mathsf{TA}_0$ are bounded (`exists_ratio_factorThin_lastRatio_le`) is one strong induction with a fixed large bound $D$, in the place of the paper's running maximum |
| thm:price (ii), (iii) equality | Incognita.P014.price_attained, Incognita.P014.price_regret_attained | `Incognita/P014/PriceAttained.lean`; the paper's proof: `lem:asym` with `lem:thinned` or `lem:informed` for the upper bound, `ofReal_le_worstFactor` (as for `price_lower` and `price_regret_lower`) for the lower one, both for a weighted count (`worstFactor_eq_of_count`). The bound for $\mathsf{TA}_0^X$ holds at every round and uses only that the ratios are eventually at most $X'$, for each $X'>X$ |
| thm:groups (i), (iii) lower bound | Incognita.P014.groups_lower | `Incognita/P014/Groups.lean`; `skip_short_batches` at the ranks of the $r_k$, $q_\ell$ being the rank of $r_{k+1}$; for (iii), the counts at $t_\ell$ and at $r_{k(\ell)}$ differ by $o(\log t_\ell)$. The bounded ratios and the long batches after the $r_k$ are not used |
| thm:groups (ii), (iii) limit | Incognita.P014.groups_upper | `Incognita/P014/Groups.lean`; `main_upper` on the grid $(r_k)$ |
| thm:units, lower bound | Incognita.P014.units_lower | `Incognita/P014/Units.lean`, `BlockGrid.lean`; see the route below |
| thm:units, equality | Incognita.P014.units_attained | `Incognita/P014/Units.lean`; the bound of the counts of $\mathsf{TA}_0^X$ of the row of `thm:price` (ii), and $r_{k(\ell)+2}\ge t_\ell$; `units_lower` with $k=0$ |
| lem:sees | Incognita.P014.horizon_sees | `Incognita/P014/HorizonSees.lean`; the paper's proof, with one threshold: $t_0$ is such that $2t\le t^Y$ for $t\ge t_0$, and at the round $t$ the learner reads the ends $r_j\le\frac12t^Y$ only, whose status depends on the ends up to $2r_j\le t^Y$ (`horizonNext_eq_of_range_iff`) |
| thm:horizon (i) | Incognita.P014.horizon_lower | `Incognita/P014/HorizonLower.lean`; `horizon_lower_long_batches` and $\varrho_{\nu,a}(\Pi,X)\le\varrho^\circ_{\nu,a}(\Pi,X)$ (`priceFactor_le_groupPriceFactor`) |
| thm:horizon, the text after it (SC2) | Incognita.P014.horizon_lower_long_batches | `Incognita/P014/HorizonLower.lean`; the proof of (i), whose grids are in $\mathcal G_X$; see the route below. The lower bound on the counts is `main_lower` |
| thm:main, the text after it (SC1) | Incognita.P014.main_limsup_lower | `Incognita/P014/Remarks.lean`; `main_lower`, by `Relations.limsup_lower_of_main_lower` (`Incognita/BatchedBandits/RelationsP014.lean`): the paper's argument |
| thm:allgrids, the text after it (SC3), first sentence | Incognita.P014.allgrids_common_value | `Incognita/P014/Remarks.lean`; the learner of `allgrids_upper`, whose regret is $O(\log t_\ell)$ by `benchmark_properties`, and `allgrids_lower`; the bounds pass from one benchmark to the other by `eventually_lt_mul_of_tendsto` (`Incognita/BatchedBandits/LowerBound/Assembly.lean`) |
| thm:allgrids, the text after it (SC3), second sentence | Incognita.P014.allgrids_benchmarks_agree | `Incognita/P014/Remarks.lean`; $\vartheta_\ell=\min(\log t_\ell,\max(1,v_\ell-1))$, where $v\le\omega$ is non-decreasing and tends to infinity: for large $\ell$ the windows $C$ and $\vartheta_\ell$ contain the same ends |
| cor:infinite, the text after it (SC4) | Incognita.P014.infinite_ratio_no_benchmark | `Incognita/P014/Remarks.lean`; the two learners of `infinite_ratio_parity` give $s_\ell\le4\log t_{\ell+1}/\mathcal K_a$ for large $\ell$, against the second claim of `infinite_ratio_lower` |
| thm:horizon (ii) | Incognita.P014.horizon_upper | `Incognita/P014/HorizonPlan.lean` (Step 4 and the plan part of Step 6), `HorizonUpper.lean`; the paper's proof: `horizonInput_follows` is Step 5, `prepare_count_le` is applied on the grid $(r_k)$ (`exists_longGrid_longEnd`), and `units_attained` is the case $Y=1$ |
| cor:three (iii) | Incognita.P014.three_ends_sufficient | `Incognita/P014/ThreeEnds.lean`; `main_upper` on each grid of $\mathcal G_X$ and `price_lower` with $k=3$ |
| lem:prep-service | Incognita.P014.prepare_requests_met | `Incognita/P014/PrepareRun.lean`; the paper's proof, for any inputs of the rules with non-decreasing ends (`Prepare.pullCount_eq_max`, `Prepare.net_le_pullCount_played`, `Prepare.net_le_or_isRejected`, `Prepare.hurriedNet_le_pullCount`, `Prepare.reference_succ_spec`). No condition on the plan is used |
| lem:prep-leader | Incognita.P014.prepare_leader_rare | `Incognita/P014/PrepareLeader.lean`; the paper's proof: `Prepare.eventually_mul_le_net` is (`eq:nets`), `Prepare.subopt_played_cases` is the pathwise part of Steps 1 to 3 and `Prepare.exists_measure_causes_le` their probabilities. In Step 4 (`Prepare.subopt_reference_cases`) the case of a hurried end serves for all the ends: the reference at $t_{\ell+1}$ is compared with $d_\ell$, which has $V_{\ell+1}$ pulls |
| lem:prep-counts | Incognita.P014.prepare_min_count | `Incognita/P014/PrepareEstimates.lean`; the paper's proof, with $c_0=(1-m^\star)^2/2$; the pathwise part is `Prepare.horizon_le_mul_pullCount` |
| lem:prep-bad | Incognita.P014.prepare_wrong_estimates_rare | `Incognita/P014/PrepareWrong.lean`; the paper's proof: the pathwise part is `Prepare.kinfHat_accurate`, whose last step (`empKinf_ne_top_and_abs_sub_le`, `TwoAheadTail.lean`) is shared with `lem:tail`. Each union bound keeps half of its exponent for the decay in $\log t_\ell$, the other half makes the series converge |
| lem:prep-path | Incognita.P014.prepare_count_le | `Incognita/P014/PrepareCount.lean` (Step 1, `Prepare.request_le`; Step 2, `Prepare.pullCount_le_add_sum`), `PreparePath.lean`; the paper's proof, with an induction on the rank in the place of the last batch where $a$ is requested. See the route below for $W_\ell$ |
| thm:dichotomy (ii) | Incognita.P014.dichotomy_upper_prepare, Incognita.P014.dichotomy_upper | `Incognita/P014/PreparePath.lean`; the paper's proof, from `prepare_count_le`; the consistency by the bound with $p/2$ in the place of $p$ |
| cor:infinite (ii), (iii) | Incognita.P014.infinite_ratio_upper, Incognita.P014.infinite_ratio_parity | `Incognita/P014/InfiniteRatioUpper.lean`; `Prepare` with the plan of `exists_plan_of_hurried`, all the ends hurried for (ii), the ends of one parity for (iii). See the route below |
| cor:liminf, the learner | Incognita.P014.liminf_attained | `Incognita/P014/LiminfAttained.lean`; the same plan, with the ends of rank $2^n$, $n\ge1$, hurried; the lower bound is `liminf_lower` |
| thm:adapt (iii) | Incognita.P014.adapt_upper, Incognita.P014.infoModel_prepare_mul | `Incognita/P014/AdaptUpper.lean`; the paper's learner, `Prepare` with $\psi_\ell=X_0\log t_{\ell+1}$ and the full speed; the second lemma is $\Pi\in\mathcal M_2$, from `Prepare.arm_eq_of_eq` (what the rules read in a batch) |
| lem:bench | Incognita.P014.benchmark_properties | `Incognita/P014/BenchmarkBounds.lean`; the paper's proof. `isLeast_sharingValue`: the minimum of every linear program `sharingValue` with positive weights is attained if some vector is admissible; the admissible set is closed for infinitely many constraints too, so the last claim serves only to find an admissible vector (`mem_sharingSet_of_forall`) |
| thm:allgrids (i) | Incognita.P014.allgrids_lower | `Incognita/P014/AllGridsLower.lean`; the paper's proof: `skip_short_batches` with $q_j$ the last rank of the window (`eventually_windowLevel_le_count`). The vector is increased by $2\varepsilon C\log t_\ell/\mathcal K_a$, so that its value increases by at most $2\varepsilon C\,\Gamma_\ell(\vartheta)$ |
| lem:subgrid | Incognita.P014.subgrid_properties | `Incognita/P014/SubGridBounds.lean`; the paper's proof, on the ranks of the kept ends. The bounded ratios and $\vartheta_\ell\to\infty$ are not used |
| lem:sharing | Incognita.P014.prepare_sharing | `Incognita/P014/PrepareSharing.lean`; the paper's proof: `sum_mul_le_of_greedy` is the greedy step, `Prepare.score_le_of_action_eq` the order of the last rounds, `Prepare.sum_gap_mul_pullCount_le` the claim on a run, with $\eta_k$ in the place of $2\eta_k$. That no end is hurried is not used |
| thm:allgrids (ii) | Incognita.P014.allgrids_upper | `Incognita/P014/SubGridPlan.lean` (Steps 1 and 2), `AllGridsUpper.lean`; the paper's learner, `Prepare` on `g.subGrid ϑ`. See the route below for Steps 4 to 6 |
| cor:logbatch | Incognita.P014.logbatch | `Incognita/P014/LogBatch.lean`; the paper's proof, with the windows $1$ and $\log t_\ell$: `eventually_benchmark_logBatchGrid_eq` is the program with the two constraints that matter, `sharingValue_le_mul_add` the Lipschitz property, `tendsto_benchmark_logBatchGrid` the limit $v(\nu)$. The value of $u_1$ is not used |

**The learners with chosen hurried ends** (`Incognita/P014/HurriedPlans.lean`). For any set $E$ of ranks and any
$\vartheta_\ell\to\infty$, `exists_plan_of_hurried` gives a plan with $\psi_\ell=\log t_{\ell+1}$ on $E$ and $\log t_{\ell+2}$ outside, whose
speed is eventually at most $\vartheta$: the minimum of the full speed and of a non-decreasing minorant of $\vartheta$
(`exists_monotone_tendsto_atTop_le`), in the place of an explicit speed for each corollary.
`isConsistentAtBatchEnds_prepare` is the consistency, and `eventually_count_prepare_div_lt` bounds the counts by
$(1+o(1))\psi_\ell/\mathcal K_a$ along a set of ranks where the costs $\gamma_j\log t_{j+1}$ of the hurried ends are $o(\psi_\ell)$.
Both serve `thm:adapt`(iii) too.

The paper takes the rewards from stacks $Z_{c,n}$. In Lean the run is that of `trajMeasure`, and
`measure_exists_pullCount_eq_le` (`Incognita/P014/StackEvents.lean`) transfers the bounds: an event on the
empirical mean and divergence of $c$ at some cutoff $s$ with $N_c(s)=n$ has at most the probability of the
same event for $n$ independent rewards of law $\nu_c$.

The two constructions of a grid against the learner (`thm:price`(i) and `thm:adapt`(i)-(ii)) are one in Lean.
In `Incognita/P014/StageGrid.lean` a grid is given by a set $S$ of ranks: the ends double, except after the
ranks of $S$, where $\log t_{\ell+1}\approx X\log t_\ell$; a stage is a finite set, and the limit grid is that of
the union (`exists_gridClass_frequently`). `ofReal_pow_le_worstFactor_one` is about a weighted count
$\sum_cw_c\,\mathbb E[N_c(t_\ell)]$ with $\sum_cw_c/\mathcal K_c=1$, which covers one arm ($w_a=\mathcal K_a$) and the
regret ($w_c=\Delta_c/S(\nu)$). For one arm, `ofReal_pow_le_priceFactor_one` says: for $r\le1$ and
$k\le r+1$, a learner of $\mathcal M_k$ that is consistent on $\mathcal G_X$ and has a finite factor there has
$\varrho_{\nu,a}(\Pi,1)\ge X^{2-r}$; for $r=1$ and $k\le1$, a finite factor is not needed.

## Modelling decisions

1. **Rounds.** LML numbers the rounds from 0: the paper's round $t$ is the round `n = t - 1`, and the
   policy at `n` sees the history of the rounds `0, …, n - 1`. The paper's $N_c(t-1)$ is
   `pullCount' n h c` and $N_c(t_\ell)$ is `HY.count h (g.t ℓ) c`. **Levels keep the paper's rounds**:
   `lev t` is $\mathrm{lev}_t$, the level used at the round `n` is `lev (n + 1)`, and
   $h_\ell$ = `lev (g.t ℓ)`. The paper's round $t$ is in batch `g.batchOf (t - 1)`.
2. **Order of the arms.** "An order of the arms is fixed" is an equivalence `e : Fin K ≃ α`, an
   explicit argument of the learners, as for P000's `hy`. "The first arm" is the first in this order.
3. **Inputs.** `TwoAhead` is defined for all `lev : ℕ → ℝ` and `U : ℕ → ℕ`; the paper's conditions are
   the structure `TwoAhead.IsInput g lev U`, a hypothesis of the lemmas on the algorithm.
4. **Empirical laws.** The quantities at $t_\ell$ are P000's `HY.count`, `HY.pseudoMean 0` and
   `HY.pseudoKinf 0` (no pseudo-observation). `HY.pseudoKinf` is a supremum over dual parameters; it
   is the paper's infimum below level 1 only. `empKinf` is `HY.pseudoKinf 0` below level 1 and
   $+\infty$ from level 1 on, and `empKinf_eq_dInf` proves that it is `dInf unitLaws` at the
   empirical law for rewards in $[0,1]$, a positive count and a level $\mu\ge0$. The closest notion
   is P004's `Incognita.StochasticBandits.imedKinf`, the divergence in the index of IMED: also a dual
   supremum below level 1 and $+\infty$ from level 1 on, but of the whole history. `empKinf` adds the
   cutoff `r`, which `TwoAhead` needs ($t_\ell$, not the current round); at the cutoff `n` the two are
   equal for rewards at most 1, at every level (`Incognita.P014.empKinf_eq_imedKinf`).
5. **Candidates.** If no arm has $U_\ell$ pulls, the leader is the best empirical mean of *all* the
   arms (`bestSampled`), as in the paper. P012's `BSP.leader` and P000's `HY.reference` are the same
   notion with a threshold built in (half of a net size) and, for the second, LML's `argmax` instead
   of the first maximiser; `bestSampled` takes the cutoff and the threshold as arguments. `BSP.leader`
   is `bestSampled` at the cutoff $t_\ell$ and the threshold $\lceil U_\ell/2\rceil$
   (`Incognita.P014.leader_eq_bestSampled`); with `BSP.pseudoMean_leader_eq_reference`, at the net
   sizes of BSP this arm has the empirical mean of `HY.reference 0`.
6. **Rejection and targets.** $N_c\,\hat K_\ell(c)\ge h_\ell$ is an inequality in `ℝ≥0∞`. In the target,
   the quotient uses `toReal`: it is $0$ if $\hat K_\ell(c)=+\infty$, the paper's convention, and a
   rejected arm has $\hat K_\ell(c)>0$.
7. **Informed learners.** The learner for imposed grids of the paper is the family
   `fun g ↦ ta3 e g`. $\lfloor B_{\ell+1}/(2K)\rfloor$ is the division of natural numbers. $X\ge1$ is
   a hypothesis of the statements, not of the definition of `ta2`. The closest notion to the nets
   `Grid.informedNet` is P000's `Grid.netSize`, the net of HY and BSP: `netSize 2` is $U_1=1$ and
   $U_{\ell+1}=\lceil(\log t_\ell)^2\rceil$, with no level as argument and no cut to the batch length.
   At the level $\log t$, `informedNet` is this net with the cut (`Grid.informedNet_log`).
8. **Factors.** $y_k$, a function of $s_1,\dots,s_k$, is `y k : (Fin k → ℕ) → ℝ`, whose argument `i`
   is $s_{i+1}$. $y_k\ge1$ is not required by the definition (`isInput_factorLevel` holds without it).
   The factor `lastRatio` of `ta0Adaptive` is the growth ratio $x_k$ of P006, `Grid.ratio`, on the
   ends of a grid (`lastRatio_eq_ratio`); applied to `g.factorThin lastRatio hK`, this says that the
   factors of $\mathsf{TA}_0$ are the ratios of its own thinned grid. It is a separate definition
   because a factor must be a function of the finite sequence $(s_1,\dots,s_k)$: the thinned grid is
   still being built when the factor is read.
9. **The thinned grid, the levels and the nets are defined together** in the paper. In Lean the level
   is first a function of an arbitrary sequence of ends (`levelOn y s k t`), then the ends are defined
   by recursion on finite prefixes (`factorPrefix`), and `factorSeq_succ` is the paper's recursion
   with the level of the full sequence. P011's thinned grid `Grid.thinSeq` has the same search: each
   step of `factorSeq` and of `thinSeq` is `Grid.endFrom` of a lower bound, $s_k+2KU_{k+1}$ for the
   first (`factorSeq_succ`) and $\lceil\tilde t_k^{\,y}\rceil$ for the second
   (`thinSeq_succ_succ_eq_endFrom`). The exponent of `thinSeq` is constant and it has no levels,
   whereas the factors and the levels of `factorSeq` depend on the past ends. The nets
   `Grid.factorNet` are $\lceil\mathrm{lev}_{s_k}^2\rceil$ where P000's `Grid.netSize 2` is
   $\lceil(\log t_\ell)^2\rceil$; if all the factors are 1, they are `netSize 2` of the thinned grid
   (`Grid.factorNet_one`).
10. **Levels before $s_1$.** The paper defines $\mathrm{lev}_t$ for $t\ge s_1$. In Lean, for $t<s_1$, it is
    the level at $s_1$; no statement reads it, since `TwoAhead` uses its levels from the round
    $s_1+1$ on.
11. **Upper limits and suprema.** $\limsup_\ell x_\ell\le X$ is taken in `EReal`, where it is $+\infty$ for
    unbounded ratios. The factors $\varrho$ and $\varrho^\circ$ are in `ℝ≥0∞`, since they may be infinite
    (Corollary `cor:three`); the real sequence inside is nonnegative, so `ENNReal.ofReal` changes
    nothing. The factors are defined for every family of learners; the consistency on the class,
    which the paper puts in the definition, is a hypothesis of the statements.
12. **The ends $r_k$.** They are numbered from 1 with `Nat.nth` on the ranks. If there are fewer than $k$
    of them, `longRank g k` and `longEnd g k` are 0; the class $\mathcal G^\circ_X$ asks for infinitely many.
    $r_k^+$ is `g.t (g.longRank k + 1)`.
13. **Seeing up to a power.** "The same ends in $[1,t^Y]$" compares the sets of ends, not their ranks. That
    each $\pi^g$ is batched on $g$, a part of "learner for imposed grids", is a field of the structure.
14. **Assumption `ass:level` and the constants** take numbers as arguments: the smallest gap
    $\underline\Delta$, the best mean, $\mathcal K_a$. `TwoAhead.instanceRemainder ν a X` is $\mathcal R(\nu,a,X)$.
    $X\ge1$, $i_0\ge1$ and `TwoAhead.IsInput` are separate hypotheses of the statements.
15. **One linear program for three nodes.** $\Gamma_\ell(\vartheta)$, $v(\nu)$ of Corollary `cor:logbatch` and $F(n,m)$ of
    Lemma `lem:sharing` are the minimum of $\sum_a w_a\kappa_a$ under $\kappa\ge lo$ and
    $\sum_a\max(m_i(a)-\kappa_a,0)\le D_i$: this is `sharingValue`, with one constraint for the last two. A
    minimum is written as an infimum in `ℝ`, which is 0 if no $\kappa$ satisfies the constraints. That the
    minimum of $\Gamma_\ell$ is attained is a claim of Lemma `lem:bench`, to be frozen with it.
16. **$\beta_\ell(\vartheta)$** is a supremum in `ℝ` over a finite set, not empty when $\vartheta_{\ell+1}\ge0$, hence a
    maximum (`Grid.exists_windowLevel_eq`).
17. **Plans.** `IsPlan ψ γ` does not mention the grid, since the conditions of Definition `def:plan` do not
    depend on it. The sequences are monotone on the ranks $\ell\ge1$ only. In `Grid.PlanFits`, $k_0\ge1$
    and `IsPlan` are separate hypotheses.
18. **Inputs of the rules (a)-(d).** They take a structure `Prepare.Input`: the ends as a sequence
    `ℕ → ℕ`, the plan, the set of ranks treated as hurried, and $k_0$. `Prepare` on $g$ uses
    `Prepare.gridInput g ψ γ k₀`; the learner of Definition `def:horizonlearner` uses the ends $r_k$,
    which are not a grid when there are finitely many of them, and the empty set of hurried ranks.
19. **The last rounds.** Rule (d) fixes the arm of each round. With $r=t_{\ell+1}-n$ rounds left at the
    round `n`, this one included, the arm $c$ is pulled when $r$ is in $(A_c, A_c+m_c]$, where $m_c$ is
    the number of pulls of $c$ and $A_c$ the number of pulls of the arms after $c$ in the order
    "decreasing empirical mean, then `e`". If no arm is concerned, the played arm is pulled. The pulls
    always fit in the batch (`Prepare.Input.sum_missing_le`), so this is the only reading.
20. **Following `Prepare` from a rank** is a condition on a trajectory (`Prepare.Input.Follows`); a
    statement on a learner asks for it almost surely. The first clause is "every arm has at least one
    pull at $t_{k_0}$".
21. **The learner that sees up to a power.** $r_j=+\infty$ is `g.longEnd j = 0`, and `Grid.LongEndLE` is
    false then. If there is no $r_1$, the arms are pulled in turn forever. $Y>1$, $Z>1$ are hypotheses of
    the statements.
22. **The sub-grid** is built by recursion on the ranks in $g$ of the kept ends, with `sInf` for "the
    smallest". The existence of $u'$ is a condition of `Grid.keptStep`, since `sInf ∅ = 0`. The conditions
    on $g$ (bounded ratios) and on $\vartheta$ are hypotheses of the statements.
23. **Along a set of ranks.** "As $\ell\to\infty$ in $I$" is `∀ᶠ ℓ in atTop, ℓ ∈ I → …`. The sequence $(q_\ell)$ is a
    function on `ℕ`, whose values outside $I$ are not used. The limits along the even and the odd ranks of
    Corollary `cor:infinite`(iii) are limits in $m$ at $\ell=2m$ and $\ell=2m+1$.
24. **The maximum over the hurried ends** in Theorem `thm:dichotomy`(ii) is `sSup` in `ℝ` of a finite set, with
    `sSup ∅ = 0`, the paper's convention.
25. **Where the learner is quantified.** In `skip_short_batches`, `dichotomy_lower` and `liminf_lower` the
    learner is a variable of the theorem, and the witness is HY. In `critical_batch_lengths` the grid is
    chosen first, so that the learner is quantified after it. In `infinite_ratio_lower` it is quantified in
    the conclusion, as in the paper, and the witness covers the hypotheses on the grid only. That a
    learner is consistent on such a grid is a part of `infinite_ratio_upper`.
26. **The tilted measure.** Definition `def:Q` changes the laws after $t_\ell$, P012's `tiltedMeasure` after
    $t_{\ell-1}$: $\mathbb Q$ is `tiltedMeasure alg g (ℓ + 1) ν νG`. The instances `νG` and `νρ` ($\nu$ with the law of
    $a$ replaced) are given by equations with `Function.update`, as in P000. The boundary tilt is written out
    as in P000's `boundary_tilts_mix`, since the library has no definition of it.
27. **The likelihood ratio** $\Lambda^\rho$ is P012's `logLikelihoodRatio` (values in `EReal`, $\log0=-\infty$) for the
    densities `Measure.rnDeriv` at the arm $a$ and $1$ at the other arms. Another version of the densities
    changes $\Lambda^\rho$ on a $\mathbb Q$-null set only. P012's `IsTiltComparable` is not used: it singles
    out an arm whose law does not change (the best one in P012) and lets all the others change, whereas here
    only the law of $a$ changes and the lemmas name no other arm.
28. **Bounded ratios.** $\limsup_\ell x_\ell<\infty$ is `∃ X, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X`. In the classes
    $\mathcal G_X$, where the bound $X$ itself matters, the upper limit is in `EReal` (decision 11).
29. **The values $p_k$** are `if k ≤ 1 then X ^ 2 else if k = 2 then X else 1`, for `k : ℕ`, in `ENNReal.ofReal`,
    since the factors are in `ℝ≥0∞`. The factor of the regret in `thm:price`(iii) has no name in the paper: it
    is written with `worstFactor`.
30. **Which learner.** `price_attained` is about the learners that the paper names ("one can take"), hence it
    implies that a learner exists. "Depends on $K$ (and $X_0$) only" is the order of the quantifiers: the learner
    comes before $\nu$, $a$ and $X'$. The order `e` of the arms is a variable of the statements.
31. **Membership in the models** is frozen once, in `learners_infoModel`, for `lem:member`, `thm:main`(ii) and
    `thm:conv`; `price_attained` and `three_ends_sufficient` repeat the part that belongs to their results.
32. **Where the learner is quantified**, continued. In `price_lower`, `price_regret_lower` and `adapt_lower` the
    learner is a variable, and the witness is HY with $X=1$. In `three_ends_necessary` it is quantified in the
    conclusion: that a learner is consistent on all the grids of $\bigcup_X\mathcal G_X$ is a part of `adapt_upper` and
    of `three_ends_sufficient`.
33. **Ends chosen in a grid.** In `thm:groups`, $r_1<r_2<\cdots$, completed by $r_0=0$, is a grid `r`, and `m k` is the
    rank of $r_k$ in `g`: $r_k^+$ is `g.t (m k + 1)`. A relation `g.IsFiner r` would not give this rank. The learner
    of (ii) is `ta3 e r`. $k(\ell)$ is an `sInf` of natural numbers over a set that is not empty. The hypothesis of
    (iii) is inside its conjunct, so that (i) and (iii) are one statement.
34. **The grid of `cor:logbatch`** is given by equations on the ranks `m n` of the ends $u_n$, which determine it.
    The corollary is one frozen statement. The learners of its first claim are quantified in the conclusion, so the
    witness covers the grid only; that a learner satisfies the hypotheses of the first claim is a part of the
    second one. $v(\nu)$ is `sharingValue` with one constraint.
35. **The minimum in `lem:bench`** is attained: `IsLeast` of the set of the values of the objective, at `benchmark`.
    The claims without "for $\ell$ large" are for every rank $\ge1$.
36. **"Depends on $Y$ only"** in `lem:sees` is the order of the quantifiers: $t_0$ comes before the arms, their
    order, $Z$ and the grids. The part on the actions and the rewards is `IsBatched`, claimed at every round.
37. **The setting of the lemmas on `TwoAhead`** is described once, in the docstring of `explicit_bound`: any `lev` and `U`
    with `TwoAhead.IsInput`, $\nu\in\mathcal P$ with a sub-optimal arm, $X\ge1$, $i_0\ge1$ and `TwoAhead.LevelFits`. "The learner
    satisfies Assumption `ass:level`" (`lem:informed`, `lem:thinned`) is `LevelFits` for its grid, levels and nets, with
    $X\ge1$ and $i_0\ge1$ in the conclusion; `IsInput` is not a part of the assumption, and is proved for these learners
    in `Incognita/P014/Checks.lean`.
38. **Claims on the run** (`lem:service`, `lem:decomp`, `lem:targets`) hold almost surely under `trajMeasure`, for all the
    ranks, rounds and arms at once. The statistics at $t_\ell$ are read on `IT.hist (g.t ℓ) ω`, and $N_c(t)$ is
    `pullCount IT.action c t ω`, $t$ being the paper's round. The three terms of `lem:decomp` are natural numbers, and
    its maximum is `Finset.sup` in `ℕ`, which is 0 on the empty set.
39. **The event $\mathcal E_e$** of `lem:targets` and `lem:tail` is written out in both statements. $\hat K_e(a)$ is in `ℝ≥0∞`: the
    case $+\infty$, where the distance to $\mathcal K_a$ is infinite, is a separate alternative. The series of `lem:tail` are
    `tsum` over the subtypes $\{n\in\mathbb N:n>y\}$, $\{n>y/\bar\kappa\}$ and $\{n>y/X\}$; they converge
    (`TwoAhead.rates_pos`).
40. **The rewards of `lem:kdev`** are a sequence of independent variables of law $\nu_a$ on any probability space, as in
    P000's `kinf_lower_deviation`; neither the grid nor `TwoAhead` enters.
41. **The bounds on the factors** in `lem:thinned`, $1\le y_k\le\bar y$, are about the numbers $y_k(s_1,\dots,s_k)$ on the thinned
    grid itself, not about the functions: for the factors of $\mathsf{TA}_0$ they are false for some other sequences. The
    upper limits of (i) are in `EReal`.
42. **One run for `lem:prep-service`.** Its claims (i)-(iv) are deterministic, so they are stated for every run `ω` with
    `Prepare.Input.Follows`, without a learner or an instance. A learner that follows `Prepare` from rank $k_0$ has such runs
    almost surely. In all the lemmas on `Prepare` the input of the rules is a variable `P` with the equation
    `P = Prepare.gridInput g ψ γ k₀`, to shorten the statements.
43. **The constants $C$ and $c_0$** of `lem:prep-leader`, `lem:prep-counts` and `lem:prep-bad` depend on $\nu$, $K$, $g$, $k_0$, $\psi$ and
    $\gamma$ in the paper: they are chosen before the order of the arms, the learner and $\ell$. In `lem:prep-bad` the arm $a$ is
    fixed before them, as in the paper. The learner is any `alg` batched on `g` whose runs follow the rules almost surely under $\nu$.
    "Outside an event of probability at most $p$" is a bound on the probability of the complement of the claim.
44. **The variables $W_\ell$** of `lem:prep-path` are functions on the runs, integrable (otherwise the integral would be 0 in Lean),
    and may depend on the learner. $o(\psi_\ell)$ is `=o[atTop]`.
45. **`lem:sharing`** is about `Prepare` itself ($k_0=1$), so its claim is almost sure under `trajMeasure`. $F(n,m)$ is `sharingValue`
    with one constraint, as $v(\nu)$ in `cor:logbatch`: an infimum, over a set that contains $\kappa=m$.
46. **The common value of the two benchmarks** (after `thm:allgrids`). The benchmarks depend on $\nu$, so their agreement,
    $\Gamma_\ell(\vartheta)/\Gamma_\ell(w)\to1$, is a condition on each $\nu$, and the learner is chosen before $\nu$. This is stronger than
    the form of SC3, where the agreement is assumed for every $\nu$ at once. The paper does not name the constant window: it is any
    $w>0$. The claims are stated for both benchmarks. "Optimal among the learners with logarithmic regret" has two halves: one
    learner attains the value, with a regret $O(\log t_\ell)$, and no learner with such a regret does better.
47. **Groups at most $C\log t_\ell$ long or much longer** (after `thm:allgrids`). A group that follows $t_\ell$ is the set of the
    batches $\ell+1,\dots,q$, of length $t_q-t_\ell$, for any $q>\ell$. "Much longer" is at least $\omega_\ell\log t_\ell$ for one sequence
    $\omega_\ell\to\infty$, the same for all $q$. The first claim, the equality of the benchmarks for large $\ell$, is more than the
    agreement at first order of the paper; it is what SC3 (b) says.
48. **The lower bound of a horizon on $\mathcal G_X$** (after `thm:horizon`). Both the supremum and the consistency are over `gridClass`:
    the hypothesis on the learner is weaker than in `horizon_lower`, as SC2 asks.
49. **No positivity for the sequence $s$** (after `cor:infinite`). SC4 has $s_\ell>0$. In Lean $s$ is any real sequence: the lower
    bound for one learner already gives $s_\ell>0$ for large $\ell$, since the counts are nonnegative and $x/0=0$. That bound is
    for all the learners batched on the grid and consistent, not only those with some rate.

## Back-translations

The frozen statements, read from Lean alone. In all of them the arms are a finite set of $K\ge2$ elements,
$t_\ell$ are the ends of the grid `g`, $N_a(t_\ell)$ is the number of pulls of $a$ in the first $t_\ell$ rounds,
$\mathcal K_a$ is `dInf unitLaws (ν a) m⋆` as a real number, "consistent" is at the ends of `g` on the class
`unitBandits`, and `ν` is in this class with `0 < gap ν a`.

- `skip_short_batches`: let `alg` be batched on `g` and consistent, `I` an infinite set of ranks $\ge1$ and
  $q_\ell\ge\ell+1$ on `I`. If there are constants with $t_{q_\ell}-t_{\ell+1}\le C\log t_{q_\ell+1}$ and
  $E_\nu[N_a(t_{\ell+1})]\le C'\log t_{q_\ell+1}$ for all large $\ell\in I$, then for every $c<1/\mathcal K_a$,
  $E_\nu[N_a(t_\ell)]/\log t_{q_\ell+1}>c$ for all large $\ell\in I$. Differences with `thm:short`: none but the form.
- `critical_batch_lengths`: for every $C>0$ there is a grid with $\limsup x_\ell=2$ and
  $t_\ell-t_{\ell-1}\ge C\log t_{\ell-1}$ for $\ell\ge2$ such that, for every batched consistent learner, every $\nu$ and
  $a$, and every $c<2/\mathcal K_a$, $E_\nu[N_a(t_\ell)]/\log t_{\ell+2}>c$ for infinitely many $\ell$. Differences with
  `cor:critical`: none but the form.
- `dichotomy_lower`: `alg` batched and consistent, `J` an infinite set of ranks $\ge1$ on which
  $E_\nu[N_a(t_{\ell+1})]\le C\log t_{\ell+2}$ for large $\ell$. For every $c<1/\mathcal K_a$,
  $E_\nu[N_a(t_\ell)]/\log t_{\ell+2}>c$ for all large $\ell\in J$. This is `thm:dichotomy`(i).
- `dichotomy_upper`: for every grid and every plan $(\psi,\gamma)$ that fits it from rank 1, there is a learner
  batched on `g` such that, for every $\nu$ and $a$ and every $c>1$, for all large $\ell$, $E_\nu[N_a(t_\ell)]$ divided by
  the maximum of $\psi_\ell/\mathcal K_a$ and of the numbers $2\gamma_j\log t_{j+1}$, $2\le j\le\ell$, $\psi_{j-1}<\log t_{j+1}$, is less
  than $c$. This is `thm:dichotomy`(ii).
- `dichotomy_upper_prepare`: for every numbering `e` of the arms, every grid and every plan that fits it from
  rank 1, the learner `prepare e g ψ γ` has the bound of `dichotomy_upper`. If moreover the maximum of this
  bound is at most $C\,t_\ell^{\,p}$ for large $\ell$, with $C$ depending on $\nu$, $a$ and $p$, for every $\nu$, $a$ and
  $p>0$, this learner is consistent. These are the two sentences on the learner of (ii) after
  `thm:dichotomy`. The numbering is the fixed order of `def:prepare`.
- `infinite_ratio_lower`: let $x_\ell\to\infty$, $(t_\ell-t_{\ell-1})/\log t_{\ell+2}\to\infty$ and
  $\log\log t_{\ell+2}/\log t_\ell\to0$. For every batched consistent learner, every $\nu$ and $a$:
  $E_\nu[N_a(t_\ell)]/\log t_{\ell+1}$ is eventually above every $c<1/\mathcal K_a$, and infinitely often above every real $c$.
  This is `cor:infinite`(i).
- `infinite_ratio_upper`: on the same grids, for every $\vartheta_\ell\to\infty$ there is a batched consistent learner with
  $E_\nu[N_a(t_\ell)]\le\vartheta_\ell\log t_{\ell+1}$ for all large $\ell$, for every $\nu$ and $a$. This is `cor:infinite`(ii).
- `infinite_ratio_parity`: on the same grids, there is a batched consistent learner with
  $E_\nu[N_a(t_{2m})]/\log t_{2m+1}\to1/\mathcal K_a$ and $E_\nu[N_a(t_{2m+1})]/\log t_{2m+3}\to1/\mathcal K_a$ for every $\nu$ and $a$,
  and one with $E_\nu[N_a(t_{2m+1})]/\log t_{2m+2}\to1/\mathcal K_a$ and $E_\nu[N_a(t_{2m})]/\log t_{2m+2}\to1/\mathcal K_a$. This is
  `cor:infinite`(iii).
- `infinite_ratio_example`: for every $K\ge2$ there is a grid for $K$ arms with $t_1=\max(3,K)$ and
  $t_{\ell+1}=t_\ell^{\,\ell+1}$ for $\ell\ge1$, and it satisfies the three hypotheses of `infinite_ratio_lower`. This is
  the example after `cor:infinite`.
- `liminf_attained`: if $x_\ell\to x>1$, there is a batched consistent learner such that, for every $\nu$ and $a$,
  $E_\nu[N_a(t_\ell)]/\log t_\ell$ is eventually above every $c<x/\mathcal K_a$ and infinitely often below every
  $c>x/\mathcal K_a$. This is the first claim of `cor:liminf`.
- `liminf_lower`: if $x_\ell\to x>1$ and `alg` is batched and consistent, $E_\nu[N_a(t_\ell)]/\log t_\ell$ is eventually
  above every $c<x/\mathcal K_a$; if moreover $E_\nu[N_a(t_\ell)]\le C\log t_\ell$ for large $\ell$, it is eventually above every
  $c<x^2/\mathcal K_a$. These are the two last sentences of `cor:liminf`. "Batched on $g$" is explicit in Lean.
- `change_of_measure`: `alg` is batched on `g`; $G$ is a law on $[0,1]$ of mean $m^\star$,
  $G=f\nu_a+c_G\delta_1$ with $f$ between $e^{-C}$ and $e^C$, $\nu_a$-a.s.; $\rho=(1-s)G+s\delta_0$ or $(1-s)G+s\delta_1$, $0<s<1$; $1\le\ell<q$.
  $\mathbb Q$ is the law of the run when the rewards have the laws $\nu$ in the first $t_\ell$ rounds, and then the laws
  $\nu$ with $G$ in the place of $\nu_a$. $\Lambda$ is the sum of $\log(d\nu_a/d\rho)$ at the rewards of $a$ in the first $t_\ell$ rounds and of
  $\log(dG/d\rho)$ at those of the next rounds, up to $t_q$. For every event $F$ generated by the first $t_{q+1}$
  actions, $\int_Fe^{-\Lambda}d\mathbb Q$ is at most the probability of $F$ for the instance $\nu$ with $\rho$ in the place of $\nu_a$.
  The pair $(N_a(t_\ell),N_a(t_{\ell+1}))$ has the same law under $\mathbb Q$ and under $P_\nu$. This is `lem:change`.
- `likelihood_ratio_typical`: same setting. If $\log(d\nu_a/d\rho)$ is $\nu_a$-a.s. in an interval of length $D>0$ and
  $\log(dG/d\rho)$ is $G$-a.s. in another one, then for $\varepsilon>0$ and $z\ge0$ the $\mathbb Q$-probability that $\Lambda$ is at least
  $N_a(t_\ell)(KL(\nu_a,\rho)+\varepsilon)+(N_a(t_q)-N_a(t_\ell))(KL(G,\rho)+\varepsilon)+z$ is at most $e^{-8\varepsilon z/D^2}$. This is `lem:typical`.
- `main_lower`: the ratios of `g` are eventually at most some number; `alg` is batched and consistent;
  $E_\nu[N_a(t_\ell)]\le C\log t_\ell$ for large $\ell$. For every $c<1/\mathcal K_a$, $E_\nu[N_a(t_\ell)]/\log t_{\ell+2}>c$ for all
  large $\ell$. This is `thm:main`(i).
- `main_upper`: on a grid with ratios eventually bounded and $(t_\ell-t_{\ell-1})/\log t_\ell\to\infty$, for every
  numbering `e` of the arms, `ta3 e g` is consistent and $E_\nu[N_a(t_\ell)]/\log t_{\ell+2}\to1/\mathcal K_a$ for every $\nu$ and
  $a$. This is `thm:main`(ii), without $\mathsf{TA}_3\in\mathcal M_3$, which is in `learners_infoModel`.
- `main_regret_lower`: as `main_lower`, with logarithmic counts for every sub-optimal arm: the sum
  $\sum_c\Delta_cE_\nu[N_c(t_\ell)]$ divided by $\log t_{\ell+2}$ is eventually above every number smaller than
  $\sum_{\Delta_c>0}\Delta_c/\mathcal K_c$. `main_regret_upper`: on the grids of `main_upper`, for `ta3 e g`, this quotient tends to
  this constant, for every $\nu$ of the class. These are the two halves of `thm:main`(iii).
- `convergent_uninformed`: if $x_\ell\to x\ge1$, `ta0Adaptive e g` is consistent; for every $\nu$ and $a$ and every
  $c>x^2/\mathcal K_a$, $E_\nu[N_a(t)]/\log t<c$ for all large rounds $t$, and $E_\nu[N_a(t_\ell)]/\log t_\ell\to x^2/\mathcal K_a$. This is
  `thm:conv`.
- `price_lower`: let $X\ge1$, `k` a natural number, and `π` a family of the model `k` that is consistent on every
  grid of `gridClass K X`. Then `priceFactor π ν a X` is at least $X^2$ if $k\le1$, $X$ if $k=2$, and 1 otherwise.
  This is `thm:price`(i).
- `price_attained`: let $X\ge1$. `ta0 e X` is in the models 0 and 1, `ta2 e X` in the model 2, `ta3 e` in every
  model $k\ge3$; each is consistent on every grid of the class; their factors are $X^2$, $X$ and 1 for every $\nu$
  and $a$. This is `thm:price`(ii).
- `price_regret_lower`, `price_regret_attained`: the same bounds and the same values for the supremum over the
  class of the upper limit of $R_\nu(t_\ell)/(S(\nu)\log t_{\ell+2})$, for every $\nu$ that has a sub-optimal arm. This is
  `thm:price`(iii).
- `adapt_lower`: `π` as in `price_lower`. If $k\le1$, `priceFactor π ν a 1` is at least $X$; if $k=2$ and
  `priceFactor π ν a X` is finite, it is too. These are `thm:adapt`(i) and (ii).
- `adapt_upper`: for every $X_0>1$ there is a family of the model 2, consistent on the grids of all the classes
  `gridClass K X'`, $X'\ge1$, whose factor over the class of $X'$ is at most $X_0$ for every $X'\in[1,X_0)$, $\nu$ and
  $c$. This is `thm:adapt`(iii).
- `three_ends_necessary`: for every family of the model `k` that is consistent on the grids of all the classes: if
  $k\le1$ its factor is infinite for every $X\ge1$, and if $k=2$ it is infinite for every large $X$. These are
  `cor:three`(i) and (ii).
- `three_ends_sufficient`: `ta3 e` is in the model 3, is consistent on the grids of all the classes, and has factor
  1 for every $\nu$, $a$ and $X\ge1$. This is `cor:three`(iii).
- `learners_infoModel`: `ta3 e` is in the model 3, `ta2 e X` in the model 2 and `ta0 e X` in the model 0 for every
  $X\ge1$, and `ta0Adaptive e` in the model 0. This is `lem:member`.
- `benchmark_properties`: the ratios of `g` are eventually bounded, $\nu$ has a sub-optimal arm and `ϑ` is a window
  (non-decreasing and positive from rank 1, $O(\log t_\ell)$). There is $C$ with $\beta_j\le C\log t_j$ for all $j\ge1$. For
  every $\ell\ge1$, `benchmark g ν ϑ ℓ` is the least value of $\sum\Delta_a\kappa_a$ on the admissible $\kappa$, reached at one
  of them, and is at least $\log t_\ell\sum\Delta_a/\mathcal K_a$ (sums over the sub-optimal arms); for large $\ell$ it is at
  most $C'\log t_\ell$. For all large $\ell$, every $\kappa\ge0$ and every $j\ge\ell$ with $t_j\ge2t_\ell$,
  $\sum\max(\beta_j/\mathcal K_a-\kappa_a,0)\le t_j-t_\ell$. This is `lem:bench`.
- `allgrids_lower`: the ratios of `g` are eventually bounded, `alg` is batched and consistent, $\nu$ has a sub-optimal
  arm and the regret at $t_\ell$ is at most $C\log t_\ell$ for large $\ell$. For every number $w>0$ and every $c'<1$, the
  regret at $t_\ell$ divided by the benchmark of the window constant equal to $w$ is more than $c'$ for all large $\ell$.
  This is `thm:allgrids`(i).
- `allgrids_upper`: on a grid with ratios eventually bounded, for every window that tends to infinity there is a
  batched consistent learner such that, for every $\nu$ with a sub-optimal arm and every $c'>1$, the same quotient, with
  this window, is less than $c'$ for all large $\ell$. This is `thm:allgrids`(ii).
- `logbatch`: let $c>0$, $x>1$, and `g`, `m` with $m_1=1$, $t_1=\max(K,8)$ and, for $n\ge1$ and $j=m_n$:
  $m_{n+1}=j+3+n$, $t_{j+1}=t_j+\lceil c\log t_j\rceil$, $t_{j+2}=\lceil t_{j+1}^x\rceil$, $t_{j+3}=\lceil t_{j+2}^x\rceil$, and each of
  the $n$ next ends is twice the one before it. Let $v(\nu)$ be the infimum of $\sum\Delta_a\kappa_a$ for
  $\kappa_a\ge x/\mathcal K_a$ and $\sum\max(x^2/\mathcal K_a-\kappa_a,0)\le c$. For every batched consistent learner and every
  $\nu$ with a sub-optimal arm and regret at most $C\log t_\ell$ for large $\ell$, the regret at $t_{m_n}$ divided by
  $\log t_{m_n}$ is eventually more than every number below $v(\nu)$. There is one batched consistent learner whose
  regret is at most $C\log t_\ell$ for large $\ell$, with $C$ depending on $\nu$, for every $\nu$ of the class, and for
  which this quotient tends to $v(\nu)$ if $\nu$ has a sub-optimal arm. This is `cor:logbatch`.
- `groups_lower`: `r` is a grid whose $k$-th end is the end of rank $m_k$ of `g`; the ratios of `g` are eventually
  bounded; $(t_{m_k+1}-r_k)/\log r_k\to\infty$; $r_{k+1}-t_{m_k+1}\le C\log t_{m_k+1}$ for large $k$; `alg` is batched on
  `g` and consistent, with $E_\nu[N_a(t_\ell)]\le C'\log t_\ell$ for large $\ell$. For every $c<1/\mathcal K_a$,
  $E_\nu[N_a(r_k)]/\log r_{k+2}>c$ for all large $k$; if moreover $(r_{k+1}-t_{m_k+1})/\log t_{m_k+1}\to0$, then
  $E_\nu[N_a(t_\ell)]/\log r_{k+2}>c$ for all large $\ell$, with $k$ the least index such that $r_k\ge t_\ell$. These are
  `thm:groups`(i) and the lower bound of (iii).
- `groups_upper`: under the same hypotheses on `g` and `r`, for every numbering `e` of the arms, `ta3 e r` is batched
  on `g` and consistent at the ends of `g`; for every $\nu$ and $a$, $E_\nu[N_a(r_k)]/\log r_{k+2}\to1/\mathcal K_a$, and, if
  moreover $(r_{k+1}-t_{m_k+1})/\log t_{m_k+1}\to0$, $E_\nu[N_a(t_\ell)]/\log r_{k+2}\to1/\mathcal K_a$ with the same $k$ as
  above. These are `thm:groups`(ii) and the limit of (iii).
- `units_lower`, `units_attained`: let $X\ge1$. For every natural number `k` and every family of the model `k` that is
  consistent on every grid of `groupedGridClass K X`, `groupPriceFactor π ν a X` is at least $X^2$. `ta0 e X` is in the
  model 0, is consistent on these grids, and its factor is $X^2$ for every $\nu$ and $a$. This is `thm:units`.
- `horizon_lower`: let $X,Y\ge1$, and `π` a family of learners, `π g` batched on `g`, such that `π g` and `π g'` have
  the same policy at the round `n` when `g` and `g'` have the same ends in $[1,(n+1)^Y]$. If it is consistent on every
  grid of `groupedGridClass K X`, `groupPriceFactor π ν a X` is at least $\max(1,X^2/Y)$. This is `thm:horizon`(i).
- `horizon_upper`: let $X,Y\ge1$. For every $\varepsilon>0$ there is such a family, consistent on the same grids, whose
  factor is at most $\max(1,X^2/Y)+\varepsilon$ for every $\nu$ and $a$; if $Y=1$ or $X^2<Y$, there is one whose factor is
  at most $\max(1,X^2/Y)$. This is `thm:horizon`(ii).
- `subgrid_properties`: the ratios of `g` are eventually bounded and `ϑ` is a window that tends to infinity. For
  $k\ge2$, the end $s_{k+1}$ of `g.subGrid ϑ` is at least $s_k+\varphi(s_k)$; no end $t_\ell$ with $s_k<t_\ell<s_{k+1}$ is
  critical; and $s_{k+1}$ minus the end of `g` after $s_k$ is at most $4\varphi(s_{k+1})$. For every $c>1$, the quotient of
  the logarithms of these two ends is less than $c$ for large $k$. This is `lem:subgrid`.
- `horizon_sees`: for every $Y>1$ there is $t_0$ such that, for every set of at least two arms, every numbering `e` and
  every $Z>1$, `prepareHorizon e Y Z g` is batched on `g` for every `g`, and if $n+1\ge t_0$ and two grids have the same
  ends in $[1,(n+1)^Y]$, the learners of these grids have the same policy at the round `n`. This is `lem:sees`.

In the next ones, "the setting" is: `lev` is at least 1 and non-decreasing from $t_1$ on, $U_1=1$ and
$1\le U_{\ell+1}\le\lceil h_\ell^2\rceil$ with $h_\ell=\mathrm{lev}(t_\ell)$; $X\ge1$, $i_0\ge1$ and `LevelFits g lev U Δ X i₀` (below), $\Delta$
being the smallest positive gap of $\nu$. The learner is `twoAhead e g lev U`; $b_\ell$, $\hat K_\ell(c)$ and the targets
$n_{\ell,c}(u)$ are computed on the rounds before $t_\ell$.

- `explicit_bound`: in the setting, for every $t\ge t_1$, the expected number of pulls of $a$ in the first $t$ rounds is at
  most $\mathrm{lev}(t)/\mathcal K_a+2X^{1/3}\mathrm{lev}(t)^{2/3}/\mathcal K_a+t_{i_0+3}$ plus the number
  `instanceRemainder ν a X`. This is `thm:explicit`.
- `uniform_bound`: let $X\ge1$ and `g` with $x_\ell\le X$ and $2K\lceil(\log t_{\ell+1})^2\rceil\le t_\ell-t_{\ell-1}$ for all $\ell\ge2$. For
  `ta3 e g` and every $\ell\ge1$, $E_\nu[N_a(t_\ell)]$ is at most
  $L/\mathcal K_a+2X^{1/3}L^{2/3}/\mathcal K_a+\max(t_1^{X^3},e^{7X^3/\Delta^2})$ plus the same number, $L=\log t_{\ell+2}$. This is
  `cor:uniform`.
- `every_target_reached`: in the setting, almost surely, for every $\ell\ge i_0$: every arm that is not rejected at $t_\ell$
  has at least $U_{\ell+1}$ pulls before $t_{\ell+1}$; $b_\ell$ has at least $U_{\ell+1}$ pulls there, or no arm has; every arm $c$
  rejected at $t_\ell$ has at least $\min(U_{\ell+1},(1+h_\ell^{-1/3})h_{\ell+1}/\hat K_\ell(c))$. This is `lem:service`.
- `suboptimal_leader_rare`: in the setting, for $\ell\ge i_0+2$, the probability that $b_\ell$ has a positive gap is at most
  $C_1e^{-\Delta h_{\ell-1}/12}t_{\ell+1}^{-(1+\Delta/6)}$, with `leaderConst K m⋆ Δ` for $C_1$. This is `lem:leader`.
- `count_decomposition`: in the setting, almost surely, for every $j\ge i_0+3$ and $t_j<t\le t_{j+1}$, the number of pulls of
  $a$ in the first $t$ rounds is at most $t_{i_0+3}$, plus the sum of $t_{i+1}-t_i$ over the $i\in[i_0+3,j]$ with $b_i=a$, plus the
  largest $n_{i,a}(\min(t,t_{i+1}))$ over the other $i$ of this interval (0 if there is none). This is `lem:decomp`.
- `targets_le`: in the setting, almost surely, for every $i\ge i_0+3$ and $t_i<u\le t_{i+1}$, if $b_i\ne a$, then $n_{i,a}(u)$ is at
  most $\mathrm{lev}(u)/\mathcal K_a+2X^{1/3}\mathrm{lev}(u)^{2/3}/\mathcal K_a+3$, plus $U_{i+1}$ if, for $\ell=i$ or
  $\ell=i-1$, $b_\ell\ne a$ and $\hat K_\ell(a)$ is infinite or at distance more than $h_\ell^{-1/3}\mathcal K_a/4$ from $\mathcal K_a$. This is
  `lem:targets`.
- `wrong_estimates_rare`: in the setting, for every $y\ge0$, the probability that this event holds for some $\ell\ge i_0+2$ with
  $h_\ell>y$ is at most the sum of the four terms $P_1(y),\dots,P_4(y)$ of the paper. This is `lem:tail`.
- `empirical_divergence_tail`: let $Y_0,Y_1,\dots$ be independent of law $\nu_a$. For $n\ge1$, the probability that the
  divergence at $m^\star$ of the empirical law of $Y_0,\dots,Y_{n-1}$ is at distance more than
  $\min(\mathcal K_a,1)(\bar\kappa n)^{-1/3}/8$ from $\mathcal K_a$ is at most $D_an^{2/3}e^{-c_an^{1/4}}$. This is `lem:kdev`.
- `twoAhead_limsup`: in the setting, for some $X\ge1$ and $i_0\ge1$, for every $c>1$ and all large rounds $t$,
  $\mathcal K_aE_\nu[N_a(t)]/\mathrm{lev}(t)<c$. This is `lem:asym`.
- `informed_fit`: let $\nu$ have a sub-optimal arm. If the ratios of `g` are eventually bounded and
  $(t_\ell-t_{\ell-1})/\log t_\ell\to\infty$, the level and the nets of `ta3 e g` satisfy `LevelFits` for some $X\ge1$ and $i_0\ge1$. For
  $X\ge1$ and `g` in `gridClass K X`, those of `ta2 e X g` satisfy it with $X+1$, for some $i_0\ge1$. This is
  `lem:informed`.
- `uninformed_fit`: the ratios of `g` are eventually bounded, and the factors, computed on the thinned grid $(s_k)$ that
  they define, are in $[1,\bar y]$ for some $\bar y$. Then $\limsup\log s_{k+1}/\log s_k\le\limsup x_\ell$, and this quotient tends to
  $x$ if $x_\ell$ does. If moreover, for every $c<1$, $y_{k-1}^2\log s_k/\log s_{k+2}>c$ for all large $k$, then for every $\nu$ with a
  sub-optimal arm the levels and the nets of the uninformed learner satisfy `LevelFits` on $(s_k)$, for some $X\ge1$ and
  $i_0\ge1$. This is `lem:thinned`.

In the next ones, $(\psi,\gamma)$ is a plan, $V_\ell$, $V^-_\ell$ are the nets, and $d_\ell$ (played arm), $d^\circ_\ell$ (reference),
$\hat q_\ell(c)$, the rejection and the request $\zeta_\ell(c)$ are those of the rules below for `prepare`, computed on the rounds before
$t_\ell$. A run follows the rules from rank $k_0$ if every arm is pulled before $t_{k_0}$ and every action of the batches $\ell+1$,
$\ell\ge k_0$, is the one of the rules, with $k_0$ in the place of 1 in the rule of the played arm. "The setting" is: $k_0\ge1$, the
plan fits `g` from rank $k_0$ (`PlanFits`), $\nu$ is in the class and has a sub-optimal arm; the learners are the algorithms
batched on `g` whose runs follow the rules from rank $k_0$ almost surely under $\nu$, for some numbering of the arms.

- `prepare_requests_met`: for every grid, plan and $k_0\ge1$, `prepare e g ψ γ` is batched on `g`. For every run that follows the
  rules from rank $k_0$ and every $\ell\ge k_0$, before $t_{\ell+1}$: $d_\ell$ and every arm that is not rejected at $t_\ell$ have at least
  $V_{\ell+1}$ pulls; every rejected arm $c$ has at least $\min(V_{\ell+1},(1+\psi_\ell^{-1/3})\psi_{\ell+1}/\hat q_\ell(c))$, the quotient being 0
  if $\hat q_\ell(c)$ is infinite; if $\psi_\ell<\log t_{\ell+2}$, every arm has at least $V^-_{\ell+1}$; every arm $c\ne d_\ell$ has exactly
  $\max(N_c(t_\ell),\zeta_\ell(c))$; and $d^\circ_{\ell+1}$ has at least $V_{\ell+1}$. This is `lem:prep-service`; $d^\circ_\ell$ is never
  rejected, so it is among the arms of the first claim.
- `prepare_leader_rare`: in the setting, there is $C>0$ such that, for all these learners and every $\ell\ge k_0$, the
  probability that $d_\ell$ has a positive gap is at most $Ct_{\ell+1}^{-(1+\Delta/3)}$, and the probability that $d^\circ_\ell$ has one is
  at most $Ct_\ell^{-(1+\Delta/3)}$, $\Delta$ being the smallest positive gap. This is `lem:prep-leader`.
- `prepare_min_count`: in the setting, there are $C,c_0>0$ such that, for all these learners and every $\ell>k_0$, the
  probability that some arm $c$ and some $j\ge\ell$ have $N_c(t_j)<\psi_j/\log(2/(1-m^\star))$ is at most $Ce^{-c_0\psi_{\ell-1}}$. This
  is `lem:prep-counts`.
- `prepare_wrong_estimates_rare`: in the setting, with `0 < gap ν a`, there are $C,c_0>0$ such that, for all these learners and
  every $\ell\ge k_0$, the probability that for some $j\ge\ell$ the number $\hat q_j(a)$ is infinite or at distance more than
  $\psi_j^{-1/3}\mathcal K_a/4$ from $\mathcal K_a$ is at most $Ce^{-c_0(\log t_\ell)^{1/4}}$. This is `lem:prep-bad`.
- `prepare_count_le`: in the setting, with `0 < gap ν a`, for each of these learners there are integrable functions
  $W_\ell\ge0$ on the runs with $E_\nu[W_\ell]=o(\psi_\ell)$ such that, almost surely, for every $\ell\ge k_0$, $N_a(t_\ell)$ is at most $W_\ell$
  plus the maximum of $\psi_\ell/\mathcal K_a$ and of the numbers $2\gamma_j\log t_{j+1}$, $k_0<j\le\ell$, $\psi_{j-1}<\log t_{j+1}$. This is
  `lem:prep-path`.
- `prepare_sharing`: let $\psi_\ell\ge\log t_{\ell+2}$ for every $\ell\ge1$, and let $\nu$ be in the class with a sub-optimal arm. For
  almost every run of `prepare e g ψ γ`, all $k\ge1$ and $t_k\le t<t_{k+1}$: let $\eta$ be the largest distance, over the arms,
  between the empirical mean at $t_k$ and the mean. If $d_k$ has gap 0 and $\eta<\Delta/2$, then $\sum\Delta_cN_c(t)$ is at most
  $2\eta\sum N_c(t_{k+1})$ plus the infimum of $\sum\Delta_c\kappa_c$ over the $\kappa$ with $\kappa_c\ge N_c(t_k)$ and
  $\sum\max(N_c(t_{k+1})-\kappa_c,0)\le t_{k+1}-t$, all the sums being over the sub-optimal arms. This is `lem:sharing`.

The next ones are claims of the text that follows the results (SC1 to SC4 of `statement-corrections.md`), with the
conventions of the first list.

- `main_limsup_lower`: the ratios of `g` are eventually at most some number; `alg` is batched and consistent. For every
  $c<1/\mathcal K_a$, $E_\nu[N_a(t_\ell)]/\log t_{\ell+2}>c$ for infinitely many $\ell$. Nothing is assumed on the counts. This is the
  sentence of the paragraph "Scope" after `thm:main`. Difference with the text: none but the form.
- `horizon_lower_long_batches`: let $X,Y\ge1$, and `π` a family of learners that sees up to the power $Y$, as in
  `horizon_lower`. If it is consistent on every grid of `gridClass K X`, `priceFactor π ν a X`, the supremum over this class of
  the upper limit of $\mathcal K_aE_\nu[N_a(t_\ell)]/\log t_{\ell+2}$, is at least $\max(1,X^2/Y)$. This is the sentence of the paragraph
  "Interpretation" after `thm:horizon`. Difference with the text: none but the form (modelling decision 48).
- `allgrids_common_value`: the ratios of `g` are eventually bounded, $w>0$, and `ϑ` is a window that tends to infinity. Say that
  $\nu$ is good if the benchmark of `ϑ` divided by that of the constant window $w$ tends to 1. There is one batched consistent
  learner such that, for every $\nu$ of the class with a sub-optimal arm, the regret at $t_\ell$ is at most $C\log t_\ell$ for large
  $\ell$, with $C$ depending on $\nu$, and, if $\nu$ is good, the regret divided by either benchmark tends to 1. For every good $\nu$ with
  a sub-optimal arm and every batched consistent learner whose regret under $\nu$ is at most $C\log t_\ell$ for large $\ell$, the regret
  divided by either benchmark is eventually more than every $c'<1$. This is the first sentence on the two benchmarks in the
  paragraph "Interpretation" after `thm:allgrids`. Difference with the text: the agreement is a condition on each $\nu$ (modelling
  decision 46).
- `allgrids_benchmarks_agree`: the ratios of `g` are eventually bounded, $C>0$, $\omega_\ell\to\infty$, and for all $q>\ell\ge1$,
  $t_q-t_\ell$ is at most $C\log t_\ell$ or at least $\omega_\ell\log t_\ell$. There is a window that tends to infinity such that, for every $\nu$
  of the class with a sub-optimal arm, its benchmark is equal to that of the constant window $C$ for all large $\ell$, and their
  quotient tends to 1. This is the second sentence. Difference with the text: the equality for large $\ell$ is stated too (modelling
  decision 47).
- `infinite_ratio_no_benchmark`: on the grids of `infinite_ratio_lower`, for $\nu$ and $a$ fixed, no real sequence $s$ has both
  properties: for every batched consistent learner and every $c<1$, $E_\nu[N_a(t_\ell)]/s_\ell>c$ for all large $\ell$; and for one of
  them and every $c>1$, $E_\nu[N_a(t_\ell)]/s_\ell<c$ for all large $\ell$. This is the last sentence of the text after `cor:infinite`.
  Difference with the text: none in content (modelling decision 49).

The definitions, read back from Lean alone:

- `TwoAhead.next e g lev U n h`: if `n < t_1`, the arm of index `n mod K`. Otherwise let `ℓ` be the
  number of ends that are at most `n` (at least 1), `b` the arm of largest empirical mean on the
  rounds `< t_ℓ` among the arms pulled at least `U ℓ` times there (among all the arms if there is
  none), `m` this mean, and for each arm `c`, `K(c)` the divergence of its empirical law at the level
  `m`. The arm pulled is the first arm `c ≠ b` that was pulled, in the rounds `< n`, fewer times than
  its target; the target is `U (ℓ+1)` if `N_c K(c) < lev t_ℓ`, and otherwise the minimum of
  `U (ℓ+1)` and `⌈(1 + (lev t_ℓ)^(-1/3)) lev (n+1) / K(c)⌉ + 2`. If there is no such arm, it is `b`.
- `ta3 e g`: this rule with `lev t = log t_{j+2}` for `t_{j-1} < t ≤ t_j`, `U 1 = 1` and
  `U (ℓ+1) = max 1 (min ⌈(log t_{ℓ+2})²⌉ ⌊(t_{ℓ+1} - t_ℓ)/(2K)⌋)`. `ta2 e X g`: the same with
  `lev t = X log t_{j+1}` and the net computed from it.
- `taThinned e y g`: this rule on the grid `s` with `s_1 = t_1`, `s_{k+1}` the first end of `g` that
  is at least `s_k + 2K⌈(lev s_k)²⌉`, with `U (k+1) = ⌈(lev s_k)²⌉` and, for `s_k < t ≤ s_{k+1}`,
  `k ≥ 1`, `lev t` the largest of `1` and `y_j(s_1, …, s_j)² log min(t, s_{j+1})`, `1 ≤ j ≤ k`;
  `lev s_1 = max 1 (y_1(s_1)² log s_1)`. `ta0 e X`: all the factors are `X`. `ta0Adaptive e`:
  `y_1 = 1` and `y_k = log s_k / log s_{k-1}`.
- `priceFactor π ν a X`: the supremum, over the grids `g` with `limsup x_ℓ ≤ X` and
  `(t_ℓ - t_{ℓ-1}) / log t_ℓ → ∞`, of the upper limit of `𝒦_a E[N_a(t_ℓ)] / log t_{ℓ+2}`, the
  expectation being under `π g` run on the bandit `ν`.
- `groupPriceFactor π ν a X`: the same over the grids with `limsup x_ℓ ≤ X`, infinitely many ends
  `r_k` (those with `t_{ℓ+1} - t_ℓ > log t_ℓ`), `(r_k⁺ - r_k) / log r_k → ∞` and
  `(r_{k+1} - r_k⁺) / log r_k⁺ → 0`, with `log r_{k(ℓ)+2}` in the denominator, `k(ℓ)` being the least
  `k ≥ 1` with `r_k ≥ t_ℓ`.
- `TwoAhead.LevelFits g lev U Δ X i₀`: for every `ℓ ≥ i₀`, `h_{ℓ+1} ≤ X h_ℓ`,
  `h_ℓ ≥ (1 - Δ/8) log t_{ℓ+2}`, `U_{ℓ+1} ≥ 7 h_{ℓ+1} / Δ²`, `2 K U_{ℓ+1} ≤ t_{ℓ+1} - t_ℓ`, and
  `lev t_{ℓ+1} ≤ (1 + 2 / U_{ℓ+1}) lev v` for `t_ℓ < v ≤ t_{ℓ+1}` with `v + K U_{ℓ+1} ≥ t_{ℓ+1}`.
- `benchmark g ν θ ℓ`: the infimum of `∑ Δ_a κ_a` over the arms with `Δ_a > 0`, for `κ_a ≥ 0` with
  `∑ max(β_j / 𝒦_a - κ_a, 0) ≤ t_j - t_ℓ` for every `j ≥ ℓ`; `β_j` is the largest `log t_{q+1}` with
  `q ≥ j + 1` and `t_q ≤ t_{j+1} + θ_{j+1} log t_{j+1}`.
- `Grid.PlanFits g ψ γ k₀`: for every `ℓ ≥ k₀`, `ψ_ℓ ≥ log t_{ℓ+1}` and
  `γ_ℓ ≤ 1 + log t_{max(ℓ-2,1)}`; `(t_ℓ - t_{ℓ-1}) / ψ_ℓ → ∞`; `γ_ℓ → ∞`.
- `prepare e g ψ γ`: at a round `n < t_1`, the arm of index `n mod K`. For `t_ℓ ≤ n < t_{ℓ+1}`,
  `ℓ ≥ 1`: let `V_1 = 1` and `V_j = max 1 (min ⌈γ_j ψ_j⌉ ⌊(t_j - t_{j-1})/(2K)⌋)`. The reference is the
  arm of largest empirical mean on the rounds `< t_ℓ` among the arms with at least `V_ℓ` pulls there
  (among all the arms if there is none). The played arm is the reference if `ℓ = 1` or
  `ψ_{ℓ-1} ≥ log t_{ℓ+1}`, and otherwise the arm of largest empirical mean. An arm `c` other than the
  reference is rejected if `N_c q_c ≥ ψ_ℓ`, `q_c` being the divergence of its empirical law at the mean
  of the reference. An arm that is not rejected requests `V_{ℓ+1}`; a rejected arm requests
  `min V_{ℓ+1} ⌈(1 + ψ_ℓ^(-1/3)) ψ_{ℓ+1} / q_c⌉`, and at least
  `min V_{ℓ+1} ⌈γ_{ℓ+1} log t_{ℓ+2}⌉` if `ψ_ℓ < log t_{ℓ+2}`. Each arm other than the played arm is
  pulled as many times as its request exceeds its count at `t_ℓ`; these pulls are the last ones of the
  batch, arm after arm by decreasing empirical mean, the first arms first in case of ties. The played
  arm is pulled at the other rounds.
- `Prepare.Input.Follows (gridInput g ψ γ k₀) e ω`: in `ω`, every arm is pulled before `t_{k₀}`, and at
  every round of the batches `ℓ + 1`, `ℓ ≥ k₀`, the arm is the one above, with `ℓ = k₀` in the place of
  `ℓ = 1` in the rule of the played arm.
- `prepareHorizon e Y Z g`: with `r_1 < r_2 < …` the ends with `t_{ℓ+1} - t_ℓ > log t_ℓ`, and `k` the
  number of them that are at most `n`: the arm of index `n mod K` if `k = 0`. Otherwise the rule above
  on the ends `r`, without hurried ends, if `r_{k+1}` exists, `r_{k+1} ≤ (n+1)^Y / 2` and
  `n + 1 > r_{k+1} - (r_{k+1} - r_k)/2`; and the reference in the other cases. Here
  `γ_k = 1 + log r_{max(k-2,1)}`, and `ψ_k` is the largest, for `1 ≤ i ≤ k`, of `log r_{i+2}` if
  `r_{i+2} ≤ T_i = (r_i/2)^Y / 2`, else `Z log r_{i+1}` if `r_{i+1} ≤ T_i`, else `Z² log r_i`.
- `Grid.subGrid g θ`: the grid with first end `t_1`, where the end after `t_m` is found so: `u` is the
  first end after `t_m` with `u ≥ t_m + φ(t_m)`; `u'` is the first end from `u` on, `u` included, with
  `t_{j+1} ≥ t_j + φ(t_j)`; the next end is `u'` if it exists and `u' ≤ u + 2 φ(u)`, and `u`
  otherwise. `φ(t) = (log t / 5) min(log t, θ_ℓ)`, `ℓ` being the least rank with `2 t_ℓ ≥ t`.

**Route of the proof of `thm:units`, lower bound** (`Incognita/P014/Units.lean`). The paper adds the ends
$u+1,\dots,u+k+1$ after the ends $u$ of a grid. In Lean, with $N=k+1$, each end $h_j$ of a grid $h$ of $\mathcal G_X$ is
replaced by the block $Nh_j,Nh_j+1,\dots,Nh_j+N-1$ (`exists_blockGrid`), so that the end of rank $jN+i+1$ is
$Nh_{j+1}+i$ for all $j$ and all $i<N$, and this grid is in $\mathcal G^\circ_X$, its long ends being eventually the last
ends of the blocks (`blockGrid_mem_groupedGridClass`, `eventually_longEnd_blockGrid`). At the first end of a block,
a learner of $\mathcal M_k$ knows ends of this block only: it is there as a learner of $\mathcal M_0$ on $h$, and the grid
$h$ is that of `exists_gridClass_frequently` with $r=0$, as for `thm:price`(i). The contradiction is with
`groups_lower`(iii), written on $\mathcal G^\circ_X$ in `eventually_lt_count_of_groupedGridClass`; the case $X=1$ is not
separate.

**Route of the proof of `thm:horizon`(i)** (`Incognita/P014/HorizonLower.lean`, `horizon_lower_long_batches`). The grids are given by a sequence
$x$ of exponents, $t_{\ell+1}=\max(2t_\ell,\lfloor t_\ell^{x_\ell}\rfloor+1)$ (`exists_powGrid`, from which the grids of
`thm:price`(i) are now obtained too). Let $p=\min(X,Y)$ and $p'=Y/p$, both in $[1,X]$ when $Y<X^2$. The two cases $Y<X$ and
$X\le Y$ of the paper's short continuation are the exponents $p,p'$, and the long continuation is $X,X$. The exponents of
$\hat g$ alternate $p,p'$ outside a finite set of ranks, without the paper's batches that double the time between two short
continuations. The limit of the stages is `exists_set_frequently`, taken out of the proof of
`exists_gridClass_frequently`.

## State of the formalisation

All the definitions are in the library, every result of the paper is frozen, and every frozen statement is proved, the five
statements on the text after `thm:main`, `thm:horizon`, `thm:allgrids` and `cor:infinite` (SC1 to SC4) included.

**Route of the proof of `thm:allgrids`(ii)** (`Incognita/P014/AllGridsUpper.lean`). The intermediate program $f_k$ of Step 4
and the expectation of $\eta_k$ are not used. Let $\tilde t_k\le t_\ell<\tilde t_{k+1}$, let $\kappa$ attain the minimum in
$\Gamma_\ell(\vartheta)$, and let $L=\log\tilde t_{k+3}$ and $W$ be the remainder of `lem:prep-path` at the ranks $k$ and $k+1$. On
each run the vector $\kappa_c+\varepsilon L/\mathcal K_c+W$ is admissible in the program of `lem:sharing` at $t_\ell$, by the
constraints of $\Gamma_\ell(\vartheta)$ at the ranks of $t_\ell$ and of $\tilde t_{k+1}$. `Prepare.sum_gap_mul_pullCount_le` is
applied with a fixed accuracy $\eta=\varepsilon<\underline\Delta/2$, on the event that the played arm is optimal and all the means are
within $\varepsilon$, whose probability tends to 1 (`tendsto_measure_inaccurate`); outside this event the counts at
$\tilde t_{k+1}$ are enough. Hence $R_\nu(t_\ell)\le\Gamma_\ell(\vartheta)+O(\varepsilon)\log t_\ell$.

**Route of the proof of `lem:prep-path`** (`Incognita/P014/PrepareCount.lean`, `PreparePath.lean`). The two maxima over the
ranks in the paper's $W_\ell$ are replaced by sums of increments. With $\omega_i=\psi_i^{-1/3}$, non-increasing, and
$u_i=2\gamma_i\psi_i$, for $i_1\le i<\ell$ (`Prepare.mul_sub_le_sum`),
$$\omega_i\psi_{i+1}\ \le\ \omega_{i_1}\psi_{i_1}+\sum_{j=i_1}^{\ell-1}\omega_j(\psi_{j+1}-\psi_j),\qquad
u_{i+1}\ \le\ u_{i_1}+\sum_{j=i_1}^{\ell-1}(u_{j+1}-u_j)\,1\Big(\bigcup_{j'\ge j-1}\mathcal E_{j'}\Big)
\ \text{ if }\mathcal E_i\cup\mathcal E_{i-1}\text{ holds}.$$
The second one is the paper's Step 5. A sum $\sum_jw_j(\psi_{j+1}-\psi_j)$ with $w_j\to0$ is $o(\psi_\ell)$
(`Prepare.isLittleO_sum_mul_sub`): this gives Step 4 with $w_j=\omega_j$, and Step 5 with $w_j=1/\gamma_{j+1}$.

**Route of the proof of `thm:explicit`** (`Incognita/P014/TwoAheadExplicit.lean`). The layer cake and the functions
$P_i(y)$ of `lem:tail` are not used. By `wrong_estimate_cases`, if the estimate at $t_e$ is wrong, then the
leader at $t_e$ is sub-optimal, or there is a cause at some count $n$ with $h_e\le qn$, where $q$ is $1$,
$\bar\kappa$ or $X$. Hence, on every run,
$$\sup_e h_e^2\,1(\mathcal E_e)\ \le\ \sum_e h_e^2\,1(b_e\text{ sub-optimal})+\sum_n(qn)^2\,1(\text{cause at }n),$$
with one sum over $n$ for each of the three causes (and over the arms for the two causes on means). The
expectations of these sums over $n$ are the three series of $\mathcal R(\nu,a,X)$, by
`measure_exists_pullCount_eq_lt_abs_sub_le`, `measure_exists_pullCount_eq_lt_abs_pseudoKinf_sub_le` and
`P007.prob_exists_pullCount_eq_and_le_sumRewards_sub_le`. The last one is Hoeffding's upper tail for the sum of
the rewards at an exact count, used with $y=n(1-m_\star)/2$; `P012.BSP.pseudoMean_zero_history` rewrites the
mean `HY.pseudoMean 0` of the fourth cause as `empMean`. For the first sum, $h_e\le Xh_{e-1}$ and
$h^2e^{-\underline\Delta h/12}\le288/\underline\Delta^2$ in `measureReal_subopt_leader_le`, then
$\sum_e t_{e+1}^{-(1+\underline\Delta/6)}\le6/\underline\Delta$ (`Grid.sum_mul_rpow_le`), give the paper's
$1728X^2C_1/\underline\Delta^3$. The rest is `pullCount_le_add_sum_add` with `target_le` and `target_le_net`.

## Open problems

None: no node of the paper was found ambiguous or false when it was defined or frozen.
