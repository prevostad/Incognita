# Blueprint of P000-hy-unknown-imposed-grid

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:grid | definition | Incognita.BatchedBandits.Grid, Incognita.BatchedBandits.Grid.logEnd, Incognita.BatchedBandits.Grid.ratio | reused from P006; $\mathsf L_\ell$ = `g.logEnd ℓ`, $x_\ell$ = `g.ratio ℓ` |
| def:ass-x | definition | (inline) | `Filter.Tendsto g.ratio Filter.atTop (nhds x)` with `1 ≤ x` |
| def:model | definition | Incognita.BatchedBandits.unitBandits, Incognita.BatchedBandits.unitLaws | reused from P006; $\mathbf m^\star$ = `⨆ b, ∫ y, id y ∂(ν b)`, $\Delta_c$ = `Bandits.gap ν c` (LML) |
| def:kinf | definition | LMLExplore.Bandits.dInf, Incognita.BatchedBandits.HY.pseudoKinf | $\mathcal K_{\inf}(\nu_a,\mathbf m^\star)$ in the statements = `dInf unitLaws (ν a) m⋆` (primal form, reused, as in P006); inside HY, `HY.pseudoKinf` (dual form, rational $\lambda$, new) |
| def:learner | definition | Incognita.BatchedBandits.IsBatched, Incognita.BatchedBandits.IsConsistentAtBatchEnds, Learning.pullCount | reused from P006 and LML; $\mathfrak R(t)$ written inline as `∑ c, gap ν c * E[pullCount … c t]` |
| def:M0 | definition | Incognita.BatchedBandits.InfoModel | reused from P006, `InfoModel 0` |
| def:stacks | definition | (not defined) | proof device; LML's `IsAlgEnvSeq` and the array probability space of LML serve the same purpose for `prove`; in `lem:com`, `lem:typ`, the point $(U,X)$ of P003's `Incognita.TransferBandits.SourceSpace` with the law `sourceMeasure` (modelling decision 23) |
| def:hy | definition | Incognita.BatchedBandits.hyAlg, Incognita.BatchedBandits.hy, Incognita.BatchedBandits.HY.next | new; with the default parameters `Grid.hyOmega`, `Grid.hyTheta`, `Grid.hyGamma` and the grid quantities `Grid.netSize` ($U_j$), `Grid.imedEnd` ($s_\ell$); statistics `HY.count`, `HY.pseudoMean`, `HY.pseudoKinf`, `HY.leader`, `HY.reference`, `HY.imedKinf`, `HY.testKinf`, `HY.imedIndex`, `HY.imedArm`, `HY.threshold`, `HY.target`, `HY.pacedArm` |
| def:hy-vocab | definition | (not defined) | vocabulary; "activated" is `g.imedEnd θ ℓ < g.t (ℓ + 1)` |
| thm:lower | frozen | Incognita.Statements.P000.lower_liminf_of_tendsto_ratio_one | (i); proof: Incognita.P000.lower_liminf_of_tendsto_ratio_one |
| thm:lower | frozen | Incognita.Statements.P000.lower_liminf_every_grid | (i), "this holds on every grid, convergent or not" (SC2, modelling decision 24); the general form `Incognita.BatchedBandits.eventually_lt_integral_pullCount_div_log_t` is already proved on every grid; proof: Incognita.P000.lower_liminf_every_grid |
| thm:lower | frozen | Incognita.Statements.P000.lower_limsup | (ii), first claim, through thm:main(a) for every $x\ge1$; proof: Incognita.P000.lower_limsup |
| thm:lower | frozen | Incognita.Statements.P000.lower_liminf | (ii), second claim, through thm:main(a) for every $x\ge1$; proof: Incognita.P000.lower_liminf |
| thm:lower | frozen | Incognita.Statements.P000.lower_regret_liminf | (iii); proof: Incognita.P000.lower_regret_liminf |
| thm:upper | frozen | Incognita.Statements.P000.hy_isConsistent | consistency; proof: Incognita.P000.hy_isConsistent |
| thm:upper | frozen | Incognita.Statements.P000.hy_tendsto_count | limit of the counts; proof: Incognita.P000.hy_tendsto_count |
| thm:upper | frozen | Incognita.Statements.P000.hy_tendsto_regret | limit of the regret; proof: Incognita.P000.hy_tendsto_regret |
| thm:main | frozen | Incognita.Statements.P000.lower_limsup | (a), first claim |
| thm:main | frozen | Incognita.Statements.P000.lower_liminf | (a), second claim |
| thm:main | frozen | Incognita.Statements.P000.hy_infoModel_zero | (b), HY is a learner of $\mathcal M_0$; proof: Incognita.P000.hy_infoModel_zero |
| thm:main | frozen | Incognita.Statements.P000.hy_isConsistent, Incognita.Statements.P000.hy_tendsto_count | (b), consistency and limit (stated for every $w_0\ge0$, $\beta\ge2$, which contains the default $w_0=1$, $\beta=2$) |
| thm:main | frozen | Incognita.Statements.P000.lower_regret_limsup | regret, lower bound; proof: Incognita.P000.lower_regret_limsup |
| thm:main | frozen | Incognita.Statements.P000.hy_tendsto_regret | regret of HY |
| lem:onebatch | frozen | Incognita.Statements.P000.one_batch_ahead | frozen as the roadmap's item F1 ("its one-batch lemma"); gives thm:lower(i) on every grid; proof: Incognita.P000.one_batch_ahead |
| lem:primal | frozen | Incognita.Statements.P000.kinf_eq_iInf_klDiv | the dual formula (the paper's $\mathcal K_{\inf}$) equals the infimum of $\mathrm{KL}(G,H)$ over the laws $H$ on $[0,1]$ of mean $\ge\mu$; proof: Incognita.P000.kinf_eq_iInf_klDiv |
| lem:kinf | frozen | Incognita.Statements.P000.kinf_properties | (i)–(vi), with $\mathcal K_{\inf}$ = `dInf unitLaws`; proof: Incognita.P000.kinf_properties |
| lem:pseudo | frozen | Incognita.Statements.P000.pseudo_observation | (i)–(iii) and the last claim (for every $U>0$ with $N\ge U/2$); proof: Incognita.P000.pseudo_observation |
| lem:hoeffding | frozen | Incognita.Statements.P000.hoeffding | (a), (b); proof: Incognita.P000.hoeffding |
| lem:grid | frozen | Incognita.Statements.P000.dual_grid | the three claims; proof: Incognita.P000.dual_grid |
| lem:single | frozen | Incognita.Statements.P000.single_gain | both inequalities; proof: Incognita.P000.single_gain |
| lem:pair | frozen | Incognita.Statements.P000.pair_gain | both inequalities; proof: Incognita.P000.pair_gain |
| lem:theta | frozen | Incognita.Statements.P000.exists_good_tilt | (i), (ii); proof: Incognita.P000.exists_good_tilt |
| lem:lowerdev | frozen | Incognita.Statements.P000.kinf_lower_deviation | proof: Incognita.P000.kinf_lower_deviation |
| lem:upperdev | frozen | Incognita.Statements.P000.kinf_upper_deviation | proof: Incognita.P000.kinf_upper_deviation |
| lem:sums | frozen | Incognita.Statements.P000.sums_grid | (i), (ii), (vi); proof: Incognita.P000.sums_grid |
| lem:sums | frozen | Incognita.Statements.P000.sums_integral | (iii); proof: Incognita.P000.sums_integral |
| lem:sums | frozen | Incognita.Statements.P000.sums_counting | (iv), (v); proof: Incognita.P000.sums_counting |
| lem:diag | frozen | Incognita.Statements.P000.exists_seq_tendsto_zero | proof: Incognita.P000.exists_seq_tendsto_zero |
| lem:distinct | frozen | Incognita.Statements.P000.distinct_counts | (i), (ii); (ii) with $M_x\ge0$ (stated by the paper since version 5, erratum E1); proof: Incognita.P000.distinct_counts |
| lem:chain | frozen | Incognita.Statements.P000.chain | proof: Incognita.P000.chain |
| lem:sparse | frozen | Incognita.Statements.P000.activated_sparse | the count and the sum, with the default $\vartheta$; proof: Incognita.P000.activated_sparse |
| lem:H | frozen | Incognita.Statements.P000.levels_tendsto | both limits, at the batch ends and over all rounds; proof: Incognita.P000.levels_tendsto |
| lem:growth | frozen | Incognita.Statements.P000.log_t_le_of_growth | proof: Incognita.P000.log_t_le_of_growth |
| lem:sumC | frozen | Incognita.Statements.P000.sum_batch_pi_le | for every $\varepsilon>0$, $\eta_0>0$, $\mathsf C_0\ge0$ (modelling decision 12); proof: Incognita.P000.sum_batch_pi_le |
| lem:imedround | frozen | Incognita.Statements.P000.imed_round | both claims and the consequence, for every run of HY (modelling decision 13); proof: Incognita.P000.imed_round |
| lem:service | frozen | Incognita.Statements.P000.paced_service | (a), (b) with its "in particular", (c); proof: Incognita.P000.paced_service |
| lem:W | frozen | Incognita.Statements.P000.water_level_lift | (i), (ii), with $j\ge\ell_W$ unfolded; proof: Incognita.P000.water_level_lift |
| lem:lowmass | frozen | Incognita.Statements.P000.low_batches_mass | for every rank $\ell_W$ of the conditions of `def:water`; proof: Incognita.P000.low_batches_mass |
| lem:levelC | frozen | Incognita.Statements.P000.many_high_batches | the rank before $w_0$, the margins and the run; proof: Incognita.P000.many_high_batches |
| lem:twobatches | frozen | Incognita.Statements.P000.two_batches_ahead | (ii), the paper's indices; with the paper's hypothesis $\liminf_\ell B_\ell/t_\ell>0$ (not used by the general form `eventually_lt_integral_pullCount_div_log_t_add_two`, modelling decision 14); proof: Incognita.P000.two_batches_ahead |
| lem:twobatches | frozen | Incognita.Statements.P000.two_batches_ahead_tight | (i), tightness written $\forall\eta>0,\exists C$, eventually $p_\ell(C)\le\eta$ (modelling decision 14); proof: Incognita.P000.two_batches_ahead_tight |
| lem:tilts | frozen | Incognita.Statements.P000.boundary_tilts_kl | (a); the boundary tilt of `def:tilt` written inline (modelling decision 14); proof: Incognita.P000.boundary_tilts_kl |
| lem:tilts | frozen | Incognita.Statements.P000.boundary_tilts_mix | (b), its three items, with one $D_G$ for both $\rho$; proof: Incognita.P000.boundary_tilts_mix |
| lem:com | frozen | Incognita.Statements.P000.change_of_measure_stack | (i), (ii); the learner realized on the stacks by a `PriorStrategy` (reused from P003), $\mathbb P_\rho$ = `sourceMeasure` of $\nu^\rho$, $\mathcal H_\ell$ = `histSigma (g.t ℓ)`, $\mathbb Q^G_\ell$ and $\mathcal L_1^\rho$, $\mathcal L_2^\rho$ given by their defining equations (modelling decision 23); proof: Incognita.P000.change_of_measure_stack |
| lem:typ | frozen | Incognita.Statements.P000.typical_values | the bound $\mathbb Q(T_b^c)\le p_T(b)$ for every $b>0$, and $p_T(b)\to0$; $D_G$ any positive constant with the interval property of `boundary_tilts_mix` (modelling decision 23); proof: Incognita.P000.typical_values |
| lem:constA | frozen | Incognita.Statements.P000.constants_xsup | (a)–(d); for every choice of the tilts $\theta_c$ of `lem:theta` at the sub-optimal arms, the constants of `def:constA` given by their defining equations; (b), (c) for i.i.d. sequences of law $\nu_{a^\star}$, $\nu_c$ on any probability space (modelling decision 15); proof: Incognita.P000.constants_xsup |
| lem:ranksA | frozen | Incognita.Statements.P000.ranks_xsup | the three claims; (R1)–(R3), (T1)–(T4) written out, the last two claims for every rank with the property of $\ell_A$ (equivalent; modelling decision 15); proof: Incognita.P000.ranks_xsup |
| prop:dyA | frozen | Incognita.Statements.P000.dyadic_upper | the $\limsup$ over all rounds $t$ and $\mathbb E[N_a(t)]=O(\log t)$, for HY with $\omega^{\mathrm{dy}}$ and any $\vartheta_\ell\to0$, $\gamma_\ell\to0$ in the ranges of `def:hy` (modelling decision 15); proof: Incognita.P000.dyadic_upper |
| lem:constC | frozen | Incognita.Statements.P000.constants_xone | (a)–(d); for every choice of the tilt of `lem:theta` for $\nu_a$, the constants of `def:constC` given by their defining equations; (a) for every batch end $t_\ell$ (modelling decision 15); proof: Incognita.P000.constants_xone |
| prop:fixedC | frozen | Incognita.Statements.P000.fixed_accuracy_upper | the bound for every $L\ge1$, with $\exists R$ (independent of $L$) in place of the explicit $R(\varepsilon)$ (modelling decision 15); proof: Incognita.P000.fixed_accuracy_upper |
| prop:fixedC | frozen | Incognita.Statements.P000.fixed_accuracy_explicit | the bound with the explicit remainder $R(\varepsilon)=t_{\ell_5(\varepsilon)-1}+K+C_\pi(\varepsilon)+C_\varepsilon/\rho_\varepsilon^2+C_4(\varepsilon)$ and $C_4(\varepsilon)<\infty$ (SC1, modelling decision 24); proof: Incognita.P000.fixed_accuracy_explicit (expectation of `decomposition_xone` on the stacks of `Incognita.P000.exists_stacks_hyAlg`, by `Incognita.P000.integral_le_of_ae_le_decomposition`; whole batches by `control_xone`(a)–(c) and `Incognita.P000.sum_whole_batches_le` (`sum_batch_pi_le`); class $\mathcal O$ by `control_xone`(d); nets by `consistency_test_sum_xone`, the probabilities of $E^{\rm amb}_\ell(\varepsilon)$ being the same on all stacks by `Incognita.P000.measure_stack_mem_eq`) |
| lem:structA | frozen | Incognita.Statements.P000.batch_structure_xsup | (S1)–(S4) and "in particular $\rr_\ell\in\Wg_{\ell+1}$", along every run, for every rank with the property of $\ell_A$ (modelling decision 16); (S4) without division; proof: Incognita.P000.batch_structure_xsup |
| lem:thrA | frozen | Incognita.Statements.P000.threshold_xsup | $\hat\Lambda_\ell=\log t_\ell$ and $h_\ell=\bar h_\ell$, along every run, for every rank with the property of $\ell_A$ (modelling decision 16); proof: Incognita.P000.threshold_xsup |
| lem:highC | frozen | Incognita.Statements.P000.high_batch_evidence | along every run of HY in the setting of the appendix $x=1$; $D$ is HY's `HY.pseudoKinf` of $\tilde\nu_c(t_{i-1})$ (modelling decision 16); proof: Incognita.P000.high_batch_evidence |
| def:evA | definition | Incognita.BatchedBandits.EvA.accurate, Incognita.BatchedBandits.EvA.rejectedOpt, Incognita.BatchedBandits.EvA.climbs, Incognita.BatchedBandits.EvA.lowDiv, Incognita.BatchedBandits.EvA.highDiv, Incognita.BatchedBandits.EvA.good, Incognita.BatchedBandits.EvA.fail | new (statements pull request, 2026-12-08); $\mathcal A$, $\mathcal V$, $\Pi$, $\mathcal L$, $\mathcal U$, $\mathcal G_\ell$, $\mathcal F_\ell$ as sets of outcomes `X : α → ℕ → ℝ` of the reward stacks, with their thresholds as parameters (modelling decision 17) |
| lem:leaderA | frozen | Incognita.Statements.P000.leader_xsup | (i)–(iii) and the last claim, for every outcome of the stacks and every run of HY on it (modelling decision 17); proof: Incognita.P000.leader_xsup (bridges from the run to the stacks: `Incognita.P000.pseudoMean_zero_history_eq_stack`, `Incognita.P000.pseudoKinf_zero_history_le_dInf_stack`, `Incognita.P000.abs_pseudoMean_zero_sub_le_of_mem_accurate`) |
| lem:countsA | frozen | Incognita.Statements.P000.counts_xsup | both claims; $\ell\ge\ell_1(\varepsilon,\varepsilon')$ unfolded (modelling decision 17); proof: Incognita.P000.counts_xsup (with `Incognita.P000.div_le_of_le_or_le`) |
| lem:goodA | frozen | Incognita.Statements.P000.good_batch_xsup | the three points; $D_\varepsilon$ a variable with its defining equation (modelling decision 17); proof: Incognita.P000.good_batch_xsup (bridge from the stacks to the run, primal $\le$ dual: `Incognita.P000.dInf_stack_le_pseudoKinf_zero_history`) |
| lem:decompA | frozen | Incognita.Statements.P000.decomposition_xsup | (a) and (b); the indicators as `Set.indicator` of the events, $Y_j$ any upper bound of its terms (modelling decision 17); proof: Incognita.P000.decomposition_xsup (Case 2 of (a) along every run: `Incognita.P000.pullCount_le_max_two_mul_netSize_of_run`) |
| lem:probasA | frozen | Incognita.Statements.P000.bad_events_xsup | (a)–(c); the stacks are independent random variables on a probability space, the events those of `def:evA`; (b) for every rank with the property of $\ell_A$ (modelling decision 18); proof: Incognita.P000.bad_events_xsup (the stack of one arm: `Incognita.P000.iIndepFun_stack`) |
| lem:sumsA | frozen | Incognita.Statements.P000.summable_costs_xsup | "$S_\varepsilon<\infty$", (a) at accuracies $\varepsilon_k\in(0,\bar\varepsilon]$ depending on $k$, (b); the series as partial sums (modelling decision 18); proof: Incognita.P000.summable_costs_xsup (the sums: `Grid.sum_netSize_mul_le`, `Grid.sum_batch_mul_le`; the growth from (R1): `Grid.logEnd_add_le_pow_mul`) |
| lem:tailA | frozen | Incognita.Statements.P000.tail_envelope_xsup | $C_{\mathrm T}<\infty$, $\bar T_A$ non-increasing, $T_A\le\bar T_A$ on $[1,\infty)$, and the bound for every $i\ge\ell_A+3$ and every $\varepsilon\in[\varepsilon_-(\log t_i)^{-1/4},\bar\varepsilon]$ (modelling decision 18); proof: Incognita.P000.tail_envelope_xsup (Step 0: `Incognita.P000.bddAbove_tail_mul_exp`; Steps 2–3 by `bad_events_xsup`(a), (c), `ranks_xsup` and `exp_neg_div_one_sub_le_rpow_mul_exp`, `ceil_add_one_le_mul_rpow_half`, `exp_neg_div_one_sub_le_rpow_quarter_exp_of_le` with $C_6=C_R$) |
| lem:stacks | frozen | Incognita.Statements.P000.stacks_realization | (i), (iii): an existential realization of every batched learner on independent stacks and an independent uniform randomization, with the law of the run, the measurability of the actions up to $t_{\ell+1}$ and the dependence of $\{N_a(t_\ell)=n\}$ (modelling decision 19); proof: Incognita.P000.stacks_realization, on LML's array space over `Fin K` (a space in `Type`) with the stacks clamped to $[0,1]$ (equal a.s.). The learner is realized by a P003 `PriorStrategy` that draws its action with LML's `algFunction` on the history whose current-batch rewards are masked (`Incognita.P000.exists_batched_priorStrategy`). Its run is a run of the learner (`Incognita.P000.isAlgEnvSeq_stackRun`, LML's array-model proof adapted to any strategy that reads `U_r` at round $r$: `hasCondDistrib_action_stackRun`, `hasCondDistrib_reward_count_stackRun`). (iii) is `Incognita.P000.stacks_masked` (with `act_eq_of_agree_batched`, `state_eq_of_agree`) |
| lem:stacks | frozen | Incognita.Statements.P000.stacks_hy_run | (ii): two runs of HY on the same stacks have the same actions, and at every batch end the empirical law and mean of the observed rewards of $c$ are those of the first $N_c(t_\ell)$ stack values (modelling decision 19); proof: Incognita.P000.stacks_hy_run (with `Incognita.P000.pullCount_eq_of_forall_lt`, `Incognita.P000.sum_filter_eq_sum_range_pullCount`) |
| def:evC | definition | Incognita.BatchedBandits.EvC.optExplored, Incognita.BatchedBandits.EvC.exploredClimbs | new (statements pull request, 2026-12-09); $\mathcal V^\star_j$, $\mathcal V^a_j$ as sets of outcomes `X : α → ℕ → ℝ` of the reward stacks, with their thresholds as parameters; $\mathcal D_j$ is the complement of `EvA.accurate ν ε (2 u_j)`; the classes $\mathcal U_j$, $\mathcal G_j$, $\mathcal C_j$, $\mathcal O_j$ read the run and are written inline (modelling decision 20) |
| lem:goodhigh | frozen | Incognita.Statements.P000.good_high_batches_xone | the three points, for every outcome of the stacks and every run of HY on it; $j\ge\ell_0(\varepsilon)$ unfolded (modelling decision 20); proof: Incognita.P000.good_high_batches_xone (Step 1 along a run: `Incognita.P000.le_log_pullCount_leader_of_run`) |
| lem:fewC | frozen | Incognita.Statements.P000.few_observations_xone | both inclusions, for every optimal arm $a^\star$ (modelling decision 20); proof: Incognita.P000.few_observations_xone (the common step on the stacks: `Incognita.P000.exists_mem_le_mul_dInf_stack_of_run`, its size condition `Incognita.P000.le_inv_pow_mul_div_of_le`) |
| lem:logcountC | frozen | Incognita.Statements.P000.log_count_xone | for every arm $c$ (modelling decision 20); proof: Incognita.P000.log_count_xone (one batch along a run: `Incognita.P000.le_mul_pullCount_of_run`) |
| lem:optW | frozen | Incognita.Statements.P000.opt_well_sampled_xone | the three points, with the four conditions on $U_{j-1}$, the unused $t_{j-1}\ge KU_{j-1}$ included (modelling decision 20); proof: Incognita.P000.opt_well_sampled_xone (Steps 1–3 on the stacks: `Incognita.P000.exists_le_two_mul_pullCount_opt_of_run`) |
| lem:pullsC | frozen | Incognita.Statements.P000.pulls_xone | (i)–(iii), for every outcome of the stacks and every run of HY on it, with the assumptions of `lem:optW`; the classes $\mathcal G_j$, $\mathcal O_j$ and the verdicts written inline (modelling decision 21); proof: Incognita.P000.pulls_xone ((ii) and (iii) along every run: `Incognita.P000.pullCount_le_card_add_div_of_run`, `Incognita.P000.pullCount_sub_le_of_run`) |
| lem:controlC | frozen | Incognita.Statements.P000.control_xone | (a)–(d) on independent stacks; (d) as $C_\varepsilon\sum_n n\,\mathbb P(\cdot)$ (modelling decision 21); proof: Incognita.P000.control_xone ((a) by `hoeffding`, (b) by `single_gain`, (c) by `pair_gain`, with `constants_xone`(c); (d) by `kinf_lower_deviation` and `Incognita.BatchedBandits.sum_Icc_mul_exp_neg_le`) |
| lem:KCtail | frozen | Incognita.Statements.P000.divergence_tail_xone | $\mathsf{KC}_\ell^c$ as `EvA.lowDiv ∪ EvA.highDiv`; $\ell\ge\ell_4(\varepsilon)$ unfolded into the conditions (a)–(f) of `def:amb` (modelling decision 21); proof: Incognita.P000.divergence_tail_xone (Step 1 by `kinf_lower_deviation`, `kinf_upper_deviation` and `Incognita.BatchedBandits.measure_iUnion_le_geometric`; Steps 2–3 by `Incognita.BatchedBandits.one_add_ceil_mul_exp_neg_div_le`, with $\gamma_\ell=(\log t_\ell)^{-1/4}$: `Incognita.P000.hyGamma_eq_of_sixteen_le`) |
| lem:amb | frozen | Incognita.Statements.P000.consistency_test_xone | the first sentence ($a\notin\{\hat c_\ell,r_\ell\}$, $\hat K_\ell(a)\ge\varepsilon^2/8$, $a$ rejected at $t_\ell$ on $E^{\mathrm{amb}}_\ell(\varepsilon)^c$), for every outcome of the stacks and every run of HY on it; $E^{\mathrm{amb}}_\ell(\varepsilon)$ the function `Eamb` with its defining equation, a union of events of `EvA` and `EvC`; $\ell\ge\ell_4(\varepsilon)$ unfolded as in `divergence_tail_xone` (modelling decision 22); proof: Incognita.P000.consistency_test_xone (Steps 1–2 by `few_observations_xone`, `pulls_xone`(i), `opt_well_sampled_xone`, `log_count_xone` at $j=\ell+1$ and $j=\ell$; Steps 3–4 by `HY.testKinf_le_old`, `HY.le_testKinf_new`, `HY.ofReal_mul_threshold_le_count_mul_testKinf`) |
| lem:amb | frozen | Incognita.Statements.P000.consistency_test_sum_xone | "Moreover, $C_4(\varepsilon)<\infty$": the series over $\ell\in\mathrm{Act}$, $\ell\ge$ `l4`, as a `tsum` in `ℝ≥0∞`, `< ⊤`, on independent stacks (modelling decision 22); proof: Incognita.P000.consistency_test_sum_xone (Step 5 by `control_xone`(a)–(c) at $j=\ell,\ell+1$ with `Incognita.P000.add_pow_three_pow_four_le` and (f), `hoeffding`(b) with `Incognita.BatchedBandits.mul_exp_neg_div_one_sub_exp_neg_le`, `divergence_tail_xone`; Step 6 by `Incognita.BatchedBandits.Grid.exists_sum_activated_rpow_add_mul_exp_neg_le`) |
| lem:decompC | frozen | Incognita.Statements.P000.decomposition_xone | for every outcome of the stacks and every run of HY on it, every `l4` with the property of $\ell_4(\varepsilon)$ and every $L\ge$ `l4` $+1$; the indicators as `Set.indicator` of the events at the outcome, the class-$\mathcal O$ indicator as an `if` (modelling decision 22); proof: Incognita.P000.decomposition_xone (`le_add_sum_of_classes` with the classes read along the run by `few_observations_xone`, `pulls_xone`(ii)–(iii), `log_count_xone`, `constants_xone`(b) and `consistency_test_xone`; the class-$\mathcal O$ sum by `distinct_counts`(i); the sums by `Incognita.P000.sum_ite_le_sum_indicator_three`, `Incognita.P000.sum_Ioc_ite_le_sum_filter_indicator`) |
| cite:honda2010asymptotically-primal | cited | Incognita.BatchedBandits.dInf_unitLaws_eq_iSup_dual, Incognita.BatchedBandits.exists_dInf_sub_lt_dual, Incognita.BatchedBandits.ofReal_dual_le_dInf | both directions, proved for every law on $[0,1]$ (see `lem:primal`, `flem:primal`), as the equality `dInf_unitLaws_eq_iSup_dual` and in the form: the dual formula is at most the primal one, and has $\varepsilon$-optimal $\lambda$ against it |
| cite:garivier2019explore-dataprocessing | cited | (added by prove) | check first what LMLExplore's `InstanceDependentLowerBound` and `LaiRobbins` provide (roadmap, item F1) |
| lem:primal | lemma | Incognita.BatchedBandits.dInf_unitLaws_eq_iSup_dual, Incognita.BatchedBandits.exists_dInf_sub_lt_dual, Incognita.BatchedBandits.ofReal_dual_le_dInf, Incognita.BatchedBandits.exists_isMaxOn_dual, Incognita.BatchedBandits.dual_variation, Incognita.BatchedBandits.exists_unitLaws_integral_id_eq_klDiv_le | the direction "primal $\le$ dual" for every law $P$ on $[0,1]$ and $\mu\in[0,1)$: every $\varepsilon>0$ has some $\lambda\in[0,\frac1{1-\mu})$ with $\E_P[\log(1-\lambda(X-\mu))]>\Kinf(P,\mu)-\varepsilon$ (`formalisation.tex`, `flem:primal`); the other direction, $\E_P[\log(1-\lambda(X-\mu))]\le\Kinf(P,\mu)$ for every $\lambda\ge0$ with $\lambda(1-\mu)<1$ (`ofReal_dual_le_dInf`, every level $\mu$); together: the primal $\Kinf$ of the frozen statements is the supremum of the dual formula (`dInf_unitLaws_eq_iSup_dual`) |
| lem:kinf | lemma | Incognita.BatchedBandits.HY.pseudoKinf_le_ofReal_log, Incognita.BatchedBandits.HY.pseudoKinf_eq_zero_of_le_pseudoMean, Incognita.BatchedBandits.HY.pseudoKinf_mono, Incognita.BatchedBandits.HY.ofReal_sq_div_eight_le_pseudoKinf, Incognita.BatchedBandits.HY.pseudoKinf_le_pseudoKinf_sub_add, Incognita.BatchedBandits.log_le_log_one_sub_mul, Incognita.BatchedBandits.dInf_unitLaws_le_add, Incognita.BatchedBandits.dInf_unitLaws_sub_le_of_le, Incognita.BatchedBandits.dInf_mono, Incognita.klDiv_smul_add_smul_le_add, Incognita.klDiv_le_add_ofReal_neg_log_of_smul_le | (i)–(vi) in that order, for the pseudo-empirical laws $\tilde\nu_c$ of HY (`HY.pseudoKinf`, any $w_0\ge0$; $w_0=0$ is the empirical law), rewards in $[0,1]$, level $\mu\in[0,1)$, $N_c+w_0>0$; (v) written $\mathcal K_{\inf}(\mu)\le\mathcal K_{\inf}(\mu-\varepsilon)+\varepsilon/(1-\mu)$ in `ℝ≥0∞`; "$\kappa$ non-decreasing" of (i) not stated; (v) for every law on $[0,1]$ in the primal form (`dInf_unitLaws_le_add`, with its real form `dInf_unitLaws_sub_le_of_le`; `formalisation.tex`, `flem:kinf-shift`), through $\mathrm{KL}(P\,\Vert\,(1-u)Q+u\delta_1)\le\mathrm{KL}(P\,\Vert\,Q)-\log(1-u)$ (`Incognita.klDiv_smul_add_smul_le_add`); (iii) for the primal form: `dInf_mono`; the other items for a general law are not formalised. P006 froze `kinf_bounds`, `kinf_bounds_of_gap_pos` (primal form) |
| lem:pseudo | lemma | Incognita.BatchedBandits.HY.pseudoKinf_zero_le, Incognita.BatchedBandits.HY.mul_pseudoKinf_le, Incognita.BatchedBandits.HY.pseudoMean_le_pseudoMean_zero, Incognita.BatchedBandits.HY.pseudoMean_zero_sub_le_pseudoMean, Incognita.BatchedBandits.HY.pseudoMean_zero_sub_le_of_le | (i), (ii), (iii) (two inequalities), last claim; $G$ is the empirical law of the history (`w₀ = 0`); (ii) in `ℝ≥0∞` with $w_0\kappa(\mu)$ as `ofReal` |
| lem:hoeffding | lemma | Incognita.measureReal_add_le_sum_range_le, Incognita.measureReal_sum_range_le_sub_le, Incognita.measure_exists_ge_abs_div_sub_gt_le | (a) upper and lower tails, (b); for independent variables in $[0,1]$ with a common mean (weaker than i.i.d.) |
| lem:grid | lemma | Incognita.BatchedBandits.exists_dualGrid_le_sum_log, Incognita.BatchedBandits.dualGrid_mem, Incognita.BatchedBandits.dualGridSize_le | the hypothesis $n\mathcal K_{\inf}(\widehat G,r)\ge z\ge2$ is used as "some $\lambda$ has $F(\lambda)\ge z-1$", which it implies; stated with $z'=z-1\ge1$ |
| lem:sums | lemma | Incognita.BatchedBandits.Grid.sum_mul_rpow_le, Incognita.BatchedBandits.Grid.rpow_neg_div_le, Incognita.BatchedBandits.Grid.sum_mul_one_add_log_rpow_le, Incognita.BatchedBandits.sum_ceil_sub_mul_le, Incognita.BatchedBandits.le_sum_mul_ite_exists, Incognita.BatchedBandits.Grid.sum_mul_log_pow_four_le, Incognita.BatchedBandits.Grid.sum_mul_rpow_le_one_add, Incognita.BatchedBandits.sum_range_le_add_integral, Incognita.BatchedBandits.integral_exp_neg_mul_rpow_inv | (i), (ii), (iv), (v), (vi); the sums over $\ell\ge2$ as partial sums over `Finset.Ico 2 L` for every `L`; (iv) with the finite sum $\sum_{n<v_j}$ in place of the series (stronger), $g\ge0$ not needed; (v) for each $i$ with $E_i$ in place of the maximum; (iii) for the partial sums of the series, with $f$ integrable on $(0,\infty)$ |
| lem:diag | lemma | Incognita.BatchedBandits.Grid.exists_seq_tendsto_zero_div_log_t, Incognita.BatchedBandits.exists_seq_tendsto_zero_div_tendsto_zero | for every $f$ (the hypothesis $f\ge0$ is not needed) |
| lem:distinct | lemma | Incognita.BatchedBandits.sum_ite_le_sum_Icc_of_monotone, Incognita.BatchedBandits.sum_ite_sub_le_of_monotone | general form: a nondecreasing sequence $N_j$ of integers (the counts $N_a(t_j)$ of a run), sums over `Finset.Ico 2 (L + 1)` |
| lem:chain | lemma | Incognita.BatchedBandits.exists_le_mul_or_forall_le_mul_of_monotone | "every $j'\ge\max S$" written "every $j'$ that bounds $S$" |
| lem:single | lemma | Incognita.BatchedBandits.measure_exists_le_sum_log_le, Incognita.BatchedBandits.measure_exists_le_sum_log_le', Incognita.BatchedBandits.measureReal_le_sum_log_le, Incognita.BatchedBandits.integral_exp_mul_log_le_one | the event $\{n\mathcal K_{\inf}(\hat\nu_n,r)\ge z\}$ written as the larger event "some $\lambda\in[0,\frac1{1-r})$ has $F(\lambda)\ge z-1$"; for independent variables in $[0,1]$ with a common mean; only $r<1$ is used (the paper's $r<m$ is implied by $2\eta r\le m-r$ for $\eta>0$) |
| lem:pair | lemma | Incognita.BatchedBandits.measure_exists_le_sum_log_le_and_le_sum, Incognita.BatchedBandits.integral_exp_mul_log_add_le_one | same event as `lem:single`; for independent variables in $[0,1]$, with the moment conditions for each variable (the paper's $\Phi_\nu$, $\Psi_\nu$ for an i.i.d. stack) |
| lem:theta | lemma | Incognita.BatchedBandits.exists_tilt, Incognita.BatchedBandits.exp_mul_integral_exp_le_one_and_le_one_sub, Incognita.BatchedBandits.half_mul_min_log_pos_and_min_pos | (i), (ii); for a random variable $Y\in[0,1]$ with mean $m<\mathbf m^\star<1$ (the law $\nu$ of an arm); (ii) assumes $\Phi^\star,\Psi^\star>0$ (the paper's Step 3 proves them from $\PP(Y<1)>0$) and holds for every $\varepsilon\le\varepsilon_\theta$ |
| lem:lowerdev | lemma | Incognita.BatchedBandits.measure_forall_sum_log_le_le, Incognita.BatchedBandits.log_one_sub_mul_mem | for every $\lambda$ in place of an $\varepsilon'/4$-optimal one, with the event "every $\lambda''$ has $F(\lambda'')\le N(\E_\nu[\log(1-\lambda(Y-\mu))]-3\varepsilon'/4)$", which contains $\{\mathcal K_{\inf}(\hat\nu_N,\mu)\le\mathcal K_{\inf}(\nu,\mu)-\varepsilon'\}$ for an $\varepsilon'/4$-optimal $\lambda$; independent variables of law $\nu$ on $[0,1]$ |
| lem:upperdev | lemma | Incognita.BatchedBandits.measure_exists_add_le_sum_log_le, Incognita.BatchedBandits.log_sub_log_le_abs_div | for every upper bound $K$ of the dual formula of $\mathcal K_{\inf}(\nu,\mu)$, with the event "some $\lambda$ has $F(\lambda)\ge n(K+7\varepsilon'/8)$", which contains $\{\mathcal K_{\inf}(\hat\nu_n,\mu)\ge\mathcal K_{\inf}(\nu,\mu)+\varepsilon'\}$ |
| def:empkinf | definition | (proof-internal, not defined) | the empirical $\mathcal K_{\inf}$ is `HY.pseudoKinf`; $\Phi$, $\Psi$ are proof-internal |
| lem:tilts | lemma | Incognita.P000.boundary_tilts_kl, Incognita.P000.boundary_tilts_mix | (a) from `exists_isMaxOn_dual` and `ofReal_dual_le_dInf` (exact-mean boundary tilt `r/(1-λ(X-m⋆)) ν_a + c δ_1`); (b) from `mix_mem_unitLaws`, `klDiv_le_add_ofReal_neg_log_of_smul_le`, `klDiv_le_ofReal_neg_log_of_smul_le`, and Radon-Nikodym bounds off `{0, 1}` and at atoms |
| lem:com, lem:typ | lemma | (added by prove) | frozen since 2026-12-10 (modelling decision 23); not needed by the Lean route to `lem:twobatches`(ii), see `flem:twobatches` of `formalisation.tex` |
| lem:typ | lemma | Incognita.P000.typical_values, Incognita.P000.measure_exists_mul_add_lt_sum_comp_le, Incognita.measure_exists_mul_add_lt_sum_range_le | the paper's union bound over the values of $n_0$ and $M$, summed over every $n\ge0$; the count $N_a(t_{\ell-1})$ of the tilted point is that of the untilted one (`PriorStrategy.state_eq_of_eqOn_box`), so the two sums read the untilted stack of $a$ (i.i.d. $\nu_a$) and $Y$ (i.i.d. $G$); the hypotheses on the learner and $\ell\ge2$ are not used |
| lem:com | lemma | Incognita.P000.change_of_measure_stack, Incognita.P000.prod_infinitePi_update_eq_map, Incognita.P000.map_splice_infinitePi, Incognita.P000.map_tilt_eq, Incognita.P000.prod_mul_ofReal_exp_neg_sum_log_le_one, MeasureTheory.Measure.infinitePi_update, TauCeti.pi_withDensity | (i) by a decomposition of $F$ over the values $(n,M)$ of $(N_a(t_{\ell-1}),N_a(t_\ell))$: the law of $(U,X)$ when the stack of $a$ has the law $\mu'$ is the image of $\mathbb P_\nu\otimes\mu'$ by "replace the stack of $a$" (so $\mathbb P_\rho$ is that image for $\rho^{\otimes\mathbb N}$, and $\mathbb Q$ on $\{n_0=n\}$ is that image for $\nu_a^{\otimes n}\otimes G^{\otimes\mathbb N}$); on $\{N_a(t_\ell)=M\}$ the events of $\mathcal H_\ell$ read only the first $M$ values of $a$ (`PriorStrategy.state_eq_of_eqOn_box`), whose law under $\mathbb Q$ has the density $\prod_{j<n}\frac{d\nu_a}{d\rho}\prod_{n\le j<M}\frac{dG}{d\rho}$ with respect to $\rho^{\otimes M}$ (Fubini in the other coordinates); its product with $e^{-\mathcal L^\rho}$ is at most $1$ $\rho^{\otimes M}$-a.e. (the densities are finite a.e.), whence an inequality (the paper's equality on $\{\text{densities}>0\}$ is not needed). (ii): the tilted point has the randomisation and the first $t_{\ell-1}$ rounds of the untilted one. The hypotheses on the learner, the realization `hσ` and $\ell\ge2$ are not used |
| def:tilt, def:Q | definition | (inline) | proof-internal; written in the statements: the boundary tilt as the hypotheses `hG`, `hGmean`, `hGtilt` (modelling decision 14), $\mathbb Q^G_\ell$, $\mathcal L_1^\rho$, $\mathcal L_2^\rho$ as variables with their defining equations (modelling decision 23) |
| lem:imedround | lemma | Incognita.P000.one_le_pullCount_of_run, Incognita.BatchedBandits.HY.imedIndex_imedArm_lt, Incognita.BatchedBandits.HY.imedKinf_imedArm_ne_top, Incognita.BatchedBandits.HY.mul_toReal_imedKinf_add_lt, Incognita.BatchedBandits.HY.imedKinf_leader, Incognita.BatchedBandits.pullCount_le_max_of_forall, Incognita.BatchedBandits.hyAlg_ae_pullCount_le_max, Incognita.BatchedBandits.ae_feedback_mem_Icc | Steps 1–2 for one round of `HY.imedArm` on a history with rewards in $[0,1]$ (the claim $\tilde K_\ell(c)<\infty$ for $N_c(t-1)\ge1$); the consequence (Step 3) for any sequence of actions, with $g(k)=y_\ell\log(k+1)$, and along almost every run of HY on an instance of $\mathcal P$ (`hyAlg_ae_pullCount_le_max`, for $w_0\ge0$, with $\tilde K_\ell(c)\ge D>0$ frozen at $t_\ell$); along every run of HY (the frozen form, `hrun` in place of almost every run of `hyAlg`): every count at $t_\ell$ is at least $1$ (`one_le_pullCount_of_run`) |
| lem:service | lemma | Incognita.P000.paced_rule_of_run, Incognita.BatchedBandits.pullCount_le_max_target, Incognita.BatchedBandits.pullCount_sub_le_target, Incognita.BatchedBandits.backlog_le, Incognita.BatchedBandits.target_sub_le_pullCount, Incognita.BatchedBandits.card_le_card_filter_not_mem, Incognita.BatchedBandits.backlog_step, Incognita.BatchedBandits.backlog_lindley, Incognita.BatchedBandits.two_mul_min_ceil_sub_le, Incognita.BatchedBandits.HY.pullCount'_pacedArm_lt_target, Incognita.BatchedBandits.HY.target_le_pullCount'_of_pacedArm_eq, Incognita.BatchedBandits.hyAlg_ae_paced_rule, Incognita.BatchedBandits.hyAlg_ae_backlog_le, Incognita.BatchedBandits.hyAlg_ae_backlog_le_of_le, Incognita.BatchedBandits.HY.two_mul_target_sub_le | abstract form: any sequence of actions in which a pulled non-leader has a demand and the leader is pulled only when no non-leader has one (HY's paced rule; the order is not used), nondecreasing targets at most $B=U_{\ell+1}+K-1$; (b) with the slow arrivals of Step (b2) as a hypothesis, and Step (b2) proved for one target $\min(U,\lceil f\log t\rceil)$ (`two_mul_min_ceil_sub_le`); one round of `HY.pacedArm` satisfies the two hypotheses, and so does almost every run of HY in a paced phase (`hyAlg_ae_paced_rule`, with the statistics frozen at $t_\ell$, `flem:frozen`); (b) along almost every run of HY under the paper's condition $s_\ell\log s_\ell\ge2(K-1)U_{\ell+1}$, with $\vartheta_\ell\ge0$, $(1+\omega_\ell)y_\ell\ge0$, $s_\ell\ge2$, $K\ge2$ (`hyAlg_ae_backlog_le_of_le`); (a) and (c) along a run follow from the abstract lemmas and `hyAlg_ae_paced_rule` (not stated separately); along every run of HY (the frozen form): the paced rule `paced_rule_of_run`, and (a)-(c) assembled in `Incognita.P000.paced_service` |
| lem:W | lemma | Incognita.BatchedBandits.log_pullCount_le_index, Incognita.BatchedBandits.log_div_card_le_index, Incognita.BatchedBandits.HY.imedIndex_imedArm_le, Incognita.BatchedBandits.hyAlg_ae_log_pullCount_le_imedIndex, Incognita.BatchedBandits.hyAlg_ae_log_le_imedIndex, Incognita.BatchedBandits.hyAlg_ae_log_le_imedIndex', Incognita.BatchedBandits.hyAlg_ae_one_le_pullCount, Incognita.BatchedBandits.hyAlg_ae_mul_log_pullCount_le_imedIndex, Incognita.P000.imedIndex_action_le_of_run, Incognita.P000.mul_log_le_imedIndex_of_run, Incognita.P000.mul_t_le_imedEnd_sub_of_le, Incognita.P000.le_iInf_div_add_of_run, Incognita.P000.coe_le_div_add_of_mul_le | along every run (the frozen form, `Incognita.P000.water_level_lift`): (i) and (ii) in the index form for a batch with a long IMED phase, $Kt_\ell\le s_\ell-t_\ell$ (`mul_log_le_imedIndex_of_run`, which the third condition of $\ell_W$ gives: `mul_t_le_imedEnd_sub_of_le`), then $\Lambda_j$ with the division by $x_{j-1}^2$ in `ℝ≥0∞` (`le_iInf_div_add_of_run`); Steps 1–2 in abstract form: for any sequence of actions and indices $I_t(c)$ nondecreasing in $t$, minimised by the arm pulled at an IMED round and at least $y\log N_c(t-1)$ ($y\ge0$), (W2) at the IMED rounds and $\min_cI_{t_j+1}(c)\ge y\log((s_{j-1}-t_{j-1})/K)$ (given $N_c(t_{j-1})\ge1$); Steps 1–2 along almost every run of HY (`hyAlg_ae_log_pullCount_le_imedIndex`, `hyAlg_ae_log_le_imedIndex`, for a batch $\ell+1$, $\ell\ge1$, with the indices $J_\ell=y_\ell I$; every count at $t_\ell$ is at least $1$, `hyAlg_ae_one_le_pullCount`); (i), (W2) at every round, along almost every run for a batch that is not activated or satisfies the third condition defining $\ell_W$ (`hyAlg_ae_mul_log_pullCount_le_imedIndex`; Step 3 only needs $N_c(t_\ell)\le t_\ell$); the rank $\ell_W$ itself is not formalised |
| lem:sparse | lemma | Incognita.BatchedBandits.Grid.card_activated_le, Incognita.BatchedBandits.Grid.sum_activated_le, Incognita.BatchedBandits.Grid.mul_logEnd_lt_logEnd_succ, Incognita.P000.encard_activated_le, Incognita.P000.tsum_activated_le | the frozen forms (`encard` of the set, the series in `ℝ≥0∞`): `encard_activated_le`, `tsum_activated_le`; the count for every finite set of such batches (the paper's $k\ge1$ is not needed); the sum with bounds $M_k$ of $f$ on the blocks in place of the suprema, over the blocks below $2^\kappa$; Step 1 for every $\vartheta$ |
| def:backlog, def:water | definition | (proof-internal, not defined) | |
| def:constA, def:ranksA, def:H | definition | (proof-internal, not defined) | `def:evA` is defined since 2026-12-08 (row above) |
| lem:H | lemma | Incognita.BatchedBandits.Grid.tendsto_iSup_ratio_sq_mul_logEnd_div, Incognita.BatchedBandits.tendsto_iSup_Icc_div_of_tendsto | the limit at the batch ends, $\mathsf H_j/\mathsf L_j\to x^2$, with $\mathsf H_j$ written inline as `⨆ k : Finset.Icc 1 j, g.ratio (k - 1) ^ 2 * g.logEnd k`; the limit over all rounds, $\mathsf H(t)/\log t\to x^2$: `Incognita.P000.tendsto_level_div_log` (squeezed between $x_j^2$ and $\max(\mathsf H_j/\mathsf L_j,x_j^2)$, as $\mathsf L_j<\log t$ for $t\in(t_j,t_{j+1}]$) |
| lem:ranksA | lemma | Incognita.BatchedBandits.Grid.logEnd_add_le_pow_mul, Incognita.BatchedBandits.Grid.eventually_two_le_imedEnd_and_le_t_sub_imedEnd_of_tendsto, Incognita.BatchedBandits.Grid.eventually_two_le_imedEnd_and_le_t_sub_imedEnd, Incognita.BatchedBandits.Grid.tendsto_hyTheta, Incognita.BatchedBandits.eventually_mul_rpow_add_one_le_exp, Incognita.BatchedBandits.Grid.eventually_ratio_le, Incognita.BatchedBandits.Grid.eventually_le_mul_logEnd_rpow, Incognita.BatchedBandits.Grid.eventually_add_mul_logEnd_le_netSize, Incognita.BatchedBandits.Grid.eventually_le_netSize, Incognita.BatchedBandits.Grid.eventually_le_mul_logEnd, Incognita.BatchedBandits.Grid.tendsto_hyGamma, Incognita.BatchedBandits.Grid.eventually_threshold_ge | (R3) for margins $\gamma_\ell\to0$ (the default ones, `Grid.tendsto_hyGamma`), $x>0$, $\eta>0$ and any constant in place of $w_0\kappa(\mathbf m^\star+\bar\varepsilon)$; (T3) as $C\le U_\ell$ and $C\le D\mathsf L_\ell$ for large $\ell$; the last claim, $\mathsf L_{k+i}\le x_+^i\mathsf L_k$ when $x_j\le x_+$ for $j>k$; Step 2, (R2) for every large batch for activation exponents $\vartheta_\ell\to0$ when $x>1$ (`Grid.eventually_two_le_imedEnd_and_le_t_sub_imedEnd_of_tendsto`; with the default $\vartheta$, `Grid.eventually_two_le_imedEnd_and_le_t_sub_imedEnd`, for every $\beta$ and every number of arms; it gives the structural hypotheses of `hyAlg_ae_pullCount_le_max_target_and_netSize_le_sub` and the lemmas after it); (R1) $x_\ell\le x_+$ for any $x_+>x$, (T1)-(T2) ($C\le D\mathsf L_\ell^{\beta-1}$, $D>0$, $\beta>1$) and (T4) ($K+1+C\mathsf L_{\ell+1}\le U_{\ell+1}$) for every large $\ell$; the ranks themselves (Definition `def:ranksA`, proof-internal) are not formalised: each condition is a statement "for every large $\ell$" |
| lem:constA | lemma | Incognita.BatchedBandits.iSup_integral_add_lt_one_and_integral_add_lt_sub, Incognita.BatchedBandits.exists_tilt_moment_le, Incognita.BatchedBandits.dInf_shift_bounds, Incognita.BatchedBandits.dInf_shift_bounds_of_gap_pos, Incognita.BatchedBandits.exists_tilt_moment_le_forall | (a) for every $\varepsilon\in(0,\min(\Delta/5,(1-\mathbf m^\star)/2)]$, $\Delta$ any lower bound of the positive gaps and $\mathbf m_2\le\mathbf m^\star-\Delta$; (c), the moment conditions of `lem:pair` for the law of one sub-optimal arm (a tilt $\theta>0$, $c_\theta>0$, $\varepsilon_\theta>0$; every $\varepsilon\le\varepsilon_\theta$, level $r\le\mathbf m^\star+\varepsilon$ and gain $\eta\ge0$ with $2\eta\kappa(r)\le c_\theta$), from `lem:theta`; the deviation inequalities of (b)-(c) are used through `lem:single`, `lem:pair` in the bounds of `lem:probasA`(b); (d) for a law $P$ on $[0,1]$ with $\mathcal K_{\inf}(P,\mathbf m^\star)>0$ (`dInf_shift_bounds`) and for an instance of $\mathcal P$ and a sub-optimal arm (`dInf_shift_bounds_of_gap_pos`, `formalisation.tex`, `flem:constA-d`), for every margin $\omega\in(0,1]$ and $\varepsilon>0$ with $2\varepsilon\le\mathbf m^\star$, $2\varepsilon\le1-\mathbf m^\star$, $\varepsilon\le\omega\Delta_a/(16c^\star)$, through `lem:kinf`(v) for the law $\nu_a$ (`dInf_unitLaws_le_add`); (c) for all the sub-optimal arms at once (`exists_tilt_moment_le_forall`: tilts $\theta_c$, one $c_\theta>0$, one $\varepsilon_\theta>0$, the minima of `def:constA`) |
| lem:sumsA | lemma | Incognita.BatchedBandits.Grid.sum_netSize_mul_le, Incognita.BatchedBandits.Grid.sum_batch_mul_le, Incognita.BatchedBandits.Grid.netSize_le_one_add_rpow | (a), for nonnegative numbers $p_k\le C\,U_k^4t_{k+1}^{-(1+\eta)}$ on $[k_0,L)$, $k_0\ge1$ (the bound of `lem:probasA`(b) on $\PP(\mathcal V_k)+\PP(\Pi_k)$, $C=(1+K)C_\eta$), partial sums, $\beta\ge1$; (b) for numbers $a_i\le c\,e^{-\varepsilon^2\mathsf L_{i-2}^\beta}$ (the bound on $\PP(\mathcal A_{i-1}^c)+\PP(\mathcal A_i^c)$, $c=2c_{\mathcal A}(\varepsilon)$) and $v_i\le C\,U_i^4t_{i+1}^{-(1+\eta)}$, with $\mathsf L_{i+1}\le x_+^3\mathsf L_{i-2}$ and any bound $S\ge\sup_{y\ge0}(2x_+^3y-\varepsilon^2y^\beta)$ as hypotheses: $\sum B_{i+1}(a_i+v_i)\le(c/2)e^S+C\sigma_{4\beta}(\eta)$; (b) for the traces of $\mathcal F_\ell$ on the run: `flem:failA-sum` |
| lem:probasA | lemma | Incognita.BatchedBandits.measure_exists_wellSampled_abs_sub_gt_le, Incognita.BatchedBandits.measure_lt_mul_pseudoKinf_le, Incognita.BatchedBandits.measure_lt_mul_pseudoKinf_and_le_le, Incognita.BatchedBandits.measure_le_pullCount_pseudoKinf_lt_le, Incognita.BatchedBandits.measure_le_pullCount_lt_pseudoKinf_le, Incognita.BatchedBandits.measure_le_pullCount_pseudoKinf_lt_dInf_sub_le, Incognita.BatchedBandits.measure_le_pullCount_dInf_add_lt_pseudoKinf_le, Incognita.BatchedBandits.measure_exists_mem_le_pullCount_pseudoKinf_lt_le, Incognita.BatchedBandits.measure_exists_mem_le_pullCount_lt_pseudoKinf_le, Incognita.BatchedBandits.measure_exists_mem_le_pullCount_pseudoKinf_lt_dInf_sub_le, Incognita.BatchedBandits.measure_exists_mem_le_pullCount_dInf_add_lt_pseudoKinf_le | (b) for the traces of $\mathcal V$ ($\le C_\eta U^3e^{-(1+2\eta)z}$) and of $\Pi$ for one sub-optimal arm ($\le C_\eta U^4e^{-(1+2\eta)z}$), with the hypotheses of `lem:constA`(b)-(c) (the gain $2\eta r\le m-r$; the moment conditions of `lem:pair` for $\nu_c$) and any level $z>0$; the paper's $t_{\ell+1}^{-(1+\eta)}$ is then $e^{-(1+2\eta)z_\ell}$ with (R3); (a) and (c), for the traces of the events on the run at a cutoff $t$ (the event at the count $N_c(t)$; each trace is contained in the paper's event on the stacks), for every learner; (a) $\le K\cdot2e^{-\varepsilon^2U}/(1-e^{-2\varepsilon^2})=c_{\mathcal A}(\varepsilon)e^{-\varepsilon^2U}$; (c) for $\mathcal L$ with the level $A-3\varepsilon'/4$, $A=\E_{\nu_a}[\log(1-\lambda(Y-\mu))]$ for any $\lambda$ (the paper's $\Delta_\varepsilon$ for an $\varepsilon/4$-optimal $\lambda$), and for $\mathcal U$ with any upper bound $K^+$ of the dual formula of $\Kinf(\nu_a,\mu)$; bounds $e^{-\rho'u}/(1-e^{-\rho'})$ and $n_ge^{-\rho'u}/(1-e^{-\rho'})$ (the paper's $C_{\mathcal{LU}}(\varepsilon)e^{-r_\varepsilon u}$ for each event), also over any set $T$ of cutoffs with the same bound (`measure_exists_mem_le_pullCount_pseudoKinf_lt_le`, `measure_exists_mem_le_pullCount_lt_pseudoKinf_le` and their primal versions); the tilts of all the sub-optimal arms with one $c_\theta$ and one $\varepsilon_\theta$ are `exists_tilt_moment_le_forall` (`lem:constA`(c)); the choice of the gain $\eta$ of (b) is left to the assembly; (c) at the levels of the primal $\Kinf(\nu_a,\cdot)$ of the frozen statements, $\{\Kinf(\hat\nu_a(t),\mu)<\Kinf(\nu_a,\mu)-\varepsilon'\}$ and $\{\Kinf(\hat\nu_a(t),\mu)>\Kinf(\nu_a,\mu)+\varepsilon'\}$, through `lem:primal` (`formalisation.tex`, `flem:probasA-primal`); the trace of $\mathcal F_\ell$ as a whole, for every learner: `flem:failA` |
| lem:stacks | lemma | Incognita.BatchedBandits.HY.pseudoMean_zero_history_eq, Incognita.BatchedBandits.sum_comp_rewardByCount_eq, Incognita.BatchedBandits.HY.pseudoLogMean_zero_history_eq | the stacks are LML's rewards by count `rewardByCount A R c m` on `P.prod (streamMeasure ν)` (independent, of law $\nu_c$: LML's `iIndepFun_rewardByCount_add_one_action`, `hasLaw_rewardByCount_add_one`); on a run, the empirical mean and the dual function of the empirical $\Kinf$ of $c$ at $t$ are those of the first $N_c(t)$ rewards of its stack |
| lem:structA | lemma | Incognita.BatchedBandits.hyAlg_ae_pullCount_le_max_target_and_netSize_le_sub, Incognita.BatchedBandits.hyAlg_ae_le_pullCount_mul_testKinf_of_two_mul_pullCount_lt, Incognita.BatchedBandits.hyAlg_ae_netSize_le_two_mul_pullCount_reference, Incognita.BatchedBandits.hyAlg_ae_netSize_le_pullCount_or_le_mul_log, Incognita.BatchedBandits.hyAlg_ae_min_netSize_le_pullCount, Incognita.BatchedBandits.HY.target_sub_le_imp, Incognita.BatchedBandits.HY.le_target_sub, Incognita.BatchedBandits.HY.testKinf_reference | along almost every run, for a batch $\ell+1$ whose (R2) conditions are hypotheses (in place of $\ell\ge\ell_A-4$; "$\ell\in\mathrm{Act}$" follows from the length of the paced phase), with $\vartheta_\ell\ge0$, $(1+\omega_\ell)y_\ell\ge0$ ($\omega_\ell\ge0$ for (S4)), $K\ge2$; the leader, the threshold and the targets frozen at $t_\ell$ given as `L`, `thr`, `tgt`; (S1)-(S2) `hyAlg_ae_pullCount_le_max_target_and_netSize_le_sub` (any environment), (S3) `hyAlg_ae_le_pullCount_mul_testKinf_of_two_mul_pullCount_lt` (with $N\hat K_\ell\ge h_\ell$, "rejected", in `ℝ≥0∞`), "in particular $r_\ell\in W_{\ell+1}$" `hyAlg_ae_netSize_le_two_mul_pullCount_reference` (on $\mathcal P$), (S4) without division `hyAlg_ae_netSize_le_pullCount_or_le_mul_log` ($N_c\ge U_{\ell+1}$ or $N_c\kappa(\hat\mu_\ell)\ge y_\ell\mathsf L_{\ell+1}$, which also covers $\kappa=0$) and in the paper's form `hyAlg_ae_min_netSize_le_pullCount` (with `x / 0 = 0`) |
| lem:thrA | lemma | Incognita.BatchedBandits.hyAlg_ae_threshold_eq, Incognita.BatchedBandits.HY.threshold_eq_of_forall | along almost every run, for $\ell\ge2$ with (R2) at $\ell$ as hypotheses and $\omega_{\ell-1}\ge0$: `HY.threshold … = g.logEnd ℓ`, so $h_\ell=(1-\gamma_\ell)y_{\ell-1}\mathsf L_\ell$ |
| lem:leaderA | lemma | (see flem:leaderA-run) | proved along almost every run with the events of `def:evA` read on the run (`formalisation.tex`, `flem:leaderA-run`); the paper's $\mathbf m_2$ is any bound $\bar m$ of the sub-optimal means, its $z_\ell$ any $z$ with $z+w_0\kappa(\mathbf m^\star+\varepsilon)\le\bar h_{\ell-1}$, and the conditions of `lem:constA`(a) are hypotheses |
| lem:countsA | lemma | Incognita.BatchedBandits.hyAlg_ae_logEnd_div_log_le_pullCount | along almost every run, with (R2) at $\ell-1$, $\ell$ (paper's indices), (T1) $\kappa_\varepsilon\mathsf L_{\ell-1}^{\beta-1}\ge1$, $\mathbf m^\star+\varepsilon<1$ and the trace of $\mathcal A_{\ell-1}$ on the run (upper half: $\hat{\mathbf m}_c(t_{\ell-1})\le\mathbf m_c+\varepsilon$) as hypotheses; conclusion $N_c(t_\ell)\ge\mathsf L_{\ell-1}/\kappa_\varepsilon$ for every arm (stronger than $u_\ell(\varepsilon)=\mathsf L_{\ell-2}/\kappa_\varepsilon$); the second claim is the same lemma one index lower |
| lem:goodA | lemma | (see flem:goodA-run, flem:goodA-good) | Steps 2-4 along almost every run, with the facts of Step 1 as hypotheses (`formalisation.tex`, `flem:goodA-run`); with Step 1, from the trace of $\mathcal G_\ell(\varepsilon)$ on the run (`flem:goodA-good`, without $\mathcal V_{\ell-1}^c$, $\Pi_{\ell-1}^c$, which only serve the claim that $\hat c_{\ell-1}$ is optimal); the count threshold is any $u\le\mathsf L_{\ell-2}/\kappa_\varepsilon$ |
| lem:decompA | lemma | (see flem:decompA-run, flem:decompA-DA) | (a) Case 1 is `flem:goodA-run`, Cases 2-3 and (b) are `flem:decompA-run`; (a), the inequality (eq:DA) with the indicators of the traces of $\mathcal G_\ell(\varepsilon)^c$ and $\mathcal F_\ell(\varepsilon')$ on the run, is `flem:decompA-DA` (one level $z$ for both accuracies) |
| prop:dyA | proposition | Incognita.BatchedBandits.hy_eventually_div_logEnd_lt_of_one_lt, Incognita.BatchedBandits.hyAlg_exists_integral_pullCount_le_of_one_lt, Incognita.BatchedBandits.Grid.tendsto_hyOmega, Incognita.BatchedBandits.exists_hy_net_block_sum_le, Incognita.BatchedBandits.Grid.rpow_neg_quarter_le_hyOmega, Incognita.BatchedBandits.Grid.pow_sixteen_le_logEnd_of_le_floor_logb, Incognita.BatchedBandits.exp_neg_div_one_sub_le_rpow_mul_exp, Incognita.BatchedBandits.ceil_add_one_le_mul_rpow_half, Incognita.BatchedBandits.exp_neg_div_one_sub_le_rpow_quarter_exp, Incognita.BatchedBandits.exists_const_mul_exp_neg_rpow_quarter, Incognita.BatchedBandits.Grid.sum_netSize_sub_mul_exp_neg_le, Incognita.BatchedBandits.Grid.sum_block_starts_le, Incognita.BatchedBandits.sum_block_telescoping | upper bound for $x>1$ at the batch ends (`hy_eventually_div_logEnd_lt_of_one_lt`, proved for every $w_0\ge0$, $\beta\ge2$, $\nu\in\mathcal P$ and sub-optimal arm $a$, in the order form `∀ c > x² / 𝒦_inf, ∀ᶠ ℓ, E[N_a(t_ℓ)] / log t_ℓ < c` expected by `UpperBoundAssembly`; the proposition itself, over all rounds, is frozen as `dyadic_upper` since 2026-12-04, and proved from `hyAlg_exists_integral_pullCount_le_of_one_lt`, the bound of Step 3 for every $j\ge i_0$ at every round $t\in[t_{j+3},t_{j+4}]$, for every $\vartheta$, $\gamma$ in the ranges with limit $0$, and `tendsto_level_div_log`, Lemma `lem:H` over all rounds); `HY/XSup.lean` completes Steps 0–3 and 7 from `HY/XSup/Nets.lean`, `HY/XSup/BlockNet.lean`, `HY/Decomposition.lean` and `HY/LostBatches.lean` |
| def:constC, def:ranksC, def:amb, def:high | definition | (proof-internal, not defined) | `def:evC` is defined since 2026-12-09 (row above); the ranks of `def:ranksC` are unfolded in the frozen statements (modelling decision 20); the rank $\ell_4(\varepsilon)$ and the events of `def:amb` are unfolded or written with their defining equations (`Eamb`, modelling decisions 21, 22) |
| def:amb (rank $\ell_4$) | definition | Incognita.BatchedBandits.Grid.eventually_netSize_bounds, Incognita.BatchedBandits.Grid.eventually_mul_logEnd_le_netSize, Incognita.BatchedBandits.Grid.eventually_log_le_hyGamma_mul, Incognita.BatchedBandits.Grid.eventually_le_hyGamma_mul_logEnd, Incognita.BatchedBandits.Grid.eventually_le_hyGamma_mul_netSize, Incognita.BatchedBandits.Grid.eventually_logEnd_le_four_mul, Incognita.BatchedBandits.Grid.eventually_div_four_rpow_le_netSize, Incognita.BatchedBandits.Grid.eventually_hyGamma_eq, Incognita.BatchedBandits.Grid.netSize_succ_le, Incognita.BatchedBandits.Grid.logEnd_monotone, Incognita.BatchedBandits.mul_exp_neg_le_mul_exp_neg_of_le | the rank is proof-internal; its conditions (a)–(e) are each proved for every large batch, on a grid with $x_\ell\to1$, $\beta>1$ and the default $\gamma$ (`formalisation.tex`, `flem:ranksC`); (f) (the monotonicity of $\pi$): $\pi$ is nonincreasing on $[4/(1+\eta),\infty)$ (`mul_exp_neg_le_mul_exp_neg_of_le`, `flem:amb-bounds`), so (f) holds once $\mathsf L_\ell\ge4/(1+\eta)$ |
| lem:growth | lemma | Incognita.BatchedBandits.Grid.log_t_le_of_growth, Incognita.BatchedBandits.Grid.log_t_add_sub_le | the induction of the proof is `Grid.log_t_add_sub_le` |
| lem:lowmass | lemma | Incognita.BatchedBandits.exists_card_le_sum_low_le, Incognita.BatchedBandits.t_sub_eq_sum_pullCount_sub, Incognita.BatchedBandits.sum_Ico_pullCount_sub_le, Incognita.P000.exists_card_le_sum_toReal_min_lt_le, Incognita.P000.waterLevel_nonneg_and_log_le_of_run, Incognita.P000.le_toReal_min, Incognita.P000.toReal_min_le | along every run (the frozen form, `Incognita.P000.low_batches_mass`): (W2) from `lem:W`(i) (`waterLevel_nonneg_and_log_le_of_run`), and the abstract form for the real water levels $\min(\Lambda_i,\log t_{i-1})\le\Lambda_i$ (`exists_card_le_sum_toReal_min_lt_le`), whose low batches contain those of $\Lambda$; abstract form: for any sequence of actions and water levels $\Lambda_i$ satisfying (W2) in the batches $[\ell_W,\ell)$ (the hypothesis that Lemma `lem:W`(i) provides for HY) |
| lem:levelC | lemma | Incognita.BatchedBandits.exists_rank_le_card_filter_le, Incognita.BatchedBandits.one_add_pow_le_exp, Incognita.BatchedBandits.hyAlg_ae_le_card_filter_le_imedIndex, Incognita.BatchedBandits.Grid.eventually_mul_t_le_imedEnd_sub, Incognita.P000.exists_water_rank | along every run (the frozen form, `Incognita.P000.many_high_batches`): the rank of the abstract form for the rank $\ell_W$ of `exists_water_rank` (it depends only on the grid, $\beta$ and $K$), applied to the real water levels $\min(\Lambda_j,\log t_{j-1})\le\Lambda_j$ as in `lem:lowmass`; abstract form: on a grid with $x_\ell\to1$, a rank $L_0$ (depending on $g$, $m'$, $K$, $\ell_W$ and the grid) that works for every sequence $\Lambda$ with the conclusion of `lem:lowmass`; along almost every run of HY (`hyAlg_ae_le_card_filter_le_imedIndex`, `formalisation.tex`, `flem:levelC-run`), for any parameters and environment, with a rank $\ell_W\ge2$ from which every batch is not activated or has a long IMED phase (the third condition of `def:water`) as a hypothesis, and the water level $\Lambda_j=\min(\min_cJ_{j-1}(c,t_j+1),y_{j-1}\log t_{j-1})/y_{j-1}$ (capped, so finite): at least $m'$ batches of $[2,L)$ are high at the level $(1-g)\mathsf L_L$ for every arm; with the default $\vartheta$ that hypothesis holds from some rank on (`Grid.eventually_mul_t_le_imedEnd_sub`: every large batch has $s_\ell-t_\ell\ge Kt_\ell$) |
| lem:highC | lemma | Incognita.BatchedBandits.HY.pseudoKinf_pos_and_le_mul_pseudoKinf | for the statistics of HY at the cutoff $t_{i-1}$, with (W1) at the level $v$ for the arm $c$ as a hypothesis ($N\tilde K_{i-1}(c)/y_{i-1}\ge v-\log N$, in `ℝ≥0∞`), $1\le N\le\bar N$ and $y_{i-1}\ge1$; conclusions in `ℝ≥0∞` |
| lem:constC | lemma | Incognita.BatchedBandits.dInf_sub_shift_bounds_of_gap_pos, Incognita.BatchedBandits.div_two_le_and_one_add_div_le, Incognita.BatchedBandits.mul_div_two_mul_sq_bounds, Incognita.BatchedBandits.log_le_sqrt, Incognita.BatchedBandits.div_six_mul_bounds, Incognita.BatchedBandits.le_inv_pow_max_ceil_log_div_log | (b) and the first claim of (d) for an instance of $\mathcal P$ and a sub-optimal arm, for every $\varepsilon\in(0,1]$ with $2\varepsilon\le\mathbf m^\star$ and $\varepsilon\le\Delta_a/(4c^\star)$ (`formalisation.tex`, `flem:constC-b`); (d) as $\Delta_a\ge2(\mathbf m^\star-\mathbf m_a)^2$ (P006's `kinf_bounds_of_gap_pos`, stronger than the paper's $/8$); (a) for real numbers (`mul_div_two_mul_sq_bounds`: $y=\mathsf L_\ell$ with the four lower bounds, $\kappa=\kappa(\mathbf m^\star+\varepsilon)>0$ and an integer $M$ with $(1-\delta)^{-M}\ge(1+2\eta_0)\kappa/(2\varepsilon^2)$, which `le_inv_pow_max_ceil_log_div_log` provides; `formalisation.tex`, `flem:constC-a`); (c), the exponent $(1+2\eta_0)(1-4\delta)\ge1+\eta_0$, and (d), $0<\delta<\frac1{12}$, $(1-\delta)(1-2\delta)\ge1-3\delta$: `div_six_mul_bounds`; the means and the gains of (c) are the hypotheses of the lemmas that use them |
| lem:decompC | lemma | Incognita.BatchedBandits.le_add_sum_of_classes, Incognita.BatchedBandits.sum_Ioc_sub_pred, Incognita.BatchedBandits.le_add_div_add_mul_of_le_add_div, Incognita.BatchedBandits.le_mul_of_le_add_div_sq | Steps 1–4 in abstract form (`formalisation.tex`, `flem:decompC-abstract`): a nondecreasing sequence of counts and four classes of batches (bad, good, other, ambiguous) with the bounds that Lemmas `lem:fewC`, `lem:pullsC`, `lem:logcountC`, `lem:amb` give along a run; the bounds of the good class (`le_add_div_add_mul_of_le_add_div`: $N_a(t_j)\le K+\mathsf L_L/\Delta_a+C_1\varepsilon\mathsf L_L$, Step 3) and of the other class (`le_mul_of_le_add_div_sq`: $N_a(t_j)\le C_\varepsilon N_a(t_{j-1})$, Step 4) from the conclusions of `lem:pullsC`(ii), `lem:constC`(b) and `lem:logcountC`; the identification of the classes along a run of HY is not stated |
| lem:amb | lemma | (see flem:amb-hist, flem:amb-run, flem:amb-series, flem:amb-bounds, flem:amb-series-f) | Steps 1–4 along almost every run (`hyAlg_ae_ofReal_mul_threshold_le_count_mul_testKinf`, `flem:amb-run`), with the conclusions of Steps 1–2 (from `flem:optW-run`, `flem:fewC-run`, `flem:logcountC-run` at $j=\ell+1$ and $j=\ell$), the traces of $\mathsf{Acc}_\ell$, $\mathsf{KC}_\ell$ and the conditions (b)–(d) of `def:amb` as hypotheses (plus $U_{\ell-1}\le U_\ell$); Steps 3–4 for one history of HY (`formalisation.tex`, `flem:amb-hist`): `HY.ofReal_mul_threshold_le_count_mul_testKinf` with the facts of Steps 1–2, the conditions (b)–(c) of `def:amb` (at the count $N$) and the bounds $\hat K_{\ell-1}(a)\le\Delta_a(1+3\gamma/32)$, $\hat K_\ell(a)\ge\Delta_a(1-\gamma/16)$ as hypotheses; these bounds from the traces of $\mathsf{Acc}_\ell$ and $\mathsf{KC}_\ell$: `HY.testKinf_le_old`, `HY.le_testKinf_new`; the threshold: `HY.ofReal_threshold_le_of_mem`, `HY.threshold_le`, `HY.threshold_nonneg`; Steps 1–2 along a run are `flem:optW-run`, `flem:fewC-run`, `flem:logcountC-run`; Step 7 in general form (`formalisation.tex`, `flem:amb-series`): `Grid.exists_sum_activated_le` and `eventually_rpow_mul_exp_neg_le`; Step 7 for the paper's $f=\mathfrak c\,(2\pi+p_A+\bar p_K)$ (`flem:amb-series-f`): `Grid.exists_sum_activated_rpow_add_mul_exp_neg_le`, `rpow_add_mul_sum_exp_neg_le`, `exists_rpow_mul_exp_neg_le`; Step 6 and the bound $p_A$ of Step 5 as functions of $y=\mathsf L_\ell$ (`flem:amb-bounds`): `one_add_ceil_mul_exp_neg_div_le` (with `min_div_two_le_one_sub_exp_neg`, `min_div_mul_le_one_sub_exp_neg`, `sub_log_le_mul_log`, `one_add_ceil_le_mul_sq`) and `mul_exp_neg_div_one_sub_exp_neg_le`; for every learner, the trace of $\mathsf{Acc}_\ell^c$ has probability at most $p_A(\mathsf L_\ell)$ (`measure_exists_mem_le_pullCount_abs_sub_gt_le_mul_exp_neg_rpow`) and the trace of $\mathsf{KC}_\ell^c$ at the primal $\Delta_a$ at most $2\bar p_K(\mathsf L_\ell)$ on two cutoffs (`measure_exists_mem_le_pullCount_pseudoKinf_lt_or_lt_le_mul_exp_neg`, through `lem:primal`, `flem:probasA-primal`); both for every large $\ell$ along a grid with $x_\ell\to1$, at $\zeta_\ell=c_\zeta\gamma_\ell$, $\zeta'_\ell=\gamma_\ell\Delta_a/32$ and $n_\ell\ge c_2\mathsf L_\ell$ (`Grid.eventually_measure_exists_mem_le_pullCount_abs_sub_gt_le`, `Grid.eventually_measure_exists_mem_le_pullCount_pseudoKinf_lt_or_lt_le`); the traces of $\mathcal D,\mathcal V^\star,\mathcal V_a$ are bounded by `flem:controlC-run`; not written: the event $E^{\mathrm{amb}}_\ell(\varepsilon)$ as a set of the trajectory space, and the union bound of its eight traces; condition (f) of `def:amb` is `mul_exp_neg_le_mul_exp_neg_of_le`; condition (e) gives $\gamma_\ell=\mathsf L_\ell^{-1/4}$ (`Grid.eventually_hyGamma_eq`) and $U_{\ell-1}\ge(\mathsf L_\ell/4)^\beta$ (`Grid.eventually_div_four_rpow_le_netSize`), the hypotheses of the bound on $\mathsf{Acc}_\ell^c$ |
| lem:controlC | lemma | Incognita.BatchedBandits.measure_exists_mem_le_pullCount_abs_sub_gt_le, Incognita.BatchedBandits.measure_exists_mem_lt_mul_pseudoKinf_le, Incognita.BatchedBandits.measure_exists_mem_lt_mul_pseudoKinf_and_le_le, Incognita.BatchedBandits.lintegral_sum_ite_pseudoKinf_lt_le, Incognita.BatchedBandits.sum_Icc_mul_exp_neg_le | (a)–(c) for the traces of $\mathcal D_j$, $\mathcal V^\star_j$, $\mathcal V_{a,j}$ on the run, read at the counts $N_c(s)$ of any set $T$ of cutoffs (each trace is contained in the paper's event on the stacks), for every learner: (a) $\le K\cdot2e^{-2\varepsilon^2u}/(1-e^{-2\varepsilon^2})$ for any $u>0$; (b) $\le C_\eta U^3e^{-(1+2\eta)z}$ under the gain condition $2\eta r\le\mathbf m_{a'}-r$; (c) $\le C_\eta U^4e^{-(1+2\eta)z}$ under the moment conditions of `lem:pair` (`lem:constC`(c) as hypotheses), with $C_\eta=(4+2\kappa(r))e^{2(1+2\eta)}$ (the paper's $\mathsf C_0$ for $r\le\mathbf m^\star+\bar\varepsilon$); the substitutions $u=u_j$, $z=(1-4\delta)\mathsf L_j$ and $(1+2\eta_0)(1-4\delta)\ge1+\eta_0$ (`lem:constC`(c)) are left to the assembly; (d) in the form used by `lem:decompC`, the expectation of the class-$\mathcal O$ sum over the batches whose count of $a$ increases, $\E[\sum_{2\le j\le L}N_a(t_{j-1})\mathbf 1(\Kinf(\hat\nu_a(t_{j-1}),\mu)<A-3\varepsilon'/4,\ N_a(t_{j-1})<N_a(t_j))]\le1/\rho'^2$ (through `lem:distinct`(i) and `lem:lowerdev`; the event with $<$ and an $\varepsilon/4$-optimal $\lambda$ contains the paper's $\{\Kinf(\hat\nu_{a,n},\mathbf m^\star-2\varepsilon)<D'_\varepsilon\}$; the factor $\mathsf C_\varepsilon$ is outside), for every learner with $N_a(t_1)\ge1$ almost surely |
| lem:sumC | lemma | Incognita.BatchedBandits.Grid.sum_sub_mul_rpow_neg_le, Incognita.BatchedBandits.one_div_one_sub_exp_neg_le | on every grid, for every $K,\mathsf C_0\ge0$, $\varepsilon,\eta>0$, the partial sums over `Finset.Ico 2 L` for every `L` |
| lem:goodhigh | lemma | Incognita.BatchedBandits.card_filter_lt_le_card, Incognita.BatchedBandits.hyAlg_ae_le_log_pullCount_leader, Incognita.BatchedBandits.hyAlg_ae_card_le_card_filter_le_pullCount_leader_add, Incognita.BatchedBandits.hyAlg_ae_le_card_filter_le_imedIndex_and_le_pullCount_leader | Step 2 in abstract form (`card_filter_lt_le_card`: for nondecreasing counts and leaders $L_i$ with $N_{L_i}(t_i)\ge u$ on a finite set of batches, at most $K$ of them have $N_{L_i}(t_{i-1})<u$); Steps 1–2 along almost every run of HY (`hyAlg_ae_card_le_card_filter_le_pullCount_leader_add`) for any finite set $S$ of batches $i\ge2$ high at a level $v$ for their leaders (the IMED index $J_{i-1}(\hat c_{i-1},t_i+1)\ge y_{i-1}v$, which (W1) gives for a $(\delta,j)$-high batch with $v=(1-\delta)\mathsf L_j$) and any $u\le e^v$: $N_{\hat c_{i-1}}(t_i)\ge u$ and $\#S\le\#S_{\rm go}+K$; the first two claims together with Lemma `lem:levelC` along a run (`hyAlg_ae_le_card_filter_le_imedIndex_and_le_pullCount_leader`: a rank independent of the run after which at least $M+2$ batches of $[2,L)$ are high for every arm at the level $(1-g)\mathsf L_L$ and have a leader observed $u\le e^{(1-g)\mathsf L_L}$ times at their start); Step 3 is the inequality $\tilde m\le\hat m$ (`HY.pseudoMean_le_pseudoMean_zero`), used inline in `flem:fewC-run`, `flem:optW-run` |
| lem:fewC | lemma | (see flem:fewC-run) | the common step and the two inclusions along almost every run, with the events of `def:evC` read on the run (`formalisation.tex`, `flem:fewC-run`); the set $S_{\rm go}$, its size condition and the levels are hypotheses; the arithmetic of `lem:constC`(a) ($Y\ge(1-2\delta)\mathsf L_j$, $(1-\delta)Y-w_0\kappa\ge(1-4\delta)\mathsf L_j$) is left to the user |
| lem:optW | lemma | Incognita.BatchedBandits.hyAlg_ae_integral_reference_eq_iSup | along almost every run, with the traces of $\mathcal D_j^c$ and $(\mathcal V^\star_j)^c$ up to $t_{j-1}$, the set $S_{\rm go}$ (at least two batches, high for every arm) and its size condition as hypotheses, for any net size $U\ge1$ (the paper's $U_{j-1}$) and count threshold $u$ with $2u\le U\le2e^v$; the unused assumption $t_{j-1}\ge KU_{j-1}$ is dropped (`formalisation.tex`, `flem:optW-run`) |
| lem:pullsC | lemma | Incognita.BatchedBandits.HY.pseudoMean_lt_and_ne_leader_and_pseudoKinf_le_testKinf, Incognita.BatchedBandits.hyAlg_ae_pullCount_le_card_add_div, Incognita.BatchedBandits.hyAlg_ae_pullCount_le_max_of_le_imedKinf | (i) for one history, with the conclusions of `lem:optW` (test level in $[\mu,1)$) and $D>0$ as hypotheses ($a\ne r_{j-1}$ is immediate from `hyAlg_ae_integral_reference_eq_iSup`); (ii) along almost every run for every $\omega_\ell\ge0$ and $D\le\hat K_\ell(a)$; (iii) along almost every run in the general form $N_a(t_{\ell+1})\le\max(N_a(t_\ell),1+y_\ell\log s_\ell/D,K-1+U_{\ell+1})$ for every verdict, which gives the paper's bound $c_\ell$ with $D\ge\varepsilon^2/8$, $\log s_\ell\le2\mathsf L_\ell$ (`formalisation.tex`, `flem:pullsC-run`) |
| lem:logcountC | lemma | Incognita.BatchedBandits.hyAlg_ae_le_mul_pullCount_of_le_imedIndex, Incognita.BatchedBandits.hyAlg_ae_le_mul_pullCount_of_le_imedIndex_leader | along almost every run, for one batch $i$ (Lean index `ℓ`, $i=\ell+1$) whose IMED index of the arm at its end is at least $y_{i-1}v$ (the water level $\Lambda_i\ge v$, with $v=(1-\delta)\mathsf L_j$ for a high batch) and whose IMED level is $\tilde{\mathbf m}^\star_{i-1}\le\rho<1$: $v\le(\kappa(\rho)+1)N_c(t_i)$ (then $\le(\kappa(\rho)+1)N_c(t_{j-1})$ for $i\le j-1$); with a good high batch: `hyAlg_ae_le_mul_pullCount_of_le_imedIndex_leader` (`formalisation.tex`, `flem:logcountC-run`): for a batch $i\in[2,J]$ high at the level $v$ for $c$ whose leader has $N_{\hat c_{i-1}}(t_{i-1})\ge u$, with the trace of $\mathcal D_j^c$ at $t_{i-1}$, $v\le(\kappa(\mathbf m^\star+\varepsilon)+1)N_c(t_J)$ |
| prop:fixedC | proposition | Incognita.BatchedBandits.hyAlg_exists_integral_pullCount_le_of_eq_one, Incognita.BatchedBandits.hy_eventually_div_logEnd_lt_of_eq_one | non-asymptotic bound for $x=1$: `hyAlg_exists_integral_pullCount_le_of_eq_one`, for HY with any margins $\omega_\ell\in(0,1]$ ($\ell\ge1$) tending to $0$ (monotonicity not used) and the default $\vartheta$, $\gamma$, given the constants $a'$, $\theta$, $m_2$, $\eta_0$, $\delta$ and an accuracy $\varepsilon$ with the inequalities of `lem:constC`(c)–(d): a constant $R$ with $\mathbb E[N_a(t_L)]\le\mathsf L_L/\Kinf+C_1\varepsilon\mathsf L_L+R$ for every $L$; the frozen `fixed_accuracy_upper` takes the constants from `constants_xone`; `hy_eventually_div_logEnd_lt_of_eq_one` exports it (default margins, constants of `exists_hy_xone_constants`) as the `limsup` bound expected by `UpperBoundAssembly` |
| lem:onebatch | lemma (general form) | Incognita.BatchedBandits.eventually_lt_integral_pullCount_div_log_t_succ | proved; route in `formalisation.tex` (Bretagnolle–Huber in place of data processing; the strict primal formula in place of `lem:kinf`(v) and `lem:primal`) |
| thm:lower | theorem, (i) (general form) | Incognita.BatchedBandits.eventually_lt_integral_pullCount_div_log_t | proved on every grid (the hypothesis $x_\ell\to1$ is not used) |
| thm:lower | theorem, (ii) second claim (general form) | Incognita.BatchedBandits.eventually_lt_integral_pullCount_div_log_t_of_isBigO | proved for every $x>0$; first claim through `lower_limsup` (Case B: `flem:caseB`) |
| thm:lower | theorem, (iii) (general form) | Incognita.BatchedBandits.eventually_lt_regret_div_log_t_of_forall | from the per-arm bounds; $x=1$: `flem:regret-one` |
| lem:twobatches | lemma, (ii) (general form) | Incognita.BatchedBandits.eventually_lt_integral_pullCount_div_log_t_add_two | proved at the index $\ell+1$, by the route `flem:twobatches` of `formalisation.tex`, without the hypothesis $\liminf B_\ell/t_\ell>0$; (i) frozen (`two_batches_ahead_tight`), not used by the Lean route |
| thm:main | theorem, (b) first claim (general form) | Incognita.BatchedBandits.infoModel_zero_hy | proved for all real $w_0$, $\beta$ |
| flem:masked-law | lemma (formalisation.tex) | Incognita.BatchedBandits.map_history_ite_lt_eq, Learning.IsAlgEnvSeq.isAlgEnvSeqUntil_ite_lt | "the actions up to $t_{\ell+1}$ are $\mathcal H_\ell$-measurable" of `sec:app-lower`, as an equality of laws |
| flem:switch-kl | lemma (formalisation.tex) | Incognita.BatchedBandits.klDiv_map_hist_switch | Step 2 of the proof of `lem:onebatch` |
| flem:onebatch-finite | lemma (formalisation.tex) | Incognita.BatchedBandits.exp_neg_le_of_seesRewardsUpTo | Steps 2–4 of the proof of `lem:onebatch`, at a finite horizon |
| flem:mean-lt-one | lemma (formalisation.tex) | Incognita.BatchedBandits.integral_id_lt_one_of_klDiv_ne_top | "$H\ne\delta_1$" in Step 1 of the proof of `lem:onebatch` |
| flem:hy-congr | lemma (formalisation.tex) | Incognita.BatchedBandits.HY.next_congr, Incognita.BatchedBandits.isBatched_hyAlg | HY is batched, for all parameters |
| flem:hy-grid | lemma (formalisation.tex) | Incognita.BatchedBandits.HY.next_hy_eq_of_t_eq | HY with the default parameters reads only $t_0,\dots,t_\ell$ in batch $\ell+1$ |
| flem:liminf-sum | lemma (formalisation.tex) | Incognita.BatchedBandits.eventually_lt_sum_mul | `thm:lower`(iii), "the liminf of a finite sum" |
| flem:liminf-mul | lemma (formalisation.tex) | Incognita.BatchedBandits.eventually_lt_mul_of_tendsto | |
| flem:log-ratio | lemma (formalisation.tex) | Incognita.BatchedBandits.Grid.tendsto_log_t_add_two_div_log_t | $\log t_{\ell+2}/\log t_\ell=x_{\ell+1}x_{\ell+2}\to x^2$ |
| flem:caseA | lemma (formalisation.tex) | Incognita.BatchedBandits.eventually_lt_div_log_t_of_eventually_lt_div_log_t_add_two | Case A of the proof of `thm:lower`(ii), from the conclusion of `lem:twobatches`(ii) |
| flem:caseB | lemma (formalisation.tex) | Incognita.BatchedBandits.frequently_lt_div_log_t_of_not_isBigO | Case B of the proof of `thm:lower`(ii) |
| flem:regret-one | lemma (formalisation.tex) | Incognita.BatchedBandits.eventually_lt_regret_div_log_t | `thm:lower`(iii) for $x=1$, on every grid |
| flem:com-one-sided | lemma (formalisation.tex) | Incognita.BatchedBandits.withDensity_map_hist_le, Incognita.BatchedBandits.setLIntegral_stepKernel_le | one-sided change of measure for the histories of a run |
| flem:switch-kl-left | lemma (formalisation.tex) | Incognita.BatchedBandits.klDiv_map_hist_switch_left, Learning.IsAlgEnvSeq.isAlgEnvSeqUntil_of_feedback_eq | the switched environment with the bandit on the right |
| flem:dp | lemma (formalisation.tex) | Incognita.BatchedBandits.exp_neg_div_le_of_klBer_le | data processing, multiplicative form |
| flem:alt-laws | lemma (formalisation.tex) | Incognita.BatchedBandits.exists_unitLaws_mean_mem_Ioo, Incognita.BatchedBandits.mix_mem_unitLaws, Incognita.klDiv_mix_le, Incognita.BatchedBandits.exists_two_alternatives | the alternative instances $\kappa^+,\kappa^-$ (replaces `lem:tilts`) |
| flem:twobatches-finite | lemma (formalisation.tex) | Incognita.BatchedBandits.pow_mul_exp_neg_le_integral_pullCount_div_add | the finite-horizon inequality two batches ahead |
| flem:twobatches | lemma (formalisation.tex) | Incognita.BatchedBandits.eventually_lt_integral_pullCount_div_log_t_add_two, Incognita.BatchedBandits.mul_log_t_add_two_lt_integral_pullCount, Incognita.BatchedBandits.mul_lt_of_mul_neg_add_neg_div_le, Incognita.BatchedBandits.two_mul_integral_pullCount_div_add_le_rpow_div | `lem:twobatches`(ii) |
| flem:upper-assembly | lemma (formalisation.tex) | Incognita.BatchedBandits.isBigO_log_t_of_eventually_div_lt, Incognita.BatchedBandits.isConsistentAtBatchEnds_of_isBigO, Incognita.BatchedBandits.isConsistentAtBatchEnds_of_upper, Incognita.BatchedBandits.tendsto_div_log_t_of_upper, Incognita.BatchedBandits.tendsto_regret_div_log_t_of_tendsto, Incognita.BatchedBandits.hy_isConsistent_of_upper, Incognita.BatchedBandits.hy_tendsto_count_of_upper, Incognita.BatchedBandits.hy_tendsto_regret_of_upper, Incognita.BatchedBandits.eventually_div_lt_of_forall_le_add | the proof of `thm:upper` after the upper bounds: the three frozen statements of `thm:upper` from the $\limsup$ bound for HY; `eventually_div_lt_of_forall_le_add` turns the bounds at a fixed accuracy of `prop:fixedC` into that $\limsup$ bound |
| flem:frozen | lemma (formalisation.tex) | Incognita.BatchedBandits.HY.count_history, Incognita.BatchedBandits.HY.pseudoMean_history, Incognita.BatchedBandits.HY.pseudoKinf_history, Incognita.BatchedBandits.HY.leader_history, Incognita.BatchedBandits.HY.imedKinf_history, Incognita.BatchedBandits.HY.reference_history, Incognita.BatchedBandits.HY.testKinf_history, Incognita.BatchedBandits.HY.threshold_history, Incognita.BatchedBandits.HY.target_history, Incognita.BatchedBandits.HY.imedIndex_history, Incognita.BatchedBandits.HY.imedIndex_history_mono, Incognita.BatchedBandits.hyAlg_ae_action_eq, Incognita.BatchedBandits.HY.next_of_imedPhase, Incognita.BatchedBandits.HY.next_of_pacedPhase, Incognita.BatchedBandits.hyAlg_ae_imedIndex_action_le | the statistics of HY at a batch end are frozen along a run; the actions of a run are HY's rule |
| flem:rational-sup | lemma (formalisation.tex) | Incognita.BatchedBandits.HY.pseudoKinf_eq_iSup_real, Incognita.BatchedBandits.HY.ofReal_pseudoLogMean_le_pseudoKinf, Incognita.BatchedBandits.HY.continuousAt_pseudoLogMean, Incognita.BatchedBandits.HY.pseudoKinf_le_of_forall | the remark of `def:kinf`: the rational and real suprema of HY's dual formula agree (first Open problem below, now proved) |
| flem:regret-caseB | lemma (formalisation.tex) | Incognita.BatchedBandits.frequently_lt_regret_div_log_t_of_not_isBigO | the regret `limsup` when some count is not logarithmic |
| flem:leaderA-run | lemma (formalisation.tex) | Incognita.BatchedBandits.hyAlg_ae_integral_leader_eq_iSup, Incognita.BatchedBandits.hyAlg_ae_pseudoMean_reference_le, Incognita.BatchedBandits.HY.reference_spec, Incognita.BatchedBandits.HY.pseudoMean_le_leader, Incognita.BatchedBandits.HY.ofReal_le_mul_pseudoKinf_zero_add | `lem:leaderA` with the events read on the run; Lean indices: the paper's $\ell$ is `ℓ + 2` |
| flem:goodA-run | lemma (formalisation.tex) | Incognita.BatchedBandits.hyAlg_ae_le_mul_testKinf_and_pullCount_le_max, Incognita.BatchedBandits.HY.testKinf_le_imedKinf, Incognita.BatchedBandits.HY.target_le_of_rejected, Incognita.BatchedBandits.hyAlg_ae_pullCount_le_max' | `lem:goodA`, Steps 2-4; `hyAlg_ae_pullCount_le_max'` is `lem:imedround` along a run with $\tilde K_\ell(c)\ge D$ in `ℝ≥0∞`; Lean indices: the paper's $\ell$ is `ℓ + 1` |
| flem:decompA-run | lemma (formalisation.tex) | Incognita.BatchedBandits.hyAlg_ae_net_le, Incognita.BatchedBandits.pullCount_le_add_sub, Incognita.BatchedBandits.le_max_add_sum_of_step | `lem:decompA`(a) Cases 2-3 and (b) |
| flem:goodA-good | lemma (formalisation.tex) | Incognita.BatchedBandits.hyAlg_ae_pullCount_le_max_of_good | `lem:goodA` with its Step 1, from the trace of the good event on the run; Lean indices: the paper's test at $t_\ell$ is at `t (ℓ + 3)` |
| flem:decompA-DA | lemma (formalisation.tex) | Incognita.BatchedBandits.hyAlg_ae_pullCount_le_max_add | `lem:decompA`(a), the inequality (eq:DA) along a run, with `if` on the traces of the events; Lean indices as in `flem:goodA-good` |
| flem:failA | lemma (formalisation.tex) | Incognita.BatchedBandits.measure_not_accurate_and_not_rejected_le | `lem:probasA`(a)-(b) for the trace of $\mathcal F_\ell$ on the run, for every learner |
| flem:failA-sum | lemma (formalisation.tex) | Incognita.BatchedBandits.sum_batch_mul_measure_not_accurate_and_not_rejected_le | `lem:sumsA`(b) for these traces: the last sum of (eq:main2A), $\sum_\ell B_{\ell+1}\PP(\mathcal F_\ell)$, is bounded independently of the horizon |

The satisfiability witnesses are in `Incognita/P000/Witnesses.lean`
(`Incognita.P000.<name>_satisfiable`, one per frozen statement), and, for the probabilities of
the events on the stacks (modelling decision 18), in its continuation
`Incognita/P000/WitnessesStacks.lean` (the first file is at the length limit of a file); those of
the appendix $x=1$ on the stacks are in `Incognita/P000/WitnessesXOne.lean` (modelling decision
20), `Incognita/P000/WitnessesProbXOne.lean` (modelling decision 21) and
`Incognita/P000/WitnessesAmbXOne.lean` (modelling decisions 22, 24).

## Modelling decisions

1. **Setting reused from P006.** Arms, instances, grids, batched learners, information models and
   consistency at the batch ends are P006's objects (`Grid`, `unitBandits`, `unitLaws`,
   `IsBatched`, `InfoModel`, `IsConsistentAtBatchEnds`), so that P006's results apply. Arms are a
   `Fintype α` with `MeasurableSingletonClass α` and `DecidableEq α`; `K ≥ 2` is the hypothesis
   `hK : 2 ≤ Fintype.card α` of every statement; grids are `Grid (Fintype.card α)` (the paper's
   $B_1\ge\max(2,K)$ is a field of the structure).
2. **Rounds from 0.** The paper's round $t\in(t_\ell,t_{\ell+1}]$ is the Lean round
   `n = t - 1 ∈ [t ℓ, t (ℓ+1))`, i.e. `g.batchOf n = ℓ + 1`. Quantities at batch ends do not shift:
   the paper's $N_c(t_\ell)$ is `pullCount IT.action c (g.t ℓ)`. Inside HY, the current count
   $N_c(t-1)$ is `pullCount' n h c` (pulls in the history of the `n` rounds before `n`), the
   statistics at $t_\ell$ use the rounds `< t ℓ`, and the paper's $\log t$ is `log (n + 1)`.
3. **$\mathcal K_{\inf}$.** In the frozen statements, $\mathcal K_{\inf}(\nu_a,\mathbf m^\star)$
   is LMLExplore's `dInf unitLaws (ν a) m⋆` (infimum of `klDiv` over laws on $[0,1]$ of mean
   $>\mathbf m^\star$), as the roadmap plans and P006 does; the paper's Definition `def:kinf`
   identifies it with its dual formula ([HT10, Theorem 8]). The statements use its `toReal`,
   faithful because it is finite and positive for $\nu\in\mathcal P$ and a sub-optimal arm.
   Inside HY the divergence of the pseudo-empirical law is computed by the dual formula
   (`HY.pseudoKinf`), with the supremum over **rational** $\lambda$, as the paper's own remark in
   `def:kinf` allows ("for an empirical distribution, the supremum can be taken over rational
   $\lambda$"); this makes measurability provable. For rewards in $[0,1]$ the function of
   $\lambda$ is continuous on $[0,1/(1-\mu))$, so the rational and real suprema agree; this
   equality is not proved here (Open problems). The case $\mu = 1$ of the paper is the branch
   $\mu\ge1$ (`0` if the pseudo-mean is 1, `∞` otherwise); values in `ℝ≥0∞`.
4. **HY as an LML algorithm.** `hyAlg w₀ β ω θ γ g := Algorithm.deterministic (HY.next …)`, with the
   measurability of the action function proved (`HY.measurable_next`): every step is a
   composition of measurable statistics with LML's measurable `argmax`/`argmin` and
   `Measurable.ite`. The parameters $\omega_\ell,\vartheta_\ell,\gamma_\ell$ are sequences
   `ℕ → ℝ`; the default ones (`Grid.hyOmega`, `Grid.hyTheta`, `Grid.hyGamma`) are functions of
   `g.t ℓ`, so that `hy w₀ β g := hyAlg w₀ β g.hyOmega g.hyTheta g.hyGamma g` is the paper's
   HY$(w_0,\beta,\omega^{\mathrm{dy}},\vartheta,\gamma)$, and `fun g ↦ hy w₀ β g` is the family over
   grids whose membership in $\mathcal M_0$ is frozen (`hy_infoModel_zero`).
5. **Tie rules.** The paper fixes the tie rules and does not use them. Here: the leader and the
   reference are LML's `argmax` (a fixed function of the vector of values); the IMED arm is the
   leader when it minimises $J_\ell$, and LML's `argmin` of $J_\ell$ otherwise; the "first arm in a
   fixed order" of the paced rule is the arm of smallest index in `Fintype.equivFin α` (computed as
   the unique maximiser of minus the index on the demanding arms); batch 1 plays the arm of index
   `n mod K` (the arms in turn). Nothing else in HY is left free.
6. **Pieces of HY, one by one** (paper Definition `def:hy` → Lean, at the round `n` of batch
   `ℓ + 1`, `r = t ℓ`): $N_c$ = `HY.count h r c`; $\tilde{\mathbf m}_c$ = `HY.pseudoMean w₀ h r c`
   (sum of the rewards of `c` before `r` divided by `N_c + w₀`); $\hat c_\ell$ = `HY.leader w₀ h r`;
   $\tilde K_\ell(c)$ = `HY.imedKinf w₀ h r c`; $W_\ell$ = `HY.IsWellSampled h r (U ℓ)` ($U\le 2N_c$,
   i.e. $N_c\ge U/2$); $r_\ell$ = `HY.reference`; $\hat K_\ell(c)$ = `HY.testKinf w₀ h r (U ℓ) c`;
   $J_\ell(c,t)$ = `HY.imedIndex w₀ (x_ℓ²) h r c` in `EReal` (`0 · ∞ = 0`, `N · ∞ = ∞` for
   $N\ge1$, the paper's convention); $\hat\Lambda_\ell$ ($\ell\ge2$) = `HY.threshold` (computed in
   `ℝ≥0∞` with $\min\emptyset=\infty$, then `toReal`, finite because it is at most $\mathsf
   L_\ell$), $\hat\Lambda_1=\mathsf L_1$; $h_\ell=(1-\gamma_\ell)y_{\ell-1}\hat\Lambda_\ell$ with
   $y_{\ell-1}$ = `g.ratio (ℓ-1) ^ 2` (`g.ratio 0 = 1` gives $y_0=1$); $n_{\ell,c}(t)$ =
   `HY.target` (`h / ∞ = 0` as the paper says); the rule = `HY.pacedArm`; $U_j$ = `Grid.netSize`,
   $s_\ell$ = `Grid.imedEnd`.
7. **Limits.** Real sequences that may be unbounded: $\liminf_\ell u_\ell\ge L$ is
   `∀ c < L, ∀ᶠ ℓ in atTop, c < u ℓ`, $\limsup_\ell u_\ell\ge L$ is
   `∀ c < L, ∃ᶠ ℓ in atTop, c < u ℓ`, limits are `Filter.Tendsto … (nhds L)`. These are the forms
   the author's own Lean statements used (DOSSIER.md, section 7). $O(\log t_\ell)$ is
   `Asymptotics.IsBigO Filter.atTop`.
8. **Regret.** The paper's pseudo-regret $\mathfrak R(t)=\sum_c\Delta_c\,\mathbb E[N_c(t)]$ is
   written as this sum (it equals the expectation of LML's `regret` by
   `integral_regret_eq_sum_gap_mul_integral_pullCount`); $C_x$ sums over
   `Finset.univ.filter (0 < gap ν ·)`.
9. **Which items are frozen, and how.** Theorem `thm:lower`(ii) assumes $x>1$; a satisfiability
   witness for that hypothesis would need a batched learner consistent on $\mathcal P$ on a grid
   with $x>1$, which only Theorem `thm:upper` provides. Its two claims are frozen through
   Theorem `thm:main`(a), which states them for every $x\ge1$ (`lower_limsup`, `lower_liminf`;
   the paper's proof of `thm:main`(a) is "(a) is Theorem `thm:lower`"), so nothing of
   `thm:lower`(ii) is lost and every frozen statement has a witness. In `lower_liminf` and
   `lower_regret_liminf` the paper's condition "$x=1$, or $x>1$ and the counts are logarithmic" is
   written "$x=1$ or the counts are logarithmic", equivalent since $x\ge1$. The counts in
   `thm:main`(a) ("its counts are logarithmic") are those of the arm $a$, as in
   `thm:lower`(ii). Theorem `thm:upper` is frozen for every $w_0\ge0$, $\beta\ge2$ (its last
   sentence), which contains the default parameters; `thm:main`(b) is then these statements plus
   `hy_infoModel_zero`. Lemma `lem:onebatch` is frozen because the roadmap's item F1 is "its
   one-batch lemma". The non-asymptotic Propositions `prop:dyA` and `prop:fixedC` are proof steps,
   not headlines, and are not frozen.
10. **Witnesses.** Two arms (`Bool`), the Bernoulli instance $(\mathrm{Ber}(0.7),\mathrm{Ber}(0.5))$
    of P006, the sequential grid $\mathsf S_2$ ($x=1$), and LMLExplore's KL-UCB as the consistent
    batched learner: it is consistent on the bandits with rewards in $[0,1]$
    (`KLUCB.isConsistent`), hence at the batch ends of every grid, and it is batched on
    $\mathsf S_2$ (`Incognita.P000.klucb_isBatched_sequential_two`: at the round 1 the only arm of
    index `⊤` is the arm not pulled at the round 0, so it ignores that reward).

11. **The tools lemmas** (owner, 2026-12-01: every result of the paper is frozen, which
    supersedes the end of item 9 for `prop:dyA` and `prop:fixedC`; they remain to be frozen, with
    the other lemmas not frozen yet). The lemmas of the appendix "Tools" (`lem:primal` to
    `lem:chain`, except `lem:stacks`) are frozen as the paper states them, one statement per lemma
    (three for `lem:sums`), the items of a lemma as a conjunction:
    - $\mathcal K_{\inf}(G,\mu)$ is `dInf unitLaws G μ` (primal, strict mean), as in the other
      frozen statements; only `lem:primal`, whose content is the identity between the dual formula
      and the primal one with mean $\ge\mu$, writes the dual formula, as an `ℝ≥0∞` supremum of
      `ENNReal.ofReal` of the integrals over $\lambda\in[0,\frac1{1-\mu})$. Inequalities involving
      $\mathcal K_{\inf}$ are written in `ℝ≥0∞` (a subtraction becomes an addition on the other side),
      equivalent because $\mathcal K_{\inf}\le\kappa(\mu)<\infty$ for $\mu<1$.
    - An empirical law $\hat\nu_n$ (or $\widehat G$) is written inline,
      `(n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (Y i ω)` (Tau Ceti's
      `empiricalFiniteMeasure` is the same measure; its module is not built in this checkout, and
      no definition is needed). The event $n\mathcal K_{\inf}(\hat\nu_n,r)\ge z$ is
      `ENNReal.ofReal z ≤ n * dInf unitLaws ν̂_n r`.
    - I.i.d. variables in $[0,1]$ are `Y : ℕ → Ω → ℝ` with `iIndepFun Y P`, `HasLaw (Y i) ν P`
      and `ν ∈ unitLaws`, indexed from $0$; probabilities are `P {ω | …} : ℝ≥0∞` against
      `ENNReal.ofReal` of the paper's bounds.
    - Series of nonnegative terms are bounded through their partial sums (`Finset.Ico 2 L`, every
      `L`), or in `ℝ≥0∞` (`tsum`, `lintegral`) when the bounding series or integral may diverge
      (`lem:sums`(iii), (iv)); `lem:sums`(iv)–(v) and `lem:chain` keep the paper's integer indices
      (`ℤ`).
    - `lem:distinct` is stated for the counts `pullCount A a (g.t j) ω` of any sequence of actions
      (a run of any learner is one).
    - Witnesses: Dirac laws, small constants, and the coordinates of
      `Measure.infinitePi (fun _ ↦ ν)` on `ℕ → ℝ` (`Incognita.P000.iid_coord`) for the i.i.d.
      sequences.

12. **The grid lemmas of the upper bounds** (statements pull request, 2026-12-03): `lem:sparse`,
    `lem:H`, `lem:growth`, `lem:sumC` involve the grid only (and, for `lem:sparse`, the default
    activation exponents `Grid.hyTheta`), so they are frozen with no instance, learner or run.
    - `lem:sparse`: $\mathrm{Act}$ is written inline, `1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1)`
      ($t_{\ell+1}>s_\ell$, Definition `def:hy-vocab`); the number of batches is the `Set.encard`
      of their set (`⊤` if infinite, so no junk value), the sum and the series are `tsum`s in
      `ℝ≥0∞` of `ENNReal.ofReal` of the values of $f$, and the supremum is the `ℝ≥0∞` supremum.
    - `lem:H`: $\mathsf H_j$ is written inline as in `Grid.tendsto_iSup_ratio_sq_mul_logEnd_div`,
      and $\mathsf H(t)$ for a round $t$ of the paper (from $1$) with the batch index
      $j=$ `g.batchOf (t - 1) - 1` of the round ($t\in(t_j,t_{j+1}]$), and $0$ for $t\le t_1$.
    - `lem:sumC`: the paper's lemma is for $\varepsilon\in(0,\varepsilon_0]$ and the constants
      $\eta_0$, $\mathsf C_0$ of Definition `def:constC`, which depend on the instance, the arm
      $a$ and a tilt chosen by Lemma `lem:theta`. Its statement and proof use only $\varepsilon>0$,
      $\eta_0>0$ and $\mathsf C_0\ge0$, so it is frozen for all such values (as `exists_good_tilt`
      is frozen for every $m_\star$), which contains the paper's lemma; the sum
      $\sum_{j=2}^L$ is over `Finset.Icc 2 L`.
    - Witnesses: the grid $\mathsf S_2$ ($x=1$) for `lem:H`; the doubly exponential grid
      $\mathsf D_2$ (`Incognita.P000.dExpTwo`, every ratio $x_\ell=2$) for `lem:growth`, with
      $k_0=1$, $n=2$, $S=\{2\}$, $\beta_0=1$, $W'=0$, $h'=1$.
    - The standing assumption $x_\ell\to1$ of the appendix "Upper bound when $x=1$", where
      `lem:growth` and `lem:sumC` sit, is not used by them and not assumed (every grid).

13. **Runs of HY** (statements pull request, 2026-12-03): the lemmas of the appendix
    "Deterministic properties of HY" (`lem:imedround`, `lem:service`, `lem:W`) and of the water
    level (`lem:lowmass`, `lem:levelC`) hold "for every run of HY on every sequence of rewards in
    $[0,1]$: no probability is involved". They are frozen in that deterministic form.
    - A run is a trajectory `(O, A, Y)` (LML's `history O A Y n ω`, rounds from $0$) at an outcome
      `ω`, with `Y n ω ∈ [0, 1]` and `A n ω = HY.next w₀ β ωs θ γ g n (history O A Y n ω)` for
      every `n`. The outcome only labels the run. Almost every trajectory of
      `trajMeasure (hyAlg …) env` on an instance of $\mathcal P$ is a run
      (`hyAlg_ae_action_eq`, `ae_feedback_mem_Icc`), so `prove` gets the existing `hyAlg_ae_*`
      lemmas from the same deterministic steps, and the satisfiability witnesses take a run there
      (`Incognita.P000.exists_hy_run`).
    - Parameters as in Definition `def:hy`: `w₀ ≥ 0`, `β ≥ 2`, and for $\ell\ge1$ the margins
      $\omega_\ell\in(0,1]$ non-increasing, $\vartheta_\ell\in(0,1]$, $\gamma_\ell\in(0,\frac12]$
      (the values at $\ell=0$ are never read by HY). `lem:W` takes the default $\vartheta$ (it says
      so); `lem:lowmass` and `lem:levelC` take the setting of their appendix: $x_\ell\to1$,
      $\omega_\ell\to0$, $\vartheta$ and $\gamma$ the defaults.
    - The statistics of HY at a batch end $t_\ell$ (leader, $\tilde K_\ell$, threshold, targets)
      are those of `Incognita.BatchedBandits.HY` on the history of the rounds before $t_\ell$,
      `history O A Y (g.t ℓ) ω` at the cutoff `g.t ℓ`; in `lem:service` the leader, the threshold
      $h_\ell$ and the targets $n_{\ell,c}(t)$ are named `L`, `thr`, `tgt` with their defining
      equations, exactly as `HY.next` uses them at the paced round $t$.
    - The water level $\Lambda_j=\min_c\big(N_c(t_j)\tilde K_{j-1}(c)/x_{j-1}^2+\log N_c(t_j)\big)$
      is written as the infimum over the arms in `EReal` of the `ℝ≥0∞` quotient
      $N\tilde K/x^2$ plus $\log N$ (so $\tilde K=\infty$ gives $\infty$).
    - The rank $\ell_W$ (the least $j\ge2$ from which the three conditions of `def:water` hold) is
      unfolded: `lem:W` is stated for every $j\ge2$ from which the conditions hold (the same set as
      $j\ge\ell_W$), `lem:lowmass` for every such rank `lW` (equivalent: the paper's statement for
      $\ell_W$ gives it for every larger rank by restricting a sum of nonnegative terms, and
      $\ell_W$ is such a rank). In `lem:levelC` the order of the quantifiers carries "the rank
      depends only on $g$, $m'$, $K$, $\beta$ and the grid": $w_0$, the margins and the run come
      after the rank.
    - Counts at a paper round $t$ are `pullCount A c t ω` (pulls in the paper's rounds
      $1,\dots,t$); a statement about "the round $t$ of batch $\ell+1$" uses the 0-based round
      $n=t-1$ with `g.batchOf n = ℓ + 1`, an IMED round is `n + 1 ≤ g.imedEnd θ ℓ`, and
      $\log t$ is `Real.log (n + 1)`. In `lem:service` the paper's rounds are kept, and the
      quantities are natural numbers (the positive part and the differences that may be negative
      are the truncated subtraction of `ℕ`, which gives the same statements).
    - Witnesses: two arms, $w_0=1$, $\beta=2$, $\omega_\ell=1$, $\gamma_\ell=\frac12$; for
      `lem:imedround` the grid $\mathsf S_2$ with $\vartheta_\ell=1$, $\ell=1$; for `lem:service`
      the grid $\mathsf D_2$ with $\vartheta_\ell=\frac12$ and $\ell=1$ (batch 2 is activated:
      $s_1=\lfloor2^{3/2}\rfloor<4=t_2$); for `lem:W` the grid $\mathsf S_2$ with the default
      $\vartheta$; for `lem:lowmass`, `lem:levelC` the grid $\mathsf S_2$ with the default
      $\omega$, $\vartheta$, $\gamma$ (`Incognita.P000.hy_x_one_setting_satisfiable`) and $g=\frac12$;
      for `lem:W`, `lem:lowmass` a rank from which the three conditions of $\ell_W$ hold
      (`Incognita.P000.exists_water_rank`, on every grid).

14. **Two batches ahead and boundary tilts** (statements pull request, 2026-12-03): `lem:twobatches`
    and `lem:tilts`, frozen because every result of the paper is.
    - `lem:twobatches` keeps the paper's indices ($N_a(t_{\ell-1})$ over $\log t_{\ell+1}$, with
      the natural subtraction `ℓ - 1`, which changes only the term at $\ell=0$) and its hypothesis
      $\liminf_\ell B_\ell/t_\ell>0$, written `∃ b > 0, ∀ᶠ ℓ, b < (t ℓ - t (ℓ - 1)) / t ℓ`
      (equivalent: the ratios lie in $[0,1]$); the standing hypotheses of the lower-bound
      appendix (batched, consistent on $\mathcal P$, $\nu\in\mathcal P$, $a$ sub-optimal) are
      those of `one_batch_ahead`. In (i), $\lim_{C\to\infty}\limsup_\ell p_\ell(C)=0$ is written
      `∀ η > 0, ∃ C, ∀ᶠ ℓ, p_ℓ(C) ≤ η` (equivalent, $p_\ell(C)$ being nonincreasing in $C$), and
      $\mathbb P_\nu$ is `Measure.real` of the trajectory measure. (ii) "$O(\log t_{\ell+1})$" is
      `∃ C, ∀ᶠ ℓ, E[N_a(t_ℓ)] ≤ C log t_(ℓ+1)` (both sides nonnegative).
    - `lem:tilts`: a boundary tilt (`def:tilt`, proof-internal, written inline in both
      statements) is `G ∈ unitLaws` with `∫ x, x ∂G = m⋆` and a measurable density
      `h : ℝ → ℝ≥0∞`, `c_G : ℝ≥0∞`, `C : ℝ` with `G = (ν a).withDensity h + c_G • δ_1` and
      $e^{-C}\le h\le e^C$ $\nu_a$-a.s.; $\rho^\pm$ are written out with `ENNReal.ofReal`
      weights; densities are `Measure.rnDeriv` and their logarithms are taken of the `toReal`;
      $D_G$ is one constant for both $\rho$ and both densities (`lem:typ` uses it so).
    - Witnesses: `lem:twobatches` excludes $\mathsf S_2$ ($B_\ell/t_\ell\to0$); the grid is the
      geometric grid $\mathsf G_2$ ($B_\ell/t_\ell=\frac12$ for $\ell\ge2$, ratios $\to1$) with
      HY and the default parameters, consistent there by `Incognita.P000.hy_isConsistent`, with
      logarithmic counts by `Incognita.P000.hy_tendsto_count` and, for (i), tight by Markov's
      inequality (`Incognita.P000.hyGeoTwo_tight`). `lem:tilts`(b): the boundary tilt
      $G=\frac35\mathrm{Ber}(0.5)+\frac25\delta_1$ of the arm `false` of the example instance
      (mean $0.7=\mathbf m^\star$, `Incognita.P000.exampleTilt_isBoundaryTilt`) and $s=\frac12$.

15. **Constants, ranks and propositions of the upper bounds** (statements pull request,
    2026-12-04): `lem:constA`, `lem:ranksA`, `prop:dyA`, `lem:constC`, `prop:fixedC`.
    - Instances, $\mathbf m^\star$ (`ms`, with its defining equation), the means
      `∫ y, id y ∂(ν c)` and $\mathcal K_{\inf}(\nu_a,\mu)$ (the `toReal` of the primal
      `dInf unitLaws (ν a) μ`, finite for $\mu<1$) as in the other frozen statements.
      $\Delta=\mathbf m^\star-\mathbf m_2$ is a variable characterised as the smallest positive gap
      (attained, and below every positive gap), and $\mathbf m_2$ is written `ms - Δ`.
    - **Choices.** Definitions `def:constA` and `def:constC` build their constants from tilts
      "given by Lemma `lem:theta`", a choice the paper does not fix. The statements hold for every
      tilt satisfying Lemma `lem:theta`(i) (for each sub-optimal arm in `def:constA`, a family
      `θ : α → ℝ`; for $\nu_a$ in `def:constC`), with $c_\theta$, $\varepsilon_\theta$ and every
      derived constant ($\bar\varepsilon$, $\eta_g$, $C_\eta$, $c^\star$, $\varepsilon_0$,
      $\eta_0$, $\delta$, $C_1$) given as a variable with its defining equation, as in
      `exists_good_tilt`. The minima over the sub-optimal arms are infima over the subtype
      `{c // 0 < gap ν c}` (finite and nonempty). The other constants ($D_\varepsilon$,
      $K^+_\varepsilon$, $D'_\varepsilon$, $M_\varepsilon$, $u_\ell$, $\kappa$) are written out.
    - **Settings.** Each statement carries the standing assumptions of its appendix that bear on
      its objects: for $x>1$, $x_\ell\to x>1$, $\vartheta_\ell\to0$, $\gamma_\ell\to0$ (with the
      ranges of `def:hy` for $\ell\ge1$), $w_0\ge0$, $\beta\ge2$; for $x=1$, $x_\ell\to1$, $w_0\ge0$
      (and, for `prop:fixedC`, the margins of the appendix and the default $\vartheta$, $\gamma$,
      as in `low_batches_mass`). Margins that a statement does not read are not assumed.
    - **Stacks.** In `lem:constA`(b), (c) the stack of an arm is an i.i.d. sequence of its law on
      a probability space `(Ω, P)` that is a parameter of the statement, with the empirical law
      and the event $n\mathcal K_{\inf}(\hat\nu_n,r)\ge z$ written as in `single_gain`.
    - **Ranks.** The rank $\ell_A$ of `def:ranksA` is the least $\ell\ge5$ from which (R1)–(R3)
      hold at every $\ell'\ge\ell-3$; "$\ell_A$ exists" is the existence of such an $\ell$, and the
      claims "for $k\ge\ell_A-4$" and "$\ell_1(\varepsilon,\varepsilon')$ exists" are stated for
      every rank with this property, which is equivalent (the least one has it; a larger one gives
      weaker claims). $\ell-1\in\mathrm{Act}$ is $s_{\ell-1}<t_\ell$, as in `activated_sparse`.
    - **Propositions.** `prop:dyA` is stated over all rounds $t$ (the paper's
      $\limsup_{t\to\infty}$), with $\mathbb E[N_a(t)]$ the integral of `pullCount IT.action a t`
      and the $\limsup$ in the form of decision 7; `prop:fixedC` replaces the explicit
      $R(\varepsilon)=t_{\ell_5(\varepsilon)-1}+K+C_\pi(\varepsilon)+C_\varepsilon/\rho_\varepsilon^2
      +C_4(\varepsilon)$, built from ranks and series of its appendix, by `∃ R : ℝ` after
      $\varepsilon$ and before $L$: the content "finite and independent of $L$" is kept.
    - Witnesses (`Incognita/P000/Witnesses.lean`): the example instance, $\Delta=\frac15$, tilts
      from the proved `Incognita.P000.exists_good_tilt` (`exists_tilt_of_gap_pos`, with
      $c_\theta,\varepsilon_\theta>0$), $\varepsilon=\bar\varepsilon>0$
      (`constants_xsup_satisfiable`) or $\varepsilon=\varepsilon_0>0$ (`example_constC`, with
      $d_a>0$ from `Incognita.P006.kinf_bounds_of_gap_pos`); for $x>1$ the grid $\mathsf D_2$
      ($x=2$), $\vartheta_\ell=\frac1{\ell+1}$, $\gamma_\ell=\frac1{2(\ell+1)}$
      (`dyadic_upper_satisfiable`, `ranks_xsup_satisfiable`); for $x=1$ the setting of
      `hy_x_one_setting_satisfiable` (`fixed_accuracy_upper_satisfiable`) or $\mathsf S_2$ with
      $w_0=1$ (`constants_xone_satisfiable`).

16. **The run lemmas of the upper bounds** (statements pull request, 2026-12-07): `lem:structA`,
    `lem:thrA` (appendix $x>1$) and `lem:highC` (appendix $x=1$), the lemmas of these appendices
    that involve the run of HY and no event on the stacks. Their proofs are deterministic, so they
    are frozen along every run of HY on every sequence of rewards in $[0,1]$, as in decision 13,
    with the statistics at a batch end computed on the history of the rounds before it.
    - **The rank $\ell_A$.** "$\ell\ge\ell_A-4$" (`lem:structA`) and "$\ell\ge\ell_A-3$"
      (`lem:thrA`) are written for every `lA ≥ 5` with the property of $\ell_A$ ((R1)–(R3) at every
      $\ell'\ge$ `lA - 3`, written out as in `ranks_xsup`, decision 15) and every $\ell$ with
      $\ell\ge$ `lA - 4` (resp. `lA - 3`): equivalent, $\ell_A$ being the least such `lA`. As (R3)
      reads the constants $\bar\varepsilon$, $\eta_g$ of `def:constA`, the statements carry the
      instance, its $\mathbf m^\star$, $\Delta$, the tilts of the sub-optimal arms and these
      constants with their defining equations, exactly as `ranks_xsup`; the run itself does not
      depend on the instance (every sequence of rewards in $[0,1]$).
    - **The setting** is that of each appendix: for $x>1$, $x_\ell\to x>1$, $\vartheta_\ell\to0$,
      $\gamma_\ell\to0$ in their ranges, $w_0\ge0$, $\beta\ge2$ and margins $\omega_\ell\in(0,1]$
      non-increasing (read by the run); for $x=1$, as in `low_batches_mass`.
    - **Notation.** The leader, the threshold $h_\ell$ and the targets are `L`, `thr`, `tgt` with
      their defining equations, as in `paced_service`; $\mathcal W_j$ is written
      $U_j\le2N_c(t_j)$; the reference, the test level $\hat\mu_\ell$ and $\hat K_\ell$ are
      `HY.reference`, its `HY.pseudoMean` and `HY.testKinf` at $t_\ell$ with $U_\ell$; "rejected" is
      `0 < K̂ ∧ ofReal h_ℓ ≤ N_c(t_ℓ) * K̂`. (S4) is written without division,
      $N\ge U_{\ell+1}$ or $x_\ell^2\log t_{\ell+1}\le N\kappa(\hat\mu_\ell)$, which is the paper's
      claim also when $\kappa(\hat\mu_\ell)=0$ (the paper's quotient is then $+\infty$). In
      `lem:highC`, $D=\mathcal K_{\inf}(\tilde\nu_c(t_{i-1}),r')$ is a statistic of HY, so it is
      `HY.pseudoKinf` (decision 3), and the water level $\Lambda_i$ is written as in
      `water_level_lift`.
    - **Quantifiers.** In `lem:highC` the batch $i$, the levels $v$, $r'$, the bound $\bar N$ and
      the arm $c$ are quantified in the conclusion, after the run (as `ℓ` and `v` in
      `low_batches_mass`): the hypotheses of the statement are the setting and the run.
    - **Witnesses.** For $x>1$ (`run_xsup_satisfiable`): the grid $\mathsf D_2$ ($x=2$), $w_0=1$,
      $\beta=2$, $\omega_\ell=1$, the default $\vartheta$ and $\gamma$ (tending to $0$ on every
      grid: `Grid.tendsto_hyTheta`, `Grid.tendsto_hyGamma`), the example instance with $\Delta=\frac15$
      and tilts of `lem:theta`, a rank `lA` with the property of $\ell_A$ (`exists_rankA`: (R1)–(R3)
      hold from some rank on for the default $\vartheta$, $\gamma$ and every $\eta_g>0$; $\eta_g>0$
      by `etaG_pos`), the batch $\ell=$ `lA` and a run of HY (`exists_hy_run`). For `lem:highC`:
      `hy_x_one_setting_satisfiable`.

17. **The events on the stacks when $x>1$** (statements pull request, 2026-12-08): the events of
    `def:evA` and the lemmas that read them along a run, `lem:leaderA`, `lem:countsA`,
    `lem:goodA`, `lem:decompA`.
    - **Stacks.** The paper realizes the rewards with stacks (`def:stacks`, `lem:stacks`(i)) and,
      in the proofs of the upper bound, "fixes an outcome of the stacks with all rewards in
      $[0,1]$ and works with the run of HY on it". An outcome is `X : α → ℕ → ℝ` with values in
      $[0,1]$, `X c k` the reward of the $(k+1)$-th pull of $c$ (indices from $0$). A run of HY on
      it is a run as in decision 13 whose reward at the round $n$ is the next value of the stack
      of the pulled arm, `Y n ω = X (A n ω) (pullCount A (A n ω) n ω)`. The four lemmas are
      deterministic ("on the event …" means: for every outcome in the event), so they are frozen
      for every outcome and every run on it; the events are sets of outcomes, and "on $E$" is an
      implication `X ∈ E → …` in the conclusion. The instance enters only through the events and
      the constants: the stacks need not be drawn from it.
    - **Events** (`Incognita.BatchedBandits.EvA`, module `Incognita.BatchedBandits.StackEvents`).
      $\hat m_{c,n}=(\sum_{i<n}X_{c,i})/n$; $\hat\nu_{c,n}=n^{-1}\sum_{i<n}\delta_{X_{c,i}}$ written
      as in the other frozen statements; $\mathcal K_{\inf}$ is the primal `dInf unitLaws`
      (decision 11): along a run, HY's dual `HY.pseudoKinf` with $w_0=0$ equals it for rewards in
      $[0,1]$ (`dInf_unitLaws_eq_iSup_dual`, `HY.pseudoKinf_eq_iSup_real`). The thresholds are
      parameters: `accurate ν ε U` ($\mathcal A$, counts $n\ge1$ with $n\ge U/2$),
      `rejectedOpt a r z U` ($\mathcal V$ for $a=a^\star$, $r=\mathbf m_2+\varepsilon$),
      `climbs ν m ε z U` ($\Pi$, the arms of mean $<m$), `lowDiv a μ D u` ($\mathcal L$, written
      `dInf < ofReal D`), `highDiv a μ K u` ($\mathcal U$, `K = dInf (ν a) (m⋆+ε) + ofReal ε`), and
      `good`, `fail` ($\mathcal G_\ell$, $\mathcal F_\ell$ as the intersections and unions of
      `def:evA`). The statements give the thresholds their values: $U_k$ = `g.netSize β k`,
      $z_k=\bar h_{k-1}-w_0\kappa(\mathbf m^\star+\bar\varepsilon)$ (a sequence `z` with its
      defining equation), $u_\ell(\varepsilon)=\log t_{\ell-2}/\kappa(\mathbf m^\star+\varepsilon)$
      written out, $D_\varepsilon$ a variable or function with its defining equation, $\mathbf
      m_2=\mathbf m^\star-\Delta$.
    - **Ranks.** $\ell\ge\ell_A$ as in decision 16. $\ell\ge\ell_1(\varepsilon,\varepsilon')$ is
      unfolded: for every `l1 ≥ lA + 3` from which (T1)–(T4) hold (written out as in
      `ranks_xsup`) and every $\ell\ge$ `l1` (`counts_xsup`, `good_batch_xsup`), or, inside the
      items of `decomposition_xsup`, "some such `l1` is $\le\ell$"; both are equivalent to the
      paper's, $\ell_1$ being the least such `l1` for `lA` $=\ell_A$.
    - **`lem:decompA`.** $\mathbf 1(E)$ is `Set.indicator E (fun _ ↦ c) X`; $Y_j=\max_{i_0\le
      i\le j}2U_{i+1}\mathbf 1(\mathcal G_i(\varepsilon_i)^c)$ is any upper bound `Yb` of these
      terms, as $\bar M$ is any bound of the plans (equivalent: the conclusion is monotone in
      them, and the maximum is a bound); $\varepsilon'$ is a hypothesis, the other quantities of
      each item are quantified in it.
    - **Witness** (`Incognita.P000.stacks_xsup_satisfiable`, one for the four statements, with
      aliases): the Dirac instance $(\delta_{7/10},\delta_{1/2})$ (arm `true` optimal,
      $\Delta=\frac15$) on the grid $\mathsf D_2$ with the setting of `run_xsup_satisfiable`; the
      constant stacks $X_{c,k}=\mathbf m_c$, whose empirical laws are the laws of the arms, so
      they lie in $\mathcal G_\ell(\varepsilon)$ (`const_mem_good`); $\varepsilon=
      \min(\bar\varepsilon,d_a/(16c^\star))$, so $D_\varepsilon\ge\frac78d_a>0$ and the margin
      $\omega=1$ suffices (`dInf_shift_bounds_of_gap_pos`); $\varepsilon'=\bar\varepsilon$; a
      rank `l1` from which (T1)–(T4) hold (the lemmas of `lem:ranksA`, Step 4), the batch
      $\ell=$ `l1`; and a run of HY against the environment that answers $\mathbf m_c$ to the arm
      $c$ (`Environment.ofSeq`), whose rewards are read on the stacks. A Bernoulli instance would
      not do: the empirical laws of $0/1$ stacks are not the laws of the arms, and the events
      $\mathcal L^c$, $\mathcal U^c$ compare their divergences.

18. **Probabilities of the events on the stacks when $x>1$** (statements pull request,
    2026-12-08): `lem:probasA`, `lem:sumsA`, `lem:tailA`, the lemmas of the appendix $x>1$ that
    bound the probabilities of the events of `def:evA`.
    - **Random stacks.** Definition `def:stacks`: "the variables $X_{c,k}$ are independent with
      $X_{c,k}\sim\nu_c$". The stacks are random variables `X : α → ℕ → Ω → ℝ` on a probability
      space `(Ω, P)` that is a parameter of the statement (as the i.i.d. sequences of decision 11),
      indexed from $0$ (`X c k` is the paper's $X_{c,k+1}$), with
      `iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P` (the whole family is independent, as the paper
      says; the proofs only need the independence along each stack) and `HasLaw (X c k) (ν c) P`.
      Their values lie in $[0,1]$ almost surely ($\nu\in\mathcal P$), which is all the paper's
      probabilities use. An event $E$ of `def:evA`, a set of outcomes `α → ℕ → ℝ` (decision 17),
      has the probability `P {ω | (fun c j ↦ X c j ω) ∈ E}` in `ℝ≥0∞` (for a set that would not be
      measurable this is the outer measure, so the bound is not weakened), and the bounds are
      `ENNReal.ofReal` of the paper's.
    - **Setting and rank.** The standing assumptions of the appendix read by the rank $\ell_A$
      ((R1)–(R3): $x_\ell\to x>1$, $\vartheta$, $\gamma$ in their ranges and tending to $0$,
      $w_0\ge0$, $\beta\ge2$) are hypotheses; the margins $\omega_\ell$ are read neither by the
      events nor by $\ell_A$, and are not assumed (decision 15). "$\ell\ge\ell_A$" is unfolded as in
      decision 16. In `lem:probasA` only (b) reads $\ell_A$, so the rank `lA` and its property are
      quantified inside (b); (a) and (c) hold for every $\ell\ge3$, as the paper says.
      `lem:sumsA` and `lem:tailA` take `lA` with its property as hypotheses.
    - **Constants.** $\bar\varepsilon$, $\eta_g$ with the tilts as in decision 15, $C_\eta$ a
      variable with its defining equation (as in `constants_xsup`); in `lem:probasA`,
      $R_\varepsilon$, $\rho_\varepsilon$, $n_\varepsilon$ are variables with their defining
      equations ($n_\varepsilon$ a natural number, `Nat.ceil` of a positive number) and
      $c_A(\varepsilon)$, $C_{LU}(\varepsilon)$ are written out. $S_\varepsilon$ (`lem:sumsA`) and
      $C_{\mathrm T}$ (`lem:tailA`) are real suprema (`iSup` over `Set.Ici 0`, resp. `Set.Ici 1`),
      and the paper's claims "$S_\varepsilon<\infty$", "$C_{\mathrm T}<\infty$" are `BddAbove` of
      the values (a real supremum of an unbounded family would be a junk value). In `lem:tailA`
      the accuracy $\varepsilon_-$, the constants $w$, $C_{\mathrm{AM}}$, $C_{\mathrm g}$, $C_R$,
      $C_\rho$, $a_{\mathrm T}$, $b_{\mathrm T}$, $C_{\mathrm T}$ and the functions $T_A$,
      $\bar T_A$ (on `ℝ`) are quantified in the conclusion with their defining equations.
    - **Series.** The series of nonnegative terms (in `ℝ≥0∞`) of `lem:sumsA` are bounded through
      their partial sums over `Finset.Ico lA L`, for every `L` (decision 11); $B_{i+1}$ is the
      natural number `g.t (i + 1) - g.t i`, $U_k$ is `g.netSize β k`, and $\sigma_p(\theta)$ is
      written out. In (a) the accuracies are a sequence `εs` with values in $(0,\bar\varepsilon]$
      (the paper's parenthesis).
    - **Witness** (`Incognita.P000.stacks_prob_xsup_satisfiable` in
      `Incognita/P000/WitnessesStacks.lean`, one for the three statements, with aliases): the
      setting of `run_xsup_satisfiable` (the grid $\mathsf D_2$, $w_0=1$, $\beta=2$, the default
      $\vartheta$, $\gamma$, the Bernoulli example instance with $\Delta=\frac15$, tilts of
      `lem:theta`, a rank `lA`), the accuracy $\varepsilon=\bar\varepsilon>0$, and the stacks
      `fun c k ω ↦ ω (c, k)` under `Measure.infinitePi (fun p ↦ ν p.1)` on `α × ℕ → ℝ`
      (`iid_stacks`: independent, `X c k ∼ ν c`). The other quantities are given by their defining
      equations.

19. **The reward stacks, `lem:stacks`** (statements pull request, 2026-12-08). The lemma is the
    paper's licence to compute on stacks; it is frozen in two statements.
    - **(i), (iii): a realization** (`stacks_realization`). "We may assume that the bandit is built
      from the stacks" and "every batched learner can be realized on the stacks and on an
      independent internal randomization $U$ … so that" are existence claims: for every grid,
      every batched learner (Definition `def:learner`: the paper's learners are batched, so (i) is
      stated for them too) and every $\nu\in\mathcal P$, there are a probability space
      (`Ω : Type`), independent uniform variables `U n` on `unitInterval` (law `volume`), stacks
      `X c k` (independent as a family indexed by `α × ℕ`, `X c k ∼ ν c`, values in $[0,1]$),
      independent of `U`, and actions `A n`, such that the reward of the round $n$ is
      `X (A n) (pullCount A (A n) n)` (the $k$-th pull of $c$ receives $X_{c,k}$, indices from
      $0$) and the process $n\mapsto(A_n,R_n)$ has the law of `(IT.action n, IT.feedback n)` under
      `trajMeasure alg (Environment.bandit ν)` (hence the counts have the law of the original
      run). The paper's "$U$ uniform on $[0,1]^{\mathbb N}$" is the i.i.d. uniform sequence.
    - **(iii) in Lean.** "The actions up to round $t_{\ell+1}$ are a measurable function of $U$, of
      the stacks of the arms $c\ne a$ and of $X_{a,1},\dots,X_{a,N_a(t_\ell)}$" passes the variable
      number of values of $a$ as the stacks *masked* from the index $N_a(t_\ell)$ on (the values of
      $a$ of index $\ge N_a(t_\ell)$ replaced by $0$): a measurable `F` of `U` and of the masked
      stacks gives `A n` for every $n<t_{\ell+1}$ (the paper's rounds $1,\dots,t_{\ell+1}$). "The
      event $\{N_a(t_\ell)=n\}$ only depends on $U$, the stacks of $c\ne a$ and $X_{a,1},\dots,
      X_{a,n}$" is: it is the preimage of a measurable set by `U` and the stacks masked from the
      index $n$ on. Both are what the change of measure of `sec:app-lower` uses.
    - **Why not LML's array model.** LML's `Bandits.arrayMeasure` realizes (i) (its
      `isAlgEnvSeq_arrayMeasure`, `reward_eq`), but its action is `algFunction alg n (hist …)
      (ω.1 n)`, a measurable choice whose image law is the policy: for a batched learner it need
      not ignore, pointwise, the rewards that the policy ignores, so it need not satisfy (iii). The
      statement therefore keeps the paper's existential form; a proof can take the action as a
      measurable function of the policy's value (a law on the finite set of arms) and of `U n`.
    - **(ii): the runs of HY** (`stacks_hy_run`). Deterministic, as decisions 13 and 17: an outcome
      `X : α → ℕ → ℝ` of the stacks with values in $[0,1]$ and runs of HY on it (rewards read on
      the stacks). "The run of HY is a deterministic function of the stacks" is: two runs of HY with
      the same parameters on the same outcome have the same actions. "At every end $t_\ell$,
      $\hat\nu_c(t_\ell)=\hat\nu_{c,N_c(t_\ell)}$ and $\hat m_c(t_\ell)=\hat m_{c,N_c(t_\ell)}$ are
      the statistics of the rewards of $c$ observed up to $t_\ell$" is the equality of
      `N⁻¹ • ∑_(n < t_ℓ, A n = c) δ_(Y n)` with `N⁻¹ • ∑_(k < N) δ_(X c k)` and of the two means,
      `N = pullCount A c (g.t ℓ)`. The parameters of HY are in the ranges of `def:hy`, as in
      decision 13.
    - **Witnesses** (`Incognita/P000/WitnessesStacks.lean`): `stacks_realization_satisfiable`, the
      grid $\mathsf S_2$, KL-UCB (batched on it) and the example instance;
      `stacks_hy_run_satisfiable`, the parameters of `stacks_xsup_satisfiable` on $\mathsf D_2$,
      the constant stacks $X_{c,k}=\mathbf m_c$ of the Dirac instance and, twice, a run of HY
      reading them.

20. **The run lemmas on the stacks when $x=1$** (statements pull request, 2026-12-09): the events
    of `def:evC` and the lemmas of the appendix $x=1$ that read them along a run, `lem:goodhigh`,
    `lem:fewC`, `lem:logcountC`, `lem:optW`. They are deterministic ("outside $\mathcal D_j$", "on
    $\mathcal D_j^c\cap(\mathcal V^\star_j)^c$"), so, as in decision 17, they are frozen for every
    outcome `X : α → ℕ → ℝ` of the stacks with values in $[0,1]$ and every run of HY whose rewards
    are read on it (`Y n ω = X (A n ω) (pullCount A (A n ω) n ω)`), the events being sets of
    outcomes and "on $E$" an implication.
    - **Events** (`Incognita.BatchedBandits.EvC`, module
      `Incognita.BatchedBandits.StackEventsXOne`). $\mathcal D_j=\{\exists c,\exists n\ge u_j:
      |\hat m_{c,n}-\mathbf m_c|>\varepsilon\}$ is the complement of the existing
      `EvA.accurate ν ε (2 u_j)` (counts $n\ge1$ with $2u_j\le2n$; the paper's $\hat m_{c,n}$ is
      defined for $n\ge1$, and $u_j\ge1$ anyway by `lem:constC`(a)), so no new definition.
      $\mathcal V^\star_j$ and $\mathcal V^a_j$ have a closed count bound $n\le u_j$ and, for
      $\mathcal V^a_j$, one arm: they are not `EvA.rejectedOpt` ($n<U/2$) nor `EvA.climbs` (a union
      over the arms of mean $<\mathbf m^\star$), hence the new `EvC.optExplored a r z u` and
      `EvC.exploredClimbs a m ε z u`, with $\mathcal K_{\inf}$ the primal `dInf unitLaws` of the
      empirical law of the first $n$ stack values (decision 17). The new events state the paper's
      events as printed; their relation to the old ones goes through a floor and is proved:
      `EvC.optExplored_eq_rejectedOpt` (`optExplored a r z u = EvA.rejectedOpt a r z
      (2(⌊u⌋₊+1))`) and `EvC.climbs_eq_iUnion_exploredClimbs` (`EvA.climbs ν m ε z (2(⌊u⌋₊+1))`
      is the union of `exploredClimbs c m ε z u` over the arms $c$ with $\mathbf m_c<m$), with the
      inclusion `EvC.exploredClimbs_subset_climbs`. The statements give the thresholds
      their values: $r=\mathbf m_2+\varepsilon$ with $\mathbf m_2=\mathbf m^\star-\Delta$,
      $z=(1-4\delta)\log t_j$, $u_j=(1+\eta_0)\log t_j/(2\varepsilon^2)$ written out. The classes
      $\mathcal U_j$, $\mathcal G_j$, $\mathcal C_j$, $\mathcal O_j$ read HY's statistics at
      $t_{j-1}$ (the pseudo-mean $\tilde m^\star_{j-1}$ of the leader), so they are conditions on
      the run written inline (`lem:fewC` uses $\mathcal U_j$ only); $\hat m_a(t_{j-1})$ is the mean
      of the first $N_a(t_{j-1})$ stack values of $a$, as in `leader_xsup`.
    - **Constants** as in `constants_xone` (decision 15: every tilt of `lem:theta`(i) for
      $\nu_a$, the constants by their defining equations); $M_\varepsilon$ is a natural number `Me`
      with $(\texttt{Me}:\mathbb Z)=\max(1,\lceil\cdot\rceil)$.
    - **The rank $\ell_0(\varepsilon)=\max(\ell_0',\ell_{1,0},\ell_y,\ell_W)$** (`def:ranksC`) is
      unfolded into its four conditions, each equivalent to the paper's:
      $j\ge\ell_0'(\varepsilon)$ is the condition of `lem:constC`(a) on $\log t_j$ (the first rank
      where it holds; it holds from there on, $t$ being increasing); $j\ge\ell_y(\varepsilon)$ is
      $(1+\omega_{j'-1})x_{j'-1}^2\le1+\varepsilon$ for every $j'\ge j$ ($j\ge2$ follows from
      $j\ge\ell_W\ge2$); $j\ge\ell_W$ is written for every `lW` $\ge2$ from which the three
      conditions of `def:water` hold, as in `low_batches_mass`; $j\ge\ell_{1,0}(\varepsilon)$ is
      written for every rank `l10` with the property that `lem:levelC` gives for $g=\delta$ and
      $m'=M_\varepsilon+K+2$, in the form of `many_high_batches` (uniform in $w_0'\ge0$, in the
      margins of the setting and in the runs of HY on the sample space $\Omega$ of the run), and
      `l10` $\le j$.
    - **Sets.** In `lem:goodhigh`, $S_{\rm hi,j}$ (the $(\delta,j)$-high batches of
      $\{2,\dots,j-1\}$, `def:high`, with the water level of `water_level_lift`) and $S_{\rm go,j}$
      are the finite sets `Shi`, `Sgo` with their defining equations.
    - **`lem:optW`.** Its four conditions on $U_{j-1}$ are hypotheses, $t_{j-1}\ge KU_{j-1}$
      included: the paper lists it in the lemma although its proof does not use it (it serves
      `lem:amb`), and a frozen statement keeps every hypothesis of the paper. $\mathcal W_{j-1}$,
      the reference and the test level are written as in `leader_xsup`, at $t_{j-1}$ with the net
      size $U_{j-1}$.
    - **Witness** (`Incognita.P000.stacks_xone_satisfiable` in `Incognita/P000/WitnessesXOne.lean`,
      one for the four statements, with aliases): the setting of `hy_x_one_setting_satisfiable`
      (the grid $\mathsf S_2$, $w_0=1$, $\beta=2$, the default margins, $\vartheta$, $\gamma$); the
      Dirac instance $(\delta_{7/10},\delta_{1/2})$ of `stacks_xsup_satisfiable` ($a^\star=$
      `true`, $a=$ `false`, $\Delta=\frac15$) with its constant stacks $X_{c,k}=\mathbf m_c$ and a
      run of HY reading them; a tilt of `lem:theta` for $\nu_a$, $\varepsilon=\varepsilon_0>0$
      (with $\eta_0>0$, $0<\delta<\frac1{12}$ from the proved `constants_xone`(d)); `lW` from
      `exists_water_rank`; `l10` from the proved `many_high_batches`; and a batch $j$ beyond both
      where `lem:constC`(a) holds ($\log t_j\to\infty$), where $(1+\omega_{j'-1})x_{j'-1}^2\le1+
      \varepsilon$ for $j'\ge j$ ($\omega\to0$, $x\to1$) and where the four conditions of
      `lem:optW` hold (`Grid.eventually_netSize_bounds`).

21. **The pulls of $a$, the control lemmas and the tail of $\mathsf{KC}$ when $x=1$** (statements
    pull request, 2026-12-09): `lem:pullsC`, `lem:controlC`, `lem:KCtail`. No new definition:
    every event is an event of `EvA` or `EvC` (decisions 17, 20) or a union of them.
    - **`lem:pullsC`** is deterministic ("assume that the outcome is in …"), so it is frozen as in
      decision 20, for every outcome `X` of the stacks with values in $[0,1]$ and every run of HY
      reading it, with the setting, the constants and the rank $\ell_0(\varepsilon)$ of
      `opt_well_sampled_xone` and its four conditions on $U_{j-1}$ ("$j$ satisfies the
      assumptions of `lem:optW`"). $D=\mathcal K_{\inf}(\hat\nu_a(t_{j-1}),\mathbf m^\star-2
      \varepsilon)$ is the primal `dInf unitLaws` of the empirical law of the first $N_a(t_{j-1})$
      stack values of $a$ (`lem:stacks`(ii)), in `ℝ≥0∞`; the classes $\mathcal G_j$, $\mathcal O_j$
      are written inline (the leader's pseudo-mean at least $\mathbf m^\star-2\varepsilon$, and
      $D>D'_\varepsilon$, or $D\le D'_\varepsilon$ with $\hat m_a(t_{j-1})<\mathbf
      m^\star-3\varepsilon$), $D'_\varepsilon$ a variable with its defining equation, compared
      through `ofReal` ($D'_\varepsilon\ge d_a/2>0$, `lem:constC`(b)). "Activated" is
      `g.imedEnd g.hyTheta (j - 1) < g.t j` (`def:hy-vocab`: batch $j$ is activated when
      $j-1\in\mathfrak A$); "rejected at $t_{j-1}$" is written as in `good_batch_xsup`, with the
      threshold $h_{j-1}$ a variable `thr` with its defining equation at the index $j-1$ (as in
      `batch_structure_xsup`); "ambiguous" is its negation ($a$ is not the leader by (i)). In (ii)
      the division is by `D.toReal` ($\varepsilon^2/8\le D<\infty$). The paper's sentence "if
      moreover the outcome is in $\mathcal G_j$, then $D>D'_\varepsilon$" restates the definition
      of $\mathcal G_j$; it is kept as an implication. $\bar y=\sup_\ell x_\ell^2$ is a real
      supremum (bounded, $x_\ell\to1$) with its defining equation.
    - **`lem:controlC`** bounds probabilities on the stacks: independent random variables on a
      probability space, as in decision 18, the events those of decision 20 at $j$. The rank
      $\ell_0(\varepsilon)$ is unfolded as in decision 20; its part $\ell_{1,0}(\varepsilon)$
      quantifies over the runs of HY (`lem:levelC`), and, the lemma having no run, these are the
      runs on LML's space of trajectories `ℕ → Unit × α × ℝ` (the property reads each run at one
      point, so any nonempty sample space gives the same runs; an empty one would make it
      vacuous). (d), the expectation $\mathbb E[C_\varepsilon\sum_{n\le t_L}n\mathbf
      1(\mathcal K_{\inf}(\hat\nu_{a,n},\mathbf m^\star-2\varepsilon)\le D'_\varepsilon)]$, is
      written by linearity as $C_\varepsilon\sum_{n=1}^{t_L}n\,\mathbb P(\cdot)$ in `ℝ≥0∞`, with
      the outer measure of the events (no measurability is assumed, and the bound is not
      weakened). $C_0$, $C_\varepsilon$, $R_\varepsilon$, $r_\varepsilon$, $\bar y$ are variables
      with their defining equations.
    - **The rank $\ell_4(\varepsilon)$** (`def:amb`: the smallest $\ell\ge\ell_0(\varepsilon)+1$ such
      that every $\ell'\ge\ell$ satisfies (a)–(f)) is unfolded, as the ranks of decisions 16 and
      20, for every `l4` with its property and every $\ell\ge$ `l4`: `l4 - 1` satisfies the four
      conditions of $\ell_0(\varepsilon)$ (`hl4₀`; they then hold at every later batch, so the part
      "$j\ge\ell_0(\varepsilon)$" of (a) is implied), and (a)–(f) are written out at every
      $\ell'\ge$ `l4` (`hl4`): (a) the four conditions of `lem:optW` on $U_{j-1}$ for
      $j\in\{\ell',\ell'+1\}$; (b) $\bar y\log t_{\ell'}\le(U_{\ell'}/2)(\varepsilon^2/8)$;
      (c) $n_{\ell'}\ge e$ and $16\bar y/(\gamma_{\ell'}\varepsilon^2)\le n_{\ell'}/\log n_{\ell'}$;
      (d) the three inequalities with $\zeta_\ell=\gamma_\ell d_a(1-\mathbf m^\star)/64$ and
      $\zeta'_\ell=\gamma_\ell d_a/32$ written out; (e) as printed; (f) `AntitoneOn π
      (Set.Ici (log t_ℓ'))`. $n_\ell=\lceil(1-\delta)\log t_\ell/(\kappa(\mathbf m^\star+
      \varepsilon)+1)\rceil$ is a function `n : ℕ → ℕ` with its defining equation (`Nat.ceil`).
      The statement for every such `l4` is the paper's for the least one, $\ell_4(\varepsilon)$.
    - **`lem:KCtail`.** $\mathsf{KC}_\ell=\{\forall n\ge n_\ell:|\mathcal K_{\inf}(\hat\nu_{a,n},
      \mathbf m^\star)-d_a|\le\zeta'_\ell\}$; its complement is `EvA.lowDiv a m⋆ (d_a - ζ'_ℓ) n_ℓ ∪
      EvA.highDiv a m⋆ (ofReal (d_a + ζ'_ℓ)) n_ℓ` (the paper's $\mathcal K_{\inf}$ of a law on
      $[0,1]$ is finite and $d_a-\zeta'_\ell>0$, so the comparisons in `ℝ≥0∞` are the paper's), so
      no new definition; `lem:amb` will name $\mathsf{KC}_\ell$, $\mathsf{Acc}_\ell$ and
      $E^{\mathrm{amb}}_\ell(\varepsilon)$ when it is frozen. The constants $a_{\mathrm{dv}}$,
      $A_{\mathrm{dv}}$, $c_{\mathrm{dv}}$, $C_{\mathrm{dv}}$, $c_u$ are variables with their
      defining equations and $\bar p_{\mathrm{dv}}(\log t_\ell)$ is written out.
    - **Witnesses** (`Incognita/P000/WitnessesProbXOne.lean`): `pulls_xone_satisfiable` is
      `stacks_xone_satisfiable` (decision 20: its hypotheses are those of `opt_well_sampled_xone`,
      and `thr`, $\bar y$, $D'_\varepsilon$ are given by their defining equations);
      `stacks_prob_xone_satisfiable` (aliases `control_xone_satisfiable`,
      `divergence_tail_xone_satisfiable`) is the setting of `stacks_xone_satisfiable` (the grid
      $\mathsf S_2$, the Dirac instance, $\varepsilon=\varepsilon_0$), the stacks of `iid_stacks`,
      and a rank `l4` from which (a)–(f) hold, each for every large batch by the lemmas of
      `Incognita.BatchedBandits.HY.Ranks.XOne` (`Grid.eventually_netSize_bounds`,
      `Grid.eventually_mul_logEnd_le_netSize`, `Grid.eventually_log_le_hyGamma_mul`,
      `Grid.eventually_le_hyGamma_mul_logEnd`, `Grid.eventually_le_hyGamma_mul_netSize`,
      `Grid.eventually_logEnd_le_four_mul`), $\gamma_\ell\to0$ and
      `mul_exp_neg_le_mul_exp_neg_of_le` (condition (f) from $\log t_{\ell'}\ge4/(1+\eta_0)$);
      `control_xone` is satisfied at the batch $j=$ `l4 - 1`.

22. **The consistency test and the decomposition when $x=1$** (statements pull request,
    2026-12-10): `lem:amb` (two statements) and `lem:decompC`. No new definition: every event is an
    event of `EvA` or `EvC` (decisions 17, 20, 21) or a union of them.
    - **$E^{\mathrm{amb}}_\ell(\varepsilon)$** (`def:amb`) is the function `Eamb : ℕ → Set (α → ℕ →
      ℝ)` with its defining equation, the union of the eight events of the definition:
      $\mathcal D_j$, $\mathcal V^\star_j$, $\mathcal V^a_j$ at $j=\ell,\ell+1$ as in `control_xone`
      (decision 21); $\mathsf{Acc}_\ell^c$ as the complement of `EvA.accurate ν ζ_ℓ U_(ℓ-1)`
      ($\zeta_\ell=\gamma_\ell d_a(1-\mathbf m^\star)/64$; every count $n\ge1$ with $U_{\ell-1}\le2n$,
      the paper's $\hat m_{c,n}$ being defined for $n\ge1$); $\mathsf{KC}_\ell^c$ as in
      `divergence_tail_xone`. The same defining equation is written in the three statements, so
      that `prove` can identify the events of `lem:amb` and of `lem:decompC`.
    - **Two statements for `lem:amb`.** Its first sentence is deterministic ("on
      $E^{\mathrm{amb}}_\ell(\varepsilon)^c$"), its second ("Moreover, $C_4(\varepsilon)<\infty$")
      is a probability: the first is frozen, as in decision 20, for every outcome `X` of the stacks
      with values in $[0,1]$ and every run of HY reading it (`consistency_test_xone`, the rank
      `l10` for the runs on the sample space of the run, as in `pulls_xone`), the second on
      independent random stacks, as in decision 18 (`consistency_test_sum_xone`, `l10` for the runs
      on LML's space of trajectories, as in `divergence_tail_xone`). In the first, $\hat c_\ell$,
      $r_\ell$, $\hat K_\ell$ and "rejected at $t_\ell$" are HY's statistics on the history before
      $t_\ell$ with the net size $U_\ell$, written as in `pulls_xone` at the index $\ell$ (the
      threshold $h_\ell$ is `thr` with its defining equation, as in `batch_structure_xsup`).
    - **The rank $\ell_4(\varepsilon)$** is unfolded as in decision 21 (every `l4` with its
      property, `hl4₀`, `hl4`). For the first statement of `lem:amb` and for `lem:decompC`, the
      claim for every such `l4` is the paper's for the least one. For $C_4(\varepsilon)<\infty$,
      the series from $\ell_4(\varepsilon)$ and from a larger `l4` differ by finitely many terms,
      each finite ($c_\ell<\infty$, probabilities at most $1$), so the finiteness does not depend on
      the first index.
    - **$C_4(\varepsilon)$** is the `tsum` in `ℝ≥0∞` over the subtype
      $\{\ell : 1\le\ell,\ s_\ell<t_{\ell+1},\ \ell\ge$ `l4`$\}$ ($\mathrm{Act}$ as in
      `activated_sparse`) of `ofReal c_ℓ` times the probability of the set of outcomes
      `Eamb ℓ`; "$<\infty$" is `< ⊤`. $c_\ell=U_{\ell+1}+K+16\bar y\log t_\ell/\varepsilon^2$ is
      written out.
    - **`lem:decompC`** is deterministic: frozen for every outcome and every run reading it, with
      $\ell_5(\varepsilon)=$ `l4 + 1`, so $t_{\ell_5-1}$ is `g.t l4`, the "whole batches" sum is
      over `Finset.Icc (l4 + 1) L` with $B_j=t_j-t_{j-1}$ in `ℝ`, and the "nets" sum over
      $\ell\in$ `Finset.Ico l4 L` with $\ell\in\mathrm{Act}$. The indicators of events are
      `Set.indicator` at the outcome (as in `decomposition_xsup`); the class-$\mathcal O$ term
      $\mathbf 1(\mathcal K_{\inf}(\hat\nu_{a,m},\mathbf m^\star-2\varepsilon)\le D'_\varepsilon)$ is an
      `if` on the primal `dInf unitLaws` of the empirical law of the first $m$ stack values, against
      `ofReal D'_ε`, as in `control_xone`(d). $D'_\varepsilon$, $C_\varepsilon$, $C_1=2/d_a+4c^\star/
      d_a^2$ are variables with their defining equations.
    - **Witnesses** (`Incognita/P000/WitnessesAmbXOne.lean`): `stacks_amb_xone_satisfiable`
      (aliases `consistency_test_xone_satisfiable`, `decomposition_xone_satisfiable`) is the
      conjunction of `stacks_prob_xone_satisfiable` (the setting, the constants and a rank `l4`
      with the property of $\ell_4(\varepsilon)$, `l10` for the runs on LML's space of trajectories)
      with the constant stacks $X_{c,k}=\mathbf m_c$ of the Dirac instance and a run of HY on that
      space reading them (as in `stacks_xone_satisfiable`): the run does not depend on the
      accuracy nor on the ranks, so the two parts hold together; $\ell=$ `l4`, and `Eamb`, `thr`,
      $D'_\varepsilon$, $C_\varepsilon$, $C_1$ are given by their defining equations.
      `consistency_test_sum_xone_satisfiable` is `stacks_prob_xone_satisfiable` (the hypotheses of
      `divergence_tail_xone` and the defining equation of `Eamb`).

23. **The change of measure on the stack and the typical values** (statements pull request,
    2026-12-10): `lem:com` and `lem:typ`, frozen because every result of the paper is. No new
    definition: the objects of `def:stacks`, `lem:stacks`(iii) and `def:Q` are those of P003's
    prior games, reused.
    - **The realized learner.** The appendix fixes a batched learner, consistent on $\mathcal P$,
      "realized on the stacks and on an internal randomization $U$ as in `lem:stacks`(iii)". The
      point of the probability space is $\omega=(U,X)$ in
      `Incognita.TransferBandits.SourceSpace α = (ℕ → [0,1]) × (α → ℕ → ℝ)`, and the realized
      learner is a strategy `σ : Incognita.TransferBandits.PriorStrategy α` (P003's prior game: at
      the round $r$, 0-based, the arm `σ.act r (U, h)`, $h$ the pairs (arm, reward) of the rounds
      $<r$; the $(k+1)$-th pull of $c$ receives `X c k`; `PriorStrategy.state`, `counts`). The
      link with the learner `alg` (batched: `hb`; consistent: `hc`; kept although unused, as in
      decision 14) is `hσ`: the action of the round $r$ at the history $h$ is $f(U_r)$ for a map
      $f$ sending the uniform law to `alg.policy r h`. The paper's realization (proof of
      `lem:stacks`(iii): the inverse distribution function of the policy at a coordinate of $U$)
      satisfies it, and the statements hold for every such `σ`. The measurability properties
      that (iii) claims for the paper's realization are not assumed: `lem:com` and `lem:typ` do
      not need them, since every strategy reads, up to the round $t_\ell$, only the first
      $N_a(t_\ell)$ values of $a$ (`PriorStrategy.state_eq_of_eqOn_box`). The frozen
      `stacks_realization` (decision 19) is the existential form of `lem:stacks`(i), (iii) on an
      abstract space; no statement links the two forms.
    - **$\mathbb P_\rho$, $\mathbb P_\nu$, $\mathcal H_\ell$.** $\mathbb P_\rho$ is the law of $(U,X)$
      on the instance $\nu^\rho$: `sourceMeasure` (P003: $U$ uniform and independent of the stacks,
      independent values with $X_{c,k}\sim\nu_c$) of
      `Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρ)` (the form of P008's
      `exists_update`); $\mathbb P_\nu$ is `sourceMeasure ν`. The run is `σ` read on the point, so
      these are the laws of the runs. $\mathcal H_\ell$ is `σ.histSigma (g.t ℓ)`, the σ-algebra of
      $U$ and of the pairs of the rounds $<t_\ell$ (the paper's rounds $1,\dots,t_\ell$).
    - **$\mathbb Q^G_\ell$** (`def:Q`) is a variable `Q` with its defining equation `hQ`: the image
      of $\mathbb P_\nu\otimes G^{\otimes\mathbb N}$ (the law of $((U,X),Y)$) by the map that
      replaces the stack of $a$ by $(X_{a,0},\dots,X_{a,n_0-1},Y_0,Y_1,\dots)$ (0-based), with
      $n_0=N_a(t_{\ell-1})$ read on the run on $(U,X)$. It equals the count of the run on the
      tilted point, since the run up to $t_{\ell-1}$ reads only the first $n_0$ values of $a$ (the
      paper's "This is well defined"). The map is measurable (`Incognita.P000.measurable_tilt`),
      so `Measure.map` is the image measure.
    - **$\mathcal L_1^\rho$, $\mathcal L_2^\rho$** are variables `S₁ ρ`, `S₂ ρ` (functions of the
      point) with their defining equations: on the realized run the $(j+1)$-th reward of $a$ is
      the stack value `ω.2 a j`, so $\mathcal L_1^\rho=\sum_{j<n_0}\log\frac{d\nu_a}{d\rho}(\omega_{a,j})$
      and $\mathcal L_2^\rho=\sum_{n_0\le j<N_a(t_\ell)}\log\frac{dG}{d\rho}(\omega_{a,j})$, with the
      densities as in `boundary_tilts_mix` (`rnDeriv`, logarithm of the `toReal`). Both statements
      carry the same hypotheses `hσ`, `hQ`, `hS₁`, `hS₂`, so that `prove` can chain them.
    - **`lem:com`**: (i) for both $\rho$ and every $F$ measurable for `σ.histSigma (g.t ℓ)`,
      `∫⁻ ω in F, ofReal (exp (-(S₁ ρ ω + S₂ ρ ω))) ∂Q ≤ P_ρ F` (the expectation as a lower
      integral in `ℝ≥0∞`); (ii) $\mathbb Q(F)=\mathbb P_\nu(F)$ for $F\in\mathcal H_{\ell-1}$, which
      does not depend on $\rho$.
    - **`lem:typ`**: "$D_G$ as in `lem:tilts`(b)" is a constant `D` with the interval property of
      `boundary_tilts_mix` for both $\rho$ and both densities (`hD`, the existential of that
      statement), with `0 < D`: $p_T(b)$ divides by $D_G^2$, so $D_G>0$ is the paper's convention
      (any $D_G$ can be enlarged). $T_b^c$ is the set of points where some
      $\rho\in\{\rho^-,\rho^+\}$ violates one of the two inequalities (KL through `toReal`, finite
      here; $M$ the difference of the counts in `ℝ`); the bound is $\mathbb Q(T_b^c)\le$ `ofReal`
      $p_T(b)$ for every $b>0$, and "tends to $0$ as $b\to\infty$" is a second conjunct. "Does
      not depend on $\ell$" is the form of $p_T$.
    - **Witnesses** (`Incognita/P000/WitnessesTilt.lean`): `tilted_measure_satisfiable` (aliases
      `change_of_measure_stack_satisfiable`, `typical_values_satisfiable`): the grid
      $\mathsf G_2$ and HY with the default parameters, as for `two_batches_ahead`; its
      realization `hyGeoTwoStrategy` (HY is deterministic: the action ignores $U$, and the image
      of the uniform law is the Dirac mass of the policy); the example instance, its sub-optimal
      arm, `exampleTilt`, $s=\frac12$, $\ell=2$; $\mathbb Q$, $\mathcal L_1$, $\mathcal L_2$ by their
      defining equations; $D=\max(D_0,1)$ for the $D_0$ of the proved `boundary_tilts_mix`; and
      $\varepsilon_H=1$.

24. **The explicit remainder of `prop:fixedC` and `thm:lower`(i) on every grid** (statements pull
    request, 2026-12-23): the claims of the entries SC1 and SC2 of `statement-corrections.md`, two
    new statements; no frozen statement is replaced and no definition is added.
    - **`fixed_accuracy_explicit`** has the hypotheses of `consistency_test_sum_xone` (decision 22:
      the setting, $a^\star$, the tilt and the constants of `def:constC`, `Eamb`, independent
      stacks on a probability space, the ranks `lW`, `l10` for the runs on LML's space of
      trajectories, `l4`), so that `prove` can apply that statement, `control_xone` and, through
      `stacks_realization` and `stacks_hy_run`, `decomposition_xone` with the same constants.
      $C_1$, $C_\varepsilon$, $R_\varepsilon$, $\rho_\varepsilon$ (`r`), $C_\pi(\varepsilon)$ and
      $C_4(\varepsilon)$ are variables with their defining equations. The expectation is that of
      the run of `hyAlg` on $\nu$, as in `fixed_accuracy_upper`.
    - **The remainder** is written out in the bound: `g.t l4 + K + Cpi + Ce / r ^ 2 + C4.toReal`,
      with $t_{\ell_5(\varepsilon)-1}=$ `g.t l4`. "$R(\varepsilon)<\infty$" is the conjunct
      `C4 < ⊤` (the other terms are real), which also makes `C4.toReal` faithful.
    - **Choices.** The statement holds for every tilt of `lem:theta`(i) and all ranks with the
      properties of $\ell_W$, $\ell_{1,0}(\varepsilon)$, $\ell_4(\varepsilon)$, the remainder being
      built from the same choices; the least `l4` gives the paper's $\ell_4(\varepsilon)$. A larger
      `l4` increases $t_{\ell_5-1}$ and shortens the series: the paper's proof uses only the
      property, so it covers every `l4`.
    - **`lower_liminf_every_grid`** has the hypotheses of `one_batch_ahead` (none on the ratios)
      and the conclusion of `lower_liminf_of_tendsto_ratio_one`, which it contains.
    - **Witnesses**: `fixed_accuracy_explicit_satisfiable` is `stacks_prob_xone_satisfiable` (in
      `Incognita/P000/WitnessesAmbXOne.lean`; every added variable is given by its defining
      equation); `lower_liminf_every_grid_satisfiable` is `one_batch_ahead_satisfiable`, on
      $\mathsf S_2$ (a convergent grid: the library has no batched learner proved consistent on a
      grid whose ratios do not converge).

## Back-translations

Read from the Lean alone (notation: $\mathbb E[N_c(t)]$ is
`∫ ω, pullCount IT.action c t ω ∂(trajMeasure alg (Environment.bandit ν))`, $K_c$ is
`(dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal`, $\mathfrak R(t)=\sum_c \mathrm{gap}(c)\,
\mathbb E[N_c(t)]$, $C_x=x^2\sum_{c:\mathrm{gap}(c)>0}\mathrm{gap}(c)/K_c$; every statement has a
finite type of at least two arms with the discrete σ-algebra, a grid for that number of arms, a
Markov kernel $\nu$ in `unitBandits α`, and, for the lower bounds, an algorithm `alg` batched on
the grid and consistent at its batch ends on `unitBandits α`).

- **`one_batch_ahead`.** For every grid, every batched learner consistent on $\mathcal P$, every
  $\nu\in\mathcal P$ and every arm $a$ with positive gap: for every $c<1/K_a$, eventually in
  $\ell$, $c<\mathbb E[N_a(t_\ell)]/\log t_{\ell+1}$. *Differences with `lem:onebatch`:* none
  beyond the conventions (liminf written with $c<1/K_a$; $\mathcal K_{\inf}$ in primal form).
- **`lower_liminf_of_tendsto_ratio_one`.** On every grid whose ratios tend to 1, for every such
  learner, $\nu$ and $a$: for every $c<1/K_a$, eventually $c<\mathbb E[N_a(t_\ell)]/\log t_\ell$.
  *Differences with `thm:lower`(i):* none (its "on every grid" sentence is
  `lower_liminf_every_grid`).
- **`lower_liminf_every_grid`.** For every grid, with no condition on its ratios, every batched
  learner consistent on $\mathcal P$, every $\nu\in\mathcal P$ and every arm $a$ with positive gap:
  for every $c<1/K_a$, eventually in $\ell$, $c<\mathbb E[N_a(t_\ell)]/\log t_\ell$. *Differences
  with the sentence "this holds on every grid, convergent or not" of `thm:lower`(i):* none beyond
  the conventions.
- **`lower_limsup`.** For every $x\ge1$ and every grid whose ratios tend to $x$, every such learner,
  $\nu$, $a$: for every $c<x^2/K_a$, frequently $c<\mathbb E[N_a(t_\ell)]/\log t_\ell$, i.e.
  $\limsup\ge x^2/K_a$. *Differences:* it is `thm:main`(a) first claim verbatim; for `thm:lower`(ii)
  (first claim) it is the case $x>1$, and it adds the case $x=1$, which the paper also asserts in
  `thm:main`(a).
- **`lower_liminf`.** Same hypotheses, plus "$x=1$, or $\mathbb E[N_a(t_\ell)]=O(\log t_\ell)$":
  for every $c<x^2/K_a$, eventually $c<\mathbb E[N_a(t_\ell)]/\log t_\ell$. *Differences:*
  `thm:main`(a) second claim, "counts logarithmic" read for the arm $a$ (as in `thm:lower`(ii));
  it contains `thm:lower`(i) (for $x=1$) and `thm:lower`(ii) second claim (for $x>1$).
- **`lower_regret_liminf`.** For every $x\ge1$, every grid with ratios $\to x$, every such learner
  and $\nu$, if $x=1$ or every arm of positive gap has $\mathbb E[N_c(t_\ell)]=O(\log t_\ell)$:
  for every $c'<C_x$, eventually $c'<\mathfrak R(t_\ell)/\log t_\ell$. *Differences with
  `thm:lower`(iii):* "$x>1$ and logarithmic" replaced by the equivalent "logarithmic" (given
  $x\ge1$).
- **`lower_regret_limsup`.** For every $x\ge1$, every grid with ratios $\to x$, every such learner
  and $\nu$: for every $c'<C_x$, frequently $c'<\mathfrak R(t_\ell)/\log t_\ell$. *Differences
  with `thm:main` (regret):* none.
- **`hy_infoModel_zero`.** For every $w_0\ge0$, $\beta\ge2$, the family of algorithms
  `g ↦ hy w₀ β g` is in `InfoModel 0`: each is batched on its grid, and at a round of batch
  $\ell+1$ of two grids that agree on $t_1,\dots,t_\ell$ the two policies coincide. *Differences
  with `thm:main`(b):* the claim "HY is a learner of $\mathcal M_0$", for every $w_0\ge0$,
  $\beta\ge2$ (the defaults are $1$, $2$); "knows neither the grid nor the instance" is this
  property plus the fact that the definition of `hy` uses no instance.
- **`hy_isConsistent`.** For every grid with ratios $\to x\ge1$ and every $w_0\ge0$, $\beta\ge2$,
  `hy w₀ β g` is consistent at the batch ends of `g` on `unitBandits α`. *Differences with
  `thm:upper`:* none (general $w_0$, $\beta$ as its last sentence).
- **`hy_tendsto_count`.** Same, for $\nu\in\mathcal P$ and $a$ of positive gap:
  $\mathbb E[N_a(t_\ell)]/\log t_\ell\to x^2/K_a$ under `hy w₀ β g`. *Differences:* none.
- **`hy_tendsto_regret`.** Same, for $\nu\in\mathcal P$: $\mathfrak R(t_\ell)/\log t_\ell\to C_x$
  under `hy w₀ β g`. *Differences:* none (the theorem's arm $a$ is not used by this claim).

Tools lemmas (notation: $D(G,\mu)$ is `dInf unitLaws G μ`, an `ℝ≥0∞`; "a law on $[0,1]$" is a
measure in `unitLaws`; $\hat\nu_n(\omega)=n^{-1}\sum_{i<n}\delta_{Y_i(\omega)}$; $\kappa(\mu)=
\log\frac1{1-\mu}$; "i.i.d. of law $\nu$" is `iIndepFun Y P` with `HasLaw (Y i) ν P` for all $i$,
on a probability space).

- **`kinf_eq_iInf_klDiv`.** For a law $G$ on $[0,1]$ and $0\le\mu<1$:
  $\sup_{0\le\lambda<1/(1-\mu)}\mathrm{ofReal}(\mathbb E_G[\log(1-\lambda(X-\mu))])=
  \inf\{\mathrm{KL}(G,H): H \text{ law on }[0,1], \mathbb E_H[X]\ge\mu\}$. *Differences with
  `lem:primal`:* none (the real supremum is $\ge0$, so `ofReal` commutes with it).
- **`kinf_properties`.** For a law $G$ on $[0,1]$ of mean $p$: (i) $D(G,\mu)\le\kappa(\mu)$ for
  $\mu\in[0,1)$, and $\kappa$ is monotone on $[0,1)$; (ii) $\mu\le p\Rightarrow D(G,\mu)=0$;
  (iii) $D(G,\cdot)$ is monotone on $[0,1)$; (iv) $p\le q<\mu\Rightarrow D(G,\mu)\ge(\mu-q)^2/8$;
  (v) $0<\varepsilon\le\mu\Rightarrow D(G,\mu)\le D(G,\mu-\varepsilon)+\varepsilon/(1-\mu)$;
  (vi) for $\lambda\in[0,\frac1{1-\mu})$, $\varpi\in(0,1]$, $y\in[0,1]$:
  $\log\varpi+\log(1-\lambda(y-\mu))\le\log(1-\varpi\lambda(y-\mu))$. *Differences with
  `lem:kinf`:* $\mathcal K_{\inf}$ in primal form (equal by `lem:primal`); (v) moved to the
  other side in `ℝ≥0∞`.
- **`pseudo_observation`.** For a law $G$ on $[0,1]$ of mean $p$, an integer $N\ge1$, $w_0\ge0$
  and $\tilde G=\frac N{N+w_0}G+\frac{w_0}{N+w_0}\delta_0$: for $\mu\in[0,1)$,
  $D(G,\mu)\le D(\tilde G,\mu)$ and $N D(\tilde G,\mu)\le N D(G,\mu)+w_0\kappa(\mu)$;
  $p-\frac{w_0}{N+w_0}\le\frac{Np}{N+w_0}\le p$; and for $U>0$ with $U/2\le N$,
  $\frac{Np}{N+w_0}\ge p-2w_0/U$. *Differences with `lem:pseudo`:* the last claim is stated for
  the general $G$, $N$, $U$ (the paper's application is $G=\hat\nu_c(t_\ell)$, $N=N_c(t_\ell)$,
  $U=U_\ell$).
- **`hoeffding`.** For $Z$ i.i.d. of law $\nu$ on $[0,1]$ with mean $\mu_Z$ and
  $S_n=\sum_{i<n}Z_i$: for $n\ge1$, $y\ge0$, $P(S_n\ge n\mu_Z+y)$ and $P(S_n\le n\mu_Z-y)$ are
  $\le e^{-2y^2/n}$; for $\rho,u>0$, $P(\exists n\in\mathbb N, n\ge u, |S_n/n-\mu_Z|>\rho)\le
  2e^{-2\rho^2u}/(1-e^{-2\rho^2})$. *Differences with `lem:hoeffding`:* none.
- **`dual_grid`.** For $n\ge1$, $z\ge2$, $0\le r<1$, reals $y_0,\dots,y_{n-1}\in[0,1]$ with
  empirical law $\widehat G$, $\lambda^{(k)}=(1-\frac1{2n})^k/(1-r)$ and
  $k_n=\lceil2n\log\frac n{1-r}\rceil+1$: if $z\le nD(\widehat G,r)$ then some
  $k\in[1,k_n]$ has $\sum_{i<n}\log(1-\lambda^{(k)}(y_i-r))\ge z-2$; $\lambda^{(k)}\in
  [0,\frac1{1-r})$ for $k\ge1$; $k_n\le(4+2\kappa(r))n^2$. *Differences with `lem:grid`:* none.
- **`single_gain`.** For $Y$ i.i.d. of law $\nu$ on $[0,1]$ with mean $m$, $0\le r<m$, $\eta\ge0$,
  $2\eta r\le m-r$, $n\ge1$, $z\in\mathbb R$: $P(z\le nD(\hat\nu_n,r))\le k_ne^{2(1+2\eta)}
  e^{-(1+2\eta)z}$, and this bound is $\le(4+2\kappa(r))e^{2(1+2\eta)}n^2e^{-(1+2\eta)z}$.
  *Differences with `lem:single`:* none.
- **`pair_gain`.** For $Y$ i.i.d. of law $\nu$ on $[0,1]$, $0\le r<1$, $q$, $\theta\ge0$,
  $\eta\ge0$ with $e^{2\eta\kappa(r)}\mathbb E_\nu[e^{\theta(Y-q)}]\le1$ and
  $e^{2\eta\kappa(r)}\mathbb E_\nu[(1-Y)e^{\theta(Y-q)}]\le1-r$, $1\le n\le n'$, $z$:
  $P(z\le nD(\hat\nu_n,r), n'q\le\sum_{i<n'}Y_i)$ has the two bounds of `single_gain`.
  *Differences with `lem:pair`:* none.
- **`exists_good_tilt`.** For a law $\nu$ on $[0,1]$ of mean $m<m_\star<1$: some $\theta>0$ has
  $\Phi^\star=\mathbb E_\nu[e^{\theta(Y-m_\star)}]<1$ and
  $\Psi^\star=\mathbb E_\nu[(1-Y)e^{\theta(Y-m_\star)}]<1-m_\star$; and for every such $\theta$,
  with $c_\theta,\varepsilon_\theta$ given by the paper's formulas, $c_\theta>0$,
  $\varepsilon_\theta>0$ and every $\varepsilon\in(0,\varepsilon_\theta]$ has
  $e^{c_\theta}\Phi_\nu(\theta,m_\star-3\varepsilon)\le1$ and
  $e^{c_\theta}\Psi_\nu(\theta,m_\star-3\varepsilon)\le1-(m_\star+\varepsilon)$.
  *Differences with `lem:theta`:* $m_\star$ is any real with $m<m_\star<1$ (the lemma uses
  nothing else of it).
- **`kinf_lower_deviation`.** For $Y$ i.i.d. of law $\nu$ on $[0,1]$, $0\le\mu<1$, $\varepsilon'>0$,
  $N\ge1$: $P(D(\hat\nu_N,\mu)+\varepsilon'\le D(\nu,\mu))\le e^{-\rho'N}$ with the paper's
  $R'$, $\rho'$. *Differences with `lem:lowerdev`:* none.
- **`kinf_upper_deviation`.** Same setting, $n\ge1$: $P(D(\nu,\mu)+\varepsilon'\le
  D(\hat\nu_n,\mu))\le n_ge^{-\rho'n}$ with the paper's $\varpi$, $n_g$. *Differences with
  `lem:upperdev`:* none.
- **`sums_grid`.** On every grid, with $B_\ell=t_\ell-t_{\ell-1}$, the partial sums over
  $2\le\ell<L$ of the three series of (i), (ii), (vi) are at most the paper's bounds, and
  $t_1^{-\theta}/\theta\le1/\theta$. *Differences with `lem:sums`(i), (ii), (vi):* the series
  through their partial sums (equivalent for nonnegative terms).
- **`sums_integral`.** For $f\ge0$ non-increasing on $[0,\infty)$:
  $\sum_{n\ge0}f(n)\le f(0)+\int_0^\infty f$ in $[0,\infty]$; for $c,p>0$:
  $\int_0^\infty e^{-cs^{1/p}}ds=\Gamma(p+1)c^{-p}$. *Differences with `lem:sums`(iii):* none.
- **`sums_counting`.** For integers $i_0\le j$, reals $\lambda$ nondecreasing on $[i_0-1,j]$ with
  $\lambda_{i_0-1}=0$, $\beta>0$, $g\ge0$ non-increasing on $[0,\infty)$:
  $\sum_{i=i_0}^j(\lceil\lambda_i\rceil-\lceil\lambda_{i-1}\rceil)g(\lambda_i^{1/\beta})\le
  \sum_{n\ge0}g(n^{1/\beta})$ in $[0,\infty]$; for $v$ nondecreasing on $[i_0-1,j]$ with
  $v_{i_0-1}=0$ and sets $E_i$: for every $\omega$ and $i\in[i_0,j]$,
  $v_i\mathbf 1_{E_i}(\omega)\le\sum_{k=i_0}^j(v_k-v_{k-1})\mathbf 1_{\bigcup_{i'=k}^jE_{i'}}(\omega)$.
  *Differences with `lem:sums`(iv), (v):* the maximum over $i$ written as a bound for each $i$.
- **`exists_seq_tendsto_zero`.** For a grid, $\bar\varepsilon>0$ and $f$ nonnegative on
  $(0,\bar\varepsilon]$: some sequence with $\varepsilon_L\in(0,\bar\varepsilon]$ for $L\ge1$ has
  $\varepsilon_L\to0$ and $f(\varepsilon_L)/\log t_L\to0$. *Differences with `lem:diag`:* none.
- **`distinct_counts`.** For any actions $A$, outcome $\omega$, arm $a$, grid and $L$, with
  $N_j=N_a(t_j)$: (i) if $N_1\ge1$, $g\ge0$ and $Q$ a property, $\sum_{j=2}^Lg(N_{j-1})
  \mathbf 1(Q(N_{j-1}),N_{j-1}<N_j)\le\sum_{n=1}^{t_L}g(n)\mathbf 1(Q(n))$; (ii) for a property
  $P$ and $M\ge0$ with $N_j\le M$ whenever $j\in[2,L]$, $P(j)$ and $N_{j-1}<N_j$:
  $\sum_{j=2}^L(N_j-N_{j-1})\mathbf 1(P(j))\le M$. *Differences with `lem:distinct`:* none
  since version 5 of the paper, whose (ii) assumes $M_x\ge0$ (erratum E1); against versions 1–4,
  the hypothesis $M\ge0$ in (ii).
- **`chain`.** For $Y\ge0$, $\delta'<1$, $D_{\max}>0$, $w$ nondecreasing on $\mathbb Z$, a
  nonempty finite $S\subset\mathbb Z$ with $0<D_j\le D_{\max}$ and $Y\le w_{j+1}D_j$ on $S$:
  some $j\in S$ has $(1-\delta')Y\le w_jD_j$, or every $j'\ge\max S$ has
  $(1-\delta')^{-(|S|-1)}Y/D_{\max}\le w_{j'+1}$. *Differences with `lem:chain`:* none.
- **`activated_sparse`.** For every grid $g$ (any number of arms), with
  $\vartheta_\ell=1/\log\log t_\ell$ if $t_\ell\ge e^e$ and $1$ otherwise, and
  $s_\ell=\lfloor t_\ell^{1+\vartheta_\ell}\rfloor$: (1) for every integer $k\ge1$, the set of the
  $\ell\ge1$ with $s_\ell<t_{\ell+1}$, $t_\ell\ge e^e$ and $2^k\le\log t_\ell<2^{k+1}$ has at most
  $k+1$ elements (finitely many); (2) for every $f:\mathbb R\to\mathbb R$ nonnegative on
  $[1,\infty)$, the sum over the $\ell\ge1$ with $s_\ell<t_{\ell+1}$ and $t_\ell\ge e^e$ of
  $f(\log t_\ell)$ is at most $\sum_{k\ge1}(k+1)\sup_{y\in[2^k,2^{k+1})}f(y)$, in $[0,\infty]$.
  *Differences with `lem:sparse`:* none ($\ell\in\mathrm{Act}$ is $\ell\ge1$, $t_{\ell+1}>s_\ell$,
  Definition `def:hy-vocab`; the values of $f$ below $1$ are never evaluated).
- **`levels_tendsto`.** For every grid whose ratios $x_\ell$ tend to $x\ge1$: (1)
  $\max_{1\le k\le j}x_{k-1}^2\log t_k/\log t_j\to x^2$ as $j\to\infty$ (with $x_0=1$); (2) for
  the natural numbers $t$, with $j(t)$ the index such that $t_{j(t)}\le t-1<t_{j(t)+1}$, i.e.
  $t\in(t_{j(t)},t_{j(t)+1}]$, the quantity equal to $0$ for $t\le t_1$ and to
  $\max(\max_{1\le k\le j(t)}x_{k-1}^2\log t_k,\ x_{j(t)}^2\log t)$ otherwise, divided by $\log t$,
  tends to $x^2$. *Differences with `lem:H`:* none ((1) is $\mathsf H_j/\log t_j\to x^2$, (2) is
  $\mathsf H(t)/\log t\to x^2$ with Definition `def:H`).
- **`log_t_le_of_growth`.** For every grid, $k_0\ge1$, $n\ge k_0$, $\beta_0\ge0$ with
  $x_j\le1+\beta_0$ for every $j>k_0$, every finite set $S$ of naturals, every real $W'$ at least
  the sum of $t_j-t_{j-1}$ over $j\in(k_0,n]\setminus S$, and $h'$ the number of
  $j\in(k_0,n]\cap S$: $\log t_n\le(1+\beta_0)^{h'}(\log(t_{k_0}+W')+h'\log2)$. *Differences with
  `lem:growth`:* none.
- **`sum_batch_pi_le`.** For every grid for $K$ arms, $\varepsilon>0$, $\eta>0$, $C_0\ge0$ and
  every $L$: $\sum_{j=2}^L(t_j-t_{j-1})\big(\frac{2K}{1-e^{-2\varepsilon^2}}+2C_0(1+u_j^4)\big)
  t_j^{-(1+\eta)}\le\big(2K(1+\frac1{2\varepsilon^2})+2C_0\big)(1+\frac2\eta)+2C_0
  \big(\frac{1+\eta}{2\varepsilon^2}\big)^4\big(\frac8{e\eta}\big)^4(1+\frac2\eta)$, with
  $u_j=(1+\eta)\log t_j/(2\varepsilon^2)$. *Differences with `lem:sumC`:* the paper's
  $\varepsilon\in(0,\varepsilon_0]$, $\eta_0$ and $\mathsf C_0$ (Definition `def:constC`) are
  replaced by any $\varepsilon>0$, $\eta>0$, $C_0\ge0$ (modelling decision 12); the paper's lemma is
  the case of its constants.

For the next five (modelling decision 13): a finite set of at least two arms, a grid for that
number, parameters $w_0\ge0$, $\beta\ge2$ and sequences $\omega,\vartheta,\gamma$ with
$\omega_\ell\in(0,1]$ non-increasing, $\vartheta_\ell\in(0,1]$, $\gamma_\ell\in(0,\frac12]$ for
$\ell\ge1$, and a sequence of actions $A_n$ and rewards $Y_n\in[0,1]$ ($n\ge0$) such that every
$A_n$ is `HY.next` applied to the history of the rounds $<n$ (call it a run); $N_c(m)$ is the
number of $n<m$ with $A_n=c$; the leader $\hat c_\ell$, $\tilde K_\ell(c)$ (in $[0,\infty]$),
the threshold and the targets are HY's statistics of the rounds $<t_\ell$;
$\Lambda_j:=\min_c\big(N_c(t_j)\tilde K_{j-1}(c)/x_{j-1}^2+\log N_c(t_j)\big)$ in
$[-\infty,\infty]$.

- **`imed_round`.** For every run and $\ell\ge1$: (1) every round $n$ with $t_\ell\le n<t_{\ell+1}$,
  $n+1\le s_\ell$ and $A_n\ne\hat c_\ell$ has $\tilde K_\ell(A_n)<\infty$ and
  $N_{A_n}(n)\tilde K_\ell(A_n)+x_\ell^2\log N_{A_n}(n)<x_\ell^2\log(n+1)$; (2) for every arm $c$
  and $D>0$ with $\tilde K_\ell(c)\ge D$, every $t'$ with $t_\ell<t'\le t_{\ell+1}$ and
  $t'\le s_\ell$ has $N_c(t')\le\max(N_c(t_\ell),1+x_\ell^2\log t'/D)$. *Differences with
  `lem:imedround`:* none (the paper's IMED round $t$ is $n+1$, so $N_c(t-1)=N_c(n)$ and
  $\log t=\log(n+1)$).
- **`paced_service`.** For every run, $\ell\ge1$ with $s_\ell<t_{\ell+1}$, $L=\hat c_\ell$,
  $h_\ell$ and $n_c(t)$ the targets of batch $\ell+1$ (with $\log t$): (a) every $c\ne L$ has
  $N_c(t)\le\max(N_c(s_\ell),n_c(t))$ for $s_\ell<t\le t_{\ell+1}$, and
  $N_c(t_{\ell+1})-N_c(s_\ell)\le U_{\ell+1}+K-1$; (b) if $2(K-1)U_{\ell+1}\le s_\ell\log s_\ell$,
  then for $s_\ell<t\le t_{\ell+1}$, $\sum_{c\ne L}(n_c(t)-N_c(t))^+\le
  \max\big(((K-1)(U_{\ell+1}+K-1)-(t-s_\ell))^+,K-1\big)$, and if
  $(K-1)(U_{\ell+1}+K-1)\le t-s_\ell$ then $(n_c(t)-(K-1))^+\le N_c(t)$ for every $c\ne L$;
  (c) $(t-s_\ell-(K-1)(U_{\ell+1}+K-1))^+\le N_L(t)-N_L(s_\ell)$. *Differences with
  `lem:service`:* none beyond the truncated subtractions, which give the same statements.
- **`water_level_lift`.** With $\vartheta$ the default: for every run and every $j\ge2$ such that
  every $j'\ge j$ has $t_{j'-1}\ge e^e$, $U_{j'}+K\le t_{j'-1}$ and
  $Kt_{j'-1}\le t_{j'-1}^{1+\vartheta_{j'-1}}-t_{j'-1}-1$: (i) every round $n$ of batch $j$ has
  $\log N_{A_n}(t_{j-1})\le\Lambda_j$; (ii) if $s_{j-1}<t_j$, then
  $\log((s_{j-1}-t_{j-1})/K)\le\Lambda_j$ and $\log t_{j-1}\le\log((s_{j-1}-t_{j-1})/K)$.
  *Differences with `lem:W`:* none ("$j\ge\ell_W$" is the hypothesis on $j$).
- **`low_batches_mass`.** If moreover $x_\ell\to1$, $\omega_\ell\to0$, $\vartheta$ and $\gamma$ are
  the defaults: for every run and every $l_W\ge2$ from which the three conditions hold, every
  $\ell>l_W$ and $v\ge0$, some finite set $E$ of at most $K$ naturals has
  $\sum_{i\in[l_W,\ell),\ \Lambda_i<v,\ i\notin E}(t_i-t_{i-1})\le Ke^v$. *Differences with
  `lem:lowmass`:* stated for every such $l_W$ rather than the least one, which is equivalent
  (modelling decision 13).
- **`many_high_batches`.** For every grid with $x_\ell\to1$ and $\beta\ge2$, every $g\in(0,1)$ and
  $m'$, there is $L_0$ such that for every $w_0\ge0$, every margins as above with
  $\omega_\ell\to0$, every run of HY with the default $\vartheta$, $\gamma$ and every $L\ge L_0$,
  at least $m'$ of the $j\in[2,L)$ have $(1-g)\log t_L\le\Lambda_j$. *Differences with
  `lem:levelC`:* none (the type of the labels of the runs is fixed before $L_0$, no restriction).

- **`two_batches_ahead`.** For every grid with eventually $(t_\ell-t_{\ell-1})/t_\ell>b$ for some
  $b>0$, every batched learner consistent on $\mathcal P$, every $\nu\in\mathcal P$ and every arm
  $a$ with positive gap such that eventually $\mathbb E[N_a(t_\ell)]\le C\log t_{\ell+1}$ for some
  $C$: for every $c<1/K_a$, eventually $c<\mathbb E[N_a(t_{\ell-1})]/\log t_{\ell+1}$.
  *Differences with `lem:twobatches`(ii):* none beyond the conventions.
- **`two_batches_ahead_tight`.** Same grid, learner, $\nu$, $a$; if for every $\eta>0$ some $C$
  has eventually $\mathbb P(N_a(t_\ell)-N_a(t_{\ell-1})>C\log t_{\ell+1})\le\eta$, then for every
  $\varepsilon\in(0,1)$, $\mathbb P(N_a(t_{\ell-1})\le(1-\varepsilon)\log t_{\ell+1}/K_a)\to0$.
  *Differences with `lem:twobatches`(i):* none (tightness in the equivalent form of modelling
  decision 14).
- **`boundary_tilts_kl`.** For $\nu\in\mathcal P$ and $a$ of positive gap, with $\mathcal T$ the set
  of laws $G$ on $[0,1]$ of mean $\mathbf m^\star$ of the form $h\nu_a+c\delta_1$ ($h$ measurable,
  between $e^{-C}$ and $e^C$ $\nu_a$-a.s.): $\inf_{G\in\mathcal T}\mathrm{KL}(\nu_a,G)=d_a$ in
  $[0,\infty]$, $d_a\le\mathrm{KL}(\nu_a,G)$ for every $G\in\mathcal T$, and $d_a>0$, where $d_a$ is
  the primal `dInf unitLaws (ν a) m⋆`. *Differences with `lem:tilts`(a):* none ($h$ measurable).
- **`boundary_tilts_mix`.** For such $\nu$, $a$, every $G\in\mathcal T$ and $s\in(0,1)$, with
  $\rho^\pm=(1-s)G+s\delta_{1/0}$: the mean of $\rho^-$ is $<\mathbf m^\star<$ the mean of
  $\rho^+<1$; some $D$ is such that for both $\rho$, $\nu_a\ll\rho$, $G\ll\rho$, and
  $\log(d\nu_a/d\rho)$ ($\nu_a$-a.s.) and $\log(dG/d\rho)$ ($G$-a.s.) lie in intervals of length
  $D$; and $\mathrm{KL}(\nu_a,\rho)\le\mathrm{KL}(\nu_a,G)+\log\frac1{1-s}$,
  $\mathrm{KL}(G,\rho)\le\log\frac1{1-s}$. *Differences with `lem:tilts`(b):* none (one $D_G$
  for both $\rho$, as `lem:typ` reads it).

- **`constants_xsup`.** For $\nu\in\mathcal P$ with a sub-optimal arm $a$ and an optimal arm
  $a^\star$, $\Delta$ the smallest positive gap, every family of tilts $\theta_c>0$ with
  $\mathbb E_{\nu_c}[e^{\theta_c(Y-\mathbf m^\star)}]<1$ and
  $\mathbb E_{\nu_c}[(1-Y)e^{\theta_c(Y-\mathbf m^\star)}]<1-\mathbf m^\star$ at the sub-optimal
  $c$, the constants $c_{\theta,c}$, $\varepsilon_{\theta,c}$, $\bar\varepsilon$, $\eta_g$,
  $C_\eta$, $c^\star$ of their formulas, every probability space and every
  $\varepsilon\in(0,\bar\varepsilon]$: (a) $\mathbf m^\star+\varepsilon<1$,
  $\mathbf m_c+\varepsilon<\mathbf m^\star-3\varepsilon$ for sub-optimal $c$, and
  $\mathbf m^\star-\Delta+\varepsilon<\mathbf m^\star-2\varepsilon$; (b) for every i.i.d. sequence of
  law $\nu_{a^\star}$, $n\ge1$, $z$: $\mathbb P(z\le n\,\mathcal K_{\inf}(\hat\nu_n,\mathbf
  m^\star-\Delta+\varepsilon))\le C_\eta n^2e^{-(1+2\eta_g)z}$; (c) the same bound for an i.i.d.
  sequence of law $\nu_c$, $c$ sub-optimal, $1\le n\le n'$, on the event also requiring
  $\mathbf m^\star-3\varepsilon\le\hat m_{n'}$; (d) for every $\omega\in(0,1]$ with
  $\varepsilon\le\omega K_a/(16c^\star)$: $K_a-2c^\star\varepsilon\le D_\varepsilon$,
  $\frac78K_a\le K_a-2c^\star\varepsilon$, $1/D_\varepsilon\le1/K_a+3c^\star\varepsilon/K_a^2$,
  $K^+_\varepsilon\le K_a+2c^\star\varepsilon$ and $K^+_\varepsilon\le(1+\omega)D_\varepsilon$.
  *Differences with `lem:constA`:* every choice of the tilts (modelling decision 15); otherwise
  none.
- **`ranks_xsup`.** For every grid with $x_\ell\to x>1$, $w_0\ge0$, $\beta\ge2$, sequences
  $\vartheta_\ell\in(0,1]$, $\gamma_\ell\in(0,\frac12]$ ($\ell\ge1$) tending to $0$, $\nu\in\mathcal
  P$ with a sub-optimal arm, and the constants $\bar\varepsilon$, $\eta_g$ as in
  `constants_xsup`: some $l_A\ge5$ has (R1)–(R3) at every $\ell'\ge l_A-3$; and for every such
  $l_A$, (i) for all $\varepsilon,\varepsilon'\in(0,\bar\varepsilon]$ with $D_\varepsilon>0$ some
  $l_1\ge l_A+3$ has (T1)–(T4) at every $\ell'\ge l_1$, (ii) $\log t_{k+i}\le(2x)^i\log t_k$ for
  all $k\ge l_A-4$ and $i$. *Differences with `lem:ranksA`:* "for every rank with the property"
  in place of the least one (equivalent, modelling decision 15).
- **`dyadic_upper`.** For every grid with $x_\ell\to x>1$, $w_0\ge0$, $\beta\ge2$, $\vartheta$,
  $\gamma$ as above, $\nu\in\mathcal P$ and $a$ of positive gap, HY with the dyadic margins has:
  for every $c>x^2/K_a$, eventually in $t$, $\mathbb E[N_a(t)]/\log t<c$; and $\mathbb E[N_a(t)]=
  O(\log t)$. *Differences with `prop:dyA`:* none beyond the conventions.
- **`constants_xone`.** For every grid with $x_\ell\to1$, $w_0\ge0$, $\nu\in\mathcal P$, $a$ of
  positive gap, $\Delta$ as above, every tilt $\theta$ of $\nu_a$ as in `constants_xsup`, the
  constants $c_\theta$, $\varepsilon_\theta$, $c^\star$, $\varepsilon_0$, $\eta_0$, $\delta$, $C_1$
  of their formulas and every $\varepsilon\in(0,\varepsilon_0]$: (a) for every $\ell$ with $\log
  t_\ell$ above the four bounds, the five conclusions of `lem:constC`(a) with
  $u=(1+\eta_0)\log t_\ell/(2\varepsilon^2)$ and $M_\varepsilon$ written out; (b)
  $K_a-2c^\star\varepsilon\le D'_\varepsilon$, $K_a/2\le K_a-2c^\star\varepsilon$,
  $\varepsilon^2/8\le K_a/2$, $(1+\varepsilon)/D'_\varepsilon\le1/K_a+C_1\varepsilon$; (c) the
  twelve inequalities on means, levels, gains and the exponent; (d) $(\mathbf m^\star-\mathbf
  m_a)^2/8\le K_a$, it is positive, $\varepsilon_0,\eta_0>0$, $0<\delta<\frac1{12}$,
  $1-3\delta\le(1-\delta)(1-2\delta)$. *Differences with `lem:constC`:* every choice of the tilt;
  (a) at the batch ends of the grid (modelling decision 15).
- **`fixed_accuracy_upper`.** For every grid with $x_\ell\to1$, $w_0\ge0$, $\beta\ge2$, margins in
  $(0,1]$ non-increasing tending to $0$, HY with these margins and the default $\vartheta$,
  $\gamma$, $\nu\in\mathcal P$, $a$ of positive gap, every tilt and constants as in
  `constants_xone`: for every $\varepsilon\in(0,\varepsilon_0]$ there is $R$ such that every
  $L\ge1$ has $\mathbb E[N_a(t_L)]\le\log t_L/K_a+C_1\varepsilon\log t_L+R$. *Differences with
  `prop:fixedC`:* $\exists R$ in place of the explicit $R(\varepsilon)$ (modelling decision 15).
- **`fixed_accuracy_explicit`.** In the setting of `consistency_test_sum_xone` (grid with
  $x_\ell\to1$, $w_0\ge0$, $\beta\ge2$, margins as above, $\nu\in\mathcal P$, $a^\star$ of gap $0$,
  $a$ of positive gap, a tilt and its constants, $\varepsilon\in(0,\varepsilon_0]$, stacks
  independent with $X_{c,k}\sim\nu_c$, ranks `lW`, `l10`, `l4` with their properties, the events
  $E_\ell$), let $C_1=2/d_a+4c^\star/d_a^2$, $C_\varepsilon=K+16\bar y(\kappa(\mathbf
  m^\star+\varepsilon)+1)/((1-\delta)\varepsilon^2)$, $R=\kappa(\mathbf m^\star-2\varepsilon)-\log(1-
  e^{-\varepsilon/4})$, $r=\varepsilon^2/(2R^2)$, $C_\pi=(2K(1+\frac1{2\varepsilon^2})+2C_0)(1+
  \frac2{\eta_0})+2C_0(\frac{1+\eta_0}{2\varepsilon^2})^4(\frac8{e\eta_0})^4(1+\frac2{\eta_0})$ and
  $C_4$ the sum over the batches $\ell\ge1$ with $s_\ell<t_{\ell+1}$ and $\ell\ge$ `l4` of
  $(U_{\ell+1}+K+16\bar y\log t_\ell/\varepsilon^2)\,\mathbb P(E_\ell)$. Then $C_4<\infty$ and, for
  every $L\ge1$, HY run on $\nu$ has $\mathbb E[N_a(t_L)]\le\log t_L/d_a+C_1\varepsilon\log
  t_L+(t_{\texttt{l4}}+K+C_\pi+C_\varepsilon/r^2+C_4)$. *Differences with `prop:fixedC`:* the rank
  $\ell_4(\varepsilon)$ unfolded, $\ell_5=$ `l4` $+1$; every choice of the tilt and of the ranks
  (modelling decision 24).

- **`batch_structure_xsup`.** For every grid with $x_\ell\to x>1$, $w_0\ge0$, $\beta\ge2$, margins
  $\omega_\ell\in(0,1]$ non-increasing, $\vartheta_\ell\in(0,1]$, $\gamma_\ell\in(0,\frac12]$
  ($\ell\ge1$) tending to $0$, $\nu\in\mathcal P$ with a sub-optimal arm, $\Delta$, tilts and the
  constants $\bar\varepsilon$, $\eta_g$ as in `ranks_xsup`, every `lA` $\ge5$ such that (R1)–(R3)
  hold at every $\ell'\ge$ `lA` $-3$, every run of HY$(w_0,\beta,\omega,\vartheta,\gamma)$ on
  rewards in $[0,1]$ and every $\ell\ge$ `lA` $-4$, with $L$ the leader, $h$ the threshold and
  $n_c(t)$ the targets at $t_\ell$: (S1) every $c\ne L$ has $N_c(t)\le\max(N_c(s_\ell),n_c(t))$ for
  $t\in(s_\ell,t_{\ell+1}]$ and $N_c(t_{\ell+1})\ge n_c(t_{\ell+1})-(K-1)$; (S2) $L$ has at least
  $U_{\ell+1}$ pulls in $(s_\ell,t_{\ell+1}]$ and $U_{\ell+1}\le2N_L(t_{\ell+1})$; (S3) every $c$
  with $2N_c(t_{\ell+1})<U_{\ell+1}$ is not $L$, has $\hat K_\ell(c)>0$,
  $N_c(t_\ell)\hat K_\ell(c)\ge h$ and $N_c(t_{\ell+1})\hat K_\ell(c)\ge(1+\omega_\ell)x_\ell^2\log
  t_{\ell+1}$; the reference $r_\ell$ has $U_{\ell+1}\le2N_{r_\ell}(t_{\ell+1})$; (S4) if
  $\hat\mu_\ell<1$, every arm has $N_c(t_{\ell+1})\ge U_{\ell+1}$ or $x_\ell^2\log t_{\ell+1}\le
  N_c(t_{\ell+1})\log\frac1{1-\hat\mu_\ell}$. *Differences with `lem:structA`:* every rank with the
  property of $\ell_A$ (equivalent); (S4) without division (equivalent, also at
  $\kappa(\hat\mu_\ell)=0$); along every run on rewards in $[0,1]$ (modelling decision 16).
- **`threshold_xsup`.** In the same setting, for every such `lA`, every run and every
  $\ell\ge$ `lA` $-3$: HY's consistency threshold at $t_\ell$ is $\log t_\ell$, and the threshold
  $h_\ell$ of the test at $t_\ell$ is $(1-\gamma_\ell)x_{\ell-1}^2\log t_\ell$. *Differences with
  `lem:thrA`:* every rank with the property of $\ell_A$ (equivalent); along every run on rewards in
  $[0,1]$.
- **`high_batch_evidence`.** For every grid with $x_\ell\to1$, $w_0\ge0$, $\beta\ge2$, margins
  $\omega_\ell\in(0,1]$ non-increasing tending to $0$ and every run of HY with the default
  $\vartheta$, $\gamma$ on rewards in $[0,1]$: for every $i\ge2$ and $v$ below the water level
  $\Lambda_i$, every $r'\in[0,1)$ above the pseudo-mean of the leader at $t_{i-1}$, every arm $c$
  and $\bar N\ge N_c(t_i)$ with $v-\log\bar N>0$, the divergence $D$ of HY's pseudo-empirical law of
  $c$ at $t_{i-1}$ at the level $r'$ satisfies $0<D\le\log\frac1{1-r'}$ and
  $N_c(t_i)D\ge v-\log\bar N$. *Differences with `lem:highC`:* none beyond the conventions
  (modelling decision 16).
- **`leader_xsup`.** In the setting of `threshold_xsup` with an arm $a^\star$ of gap $0$, a
  sequence $z_k=(1-\gamma_{k-1})x_{k-2}^2\log t_{k-1}-w_0\log\frac1{1-(\mathbf m^\star+\bar
  \varepsilon)}$, every family $X$ of values in $[0,1]$ indexed by an arm and a count, every run of
  HY whose reward at round $n$ is $X$ at the pulled arm and its current count, every
  $\varepsilon\in(0,\bar\varepsilon]$ and every $\ell\ge$ `lA` with $2w_0\le\varepsilon U_\ell$: if
  $X$ is in $\mathcal A(\varepsilon,U_{\ell-1})\cap\mathcal A(\varepsilon,U_\ell)$ and in neither
  $\mathcal V(a^\star,\mathbf m^\star-\Delta+\varepsilon,z_\ell,U_\ell)$ nor
  $\Pi(\mathbf m^\star,\varepsilon,z_\ell,U_\ell)$, then (i) some arm of gap $0$ has $U_\ell\le
  2N(t_\ell)$, the reference of HY at $t_\ell$ (net size $U_\ell$) has gap $0$, and its
  pseudo-mean lies in $[\mathbf m^\star-2\varepsilon,\mathbf m^\star+\varepsilon]$; (ii) every
  arm $c$ of positive gap has the mean of its first $N_c(t_\ell)$ stack values below $\mathbf
  m^\star-3\varepsilon$ and $\varepsilon^2/8\le\hat K_\ell(c)\le\tilde K_\ell(c)$; (iii) HY's leader
  at $t_\ell$ has gap $0$; and if $X\in\mathcal A(\varepsilon,U_{\ell-1})$, the pseudo-mean of the
  reference at $t_{\ell-1}$ is at most $\mathbf m^\star+\varepsilon$. *Differences with
  `lem:leaderA`:* every rank with the property of $\ell_A$ (equivalent); every outcome of the
  stacks and every run on it (modelling decision 17).
- **`counts_xsup`.** In the same setting with an arm $a$ of positive gap, every $\varepsilon,
  \varepsilon'\in(0,\bar\varepsilon]$ with $D_\varepsilon=\mathcal K_{\inf}(\nu_a,\mathbf
  m^\star-2\varepsilon)-\varepsilon>0$, every `l1` $\ge$ `lA` $+3$ from which (T1)–(T4) hold at
  $(\varepsilon,\varepsilon')$ and every $\ell\ge$ `l1`: if $X\in\mathcal A(\varepsilon,
  U_{\ell-1})$ then $N_a(t_\ell)\ge\log t_{\ell-2}/\kappa(\mathbf m^\star+\varepsilon)$; if
  $X\in\mathcal A(\varepsilon,U_{\ell-2})$ then $N_a(t_{\ell-1})$ is at least the same. *Differences
  with `lem:countsA`:* the ranks unfolded (equivalent).
- **`good_batch_xsup`.** In the same setting with $a^\star$ and $a$, $D=D_\varepsilon>0$, the
  ranks as in `counts_xsup`, $\ell\ge$ `l1`, $\mathcal K_{\inf}(\nu_a,\mathbf m^\star+\varepsilon)
  +2\varepsilon\le(1+\omega_{\ell-1})D$ and $h$ the threshold at $t_\ell$: if $X\in\mathcal
  G_\ell(\varepsilon)$ (with $\mathbf m_2=\mathbf m^\star-\Delta$, $D$, $u=\log t_{\ell-2}/
  \kappa(\mathbf m^\star+\varepsilon)$, $U_k$, $z_k$), then HY's leaders at $t_{\ell-1}$ and
  $t_\ell$ have gap $0$; $\hat K_\ell(a)>0$, $N_a(t_\ell)\hat K_\ell(a)\ge h$ and $\hat
  K_\ell(a)\ge D$; and every $t\in(t_\ell,t_{\ell+1}]$ has $N_a(t)\le\max(N_a(t_\ell),K+(1+
  \omega_\ell)x_\ell^2\log t/D)$. *Differences with `lem:goodA`:* the ranks unfolded; every outcome
  and every run on it.
- **`decomposition_xsup`.** In the same setting with $a^\star$, $a$, $z$, a function
  $D_e=\mathcal K_{\inf}(\nu_a,\mathbf m^\star-2e)-e$, every outcome and run as above and
  $\varepsilon'\in(0,\bar\varepsilon]$: (a) for every $\varepsilon\in(0,\bar\varepsilon]$ with
  $D_\varepsilon>0$, every $\ell$ above some `l1` $\ge$ `lA` $+3$ from which (T1)–(T4) hold at
  $(\varepsilon,\varepsilon')$, with the margin at $\ell-1$, and every $t\in(t_\ell,t_{\ell+1}]$:
  $N_a(t)\le\max(N_a(t_\ell),K+(1+\omega_\ell)x_\ell^2\log t/D_\varepsilon,2U_{\ell+1}\mathbf
  1_{\mathcal G_\ell(\varepsilon)^c}(X))+(t-t_\ell)\mathbf 1_{\mathcal F_\ell(\varepsilon')}(X)$;
  (b) for every $i_0\le j$ and accuracies $\varepsilon_i$ satisfying the hypotheses of (a) at
  each $i\in[i_0,j]$, every $\bar M$ above the plans $K+(1+\omega_i)x_i^2\log t_{i+1}/
  D_{\varepsilon_i}$ ($i_0\le i<j$), every $\bar Y$ above the terms $2U_{i+1}\mathbf
  1_{\mathcal G_i(\varepsilon_i)^c}(X)$ ($i_0\le i\le j$) and every $t\in(t_j,t_{j+1}]$:
  $N_a(t)\le t_{i_0}+\max(\bar M,K+(1+\omega_j)x_j^2\log t/D_{\varepsilon_j})+\bar Y+\sum_{i=i_0}
  ^j(t_{i+1}-t_i)\mathbf 1_{\mathcal F_i(\varepsilon')}(X)$. *Differences with `lem:decompA`:*
  $Y_j$ as any upper bound of its terms (equivalent); the ranks unfolded; every outcome and every
  run on it (modelling decision 17).

- **`bad_events_xsup`.** For every grid with $x_\ell\to x>1$, $w_0\ge0$, $\beta\ge2$,
  $\vartheta_\ell\in(0,1]$, $\gamma_\ell\in(0,\frac12]$ ($\ell\ge1$) tending to $0$, $\nu\in
  \mathcal P$ with an arm $a^\star$ of gap $0$ and an arm $a$ of positive gap, $\Delta$, tilts and
  the constants $\bar\varepsilon$, $\eta_g$, $C_\eta=(4+2\kappa(\mathbf m^\star+\bar\varepsilon))
  e^{2(1+2\eta_g)}$ as in `constants_xsup`, $z_k$ as in `leader_xsup`, every probability space
  carrying an independent family $X_{c,k}$ ($c$ an arm, $k\in\mathbb N$) with $X_{c,k}\sim\nu_c$,
  and every $\varepsilon\in(0,\bar\varepsilon]$, writing $X$ for the outcome $(c,k)\mapsto
  X_{c,k}$: (a) for every $\ell\ge3$, $\mathbb P(X\notin\mathcal A(\varepsilon,U_\ell))\le
  \frac{2K}{1-e^{-2\varepsilon^2}}e^{-\varepsilon^2U_\ell}$; (b) for every `lA` $\ge5$ such that
  (R1)–(R3) hold at every $\ell'\ge$ `lA` $-3$ and every $\ell\ge$ `lA`, $\mathbb P(X\in\mathcal
  V(a^\star,\mathbf m^\star-\Delta+\varepsilon,z_\ell,U_\ell))\le C_\eta U_\ell^3
  t_{\ell+1}^{-(1+\eta_g)}$ and $\mathbb P(X\in\Pi(\mathbf m^\star,\varepsilon,z_\ell,U_\ell))\le
  KC_\eta U_\ell^4t_{\ell+1}^{-(1+\eta_g)}$; (c) for every $\ell\ge3$, with $u=\log t_{\ell-2}/
  \kappa(\mathbf m^\star+\varepsilon)$, $R=\kappa(\mathbf m^\star+\varepsilon)-\log(1-
  e^{-\varepsilon/4})$, $\rho=\varepsilon^2/(2R^2)$ and $n_\varepsilon=\lceil8/(\varepsilon(1-
  e^{-\varepsilon/4})(1-\mathbf m^\star-\varepsilon))\rceil+1$: $\mathbb P(X\in\mathcal L(a,
  \mathbf m^\star-2\varepsilon,\mathcal K_{\inf}(\nu_a,\mathbf m^\star-2\varepsilon)-\varepsilon,u))
  +\mathbb P(X\in\mathcal U(a,\mathbf m^\star+\varepsilon,\mathcal K_{\inf}(\nu_a,\mathbf m^\star
  +\varepsilon)+\varepsilon,u))\le\frac{1+n_\varepsilon}{1-e^{-\rho}}e^{-\rho u}$. *Differences
  with `lem:probasA`:* the stacks are any independent family with these laws on any probability
  space; every rank with the property of $\ell_A$ (equivalent); probabilities in `ℝ≥0∞`
  (modelling decision 18).
- **`summable_costs_xsup`.** In the setting of `bad_events_xsup`, with a rank `lA` $\ge5$ having
  the property of $\ell_A$ as a hypothesis, for every $\varepsilon\in(0,\bar\varepsilon]$ and
  $S=\sup_{y\ge0}(2(2x)^3y-\varepsilon^2y^\beta)$: the values $2(2x)^3y-\varepsilon^2y^\beta$,
  $y\ge0$, are bounded above; (a) for every sequence $\varepsilon_k\in(0,\bar\varepsilon]$ and every
  $L$, $\sum_{\mathrm{lA}\le k<L}U_{k+2}\big(\mathbb P(X\in\mathcal V(a^\star,\mathbf m^\star-\Delta
  +\varepsilon_k,z_k,U_k))+\mathbb P(X\in\Pi(\mathbf m^\star,\varepsilon_k,z_k,U_k))\big)\le(1+K)
  C_\eta\sigma_{5\beta}(\eta_g)$; (b) for every $L$, $\sum_{\mathrm{lA}\le i<L}(t_{i+1}-t_i)\,
  \mathbb P(X\in\mathcal F_i(\varepsilon))\le\frac{2K}{1-e^{-2\varepsilon^2}}e^S+(1+K)C_\eta
  \sigma_{4\beta}(\eta_g)$, where $\sigma_p(\theta)=\frac2\theta e^{\theta/2}(\frac{2p}{e\theta})^p$
  and $\mathcal F_i(\varepsilon)$ is `EvA.fail` with $\mathbf m_2=\mathbf m^\star-\Delta$, $U_k$,
  $z_k$. *Differences with `lem:sumsA`:* the series as their partial sums (equivalent, nonnegative
  terms); "$S_\varepsilon<\infty$" as `BddAbove` (modelling decision 18).
- **`tail_envelope_xsup`.** In the setting of `summable_costs_xsup` (without $C_\eta$ and $z$): for
  every $\varepsilon_-\in(0,\bar\varepsilon]$, with $\bar\kappa=\kappa(\mathbf m^\star+\bar
  \varepsilon)$, $w=1-\mathbf m^\star-\bar\varepsilon$, $C_{\mathrm{AM}}=2K(1+\frac1{2
  \varepsilon_-^2})$, $C_{\mathrm g}=3+\frac{64}{\varepsilon_-^2w}$, $C_R=\bar\kappa+|\log
  \frac8{\varepsilon_-}|+1$, $C_\rho=1+\frac{2C_R^2}{\varepsilon_-^2}$, $a_{\mathrm T}=
  \frac{\varepsilon_-^2}{(2x)^6}$, $b_{\mathrm T}=\frac{\varepsilon_-^2}{2C_R^2\bar\kappa(2x)^2}$,
  $T_A(y)=C_{\mathrm{AM}}y^{1/2}e^{-a_{\mathrm T}y^{3/2}}+C_{\mathrm g}C_\rho y^{5/4}e^{-b_{\mathrm
  T}y^{1/4}}$, $C_{\mathrm T}=\sup_{y\ge1}T_A(y)e^{b_{\mathrm T}y^{1/4}/2}$ and $\bar T_A(y)=
  C_{\mathrm T}e^{-\frac{b_{\mathrm T}}2\max(y,1)^{1/4}}$: the values $T_A(y)e^{b_{\mathrm T}
  y^{1/4}/2}$, $y\ge1$, are bounded above; $\bar T_A$ is antitone on $[0,\infty)$; $T_A\le\bar T_A$
  on $[1,\infty)$; and for every $i\ge$ `lA` $+3$ and every $\varepsilon$ with $\varepsilon_-(\log
  t_i)^{-1/4}\le\varepsilon\le\bar\varepsilon$, $\log t_i\ge1$, $\mathbb P(X\notin\mathcal
  A(\varepsilon,U_{i-2}))+\mathbb P(X\in\mathcal L_i(\varepsilon))+\mathbb P(X\in\mathcal
  U_i(\varepsilon))\le T_A(\log t_i)$ (the events $\mathcal L$, $\mathcal U$ as in (c) of
  `bad_events_xsup`, with $u=\log t_{i-2}/\kappa(\mathbf m^\star+\varepsilon)$) and $T_A(\log
  t_i)\le\bar T_A(\log t_i)$. *Differences with `lem:tailA`:* $\varepsilon_-$, the constants and
  the functions quantified in the conclusion with their defining equations; "$C_{\mathrm T}<\infty$"
  as `BddAbove` (modelling decision 18).

- **`stacks_realization`.** For every finite type of at least two arms, every grid, every
  algorithm batched on it and every $\nu\in\mathcal P$, there are a probability space, random
  variables $U_n\in[0,1]$ independent and uniform, random variables $X_{c,k}\in[0,1]$ (all
  values, every arm $c$, $k\in\mathbb N$) independent with $X_{c,k}\sim\nu_c$, with $U$ independent
  of $X$, and arms $A_n$, such that: the law of $n\mapsto(A_n,X_{A_n,N_{A_n}(n)})$, where
  $N_c(n)$ counts the rounds $m<n$ with $A_m=c$, is the law of the actions and rewards of the
  algorithm on $\nu$; and for every arm $a$ and every $\ell$, (1) a measurable $F$ gives, for every
  $n<t_{\ell+1}$, $A_n=F(U,\tilde X)_n$ where $\tilde X$ is $X$ with the values $X_{a,k}$,
  $k\ge N_a(t_\ell)$, replaced by $0$; (2) for every $n$, a measurable set $S$ has
  $\{N_a(t_\ell)=n\}=\{(U,\tilde X^{(n)})\in S\}$, $\tilde X^{(n)}$ being $X$ with the values
  $X_{a,k}$, $k\ge n$, replaced by $0$. *Differences with `lem:stacks`(i), (iii):* the realization
  is existential (the paper's "we may assume", "can be realized"); the law of the whole run in
  place of "the counts have the same law" (the paper's "we may assume" is about the run); the
  variable-length tuple $X_{a,1..N}$ as masked stacks (modelling decision 19).
- **`stacks_hy_run`.** For every grid, HY parameters in the ranges of `def:hy`, every family
  $X_{c,k}\in[0,1]$ and every two runs of HY with these parameters whose reward at round $n$ is
  $X_{A_n,N_{A_n}(n)}$: the two runs have the same actions; and for every $\ell$ and arm $c$, with
  $N=N_c(t_\ell)$, $N^{-1}\sum_{n<t_\ell,A_n=c}\delta_{Y_n}=N^{-1}\sum_{k<N}\delta_{X_{c,k}}$ and
  $(\sum_{n<t_\ell,A_n=c}Y_n)/N=(\sum_{k<N}X_{c,k})/N$. *Differences with `lem:stacks`(ii):* "a
  deterministic function of the stacks" as the equality of the actions of any two runs on the same
  stacks (modelling decision 19).

- **`good_high_batches_xone`.** For every grid with $x_\ell\to1$, $w_0\ge0$, $\beta\ge2$, margins
  $\omega_\ell\in(0,1]$ non-increasing tending to $0$; every $\nu\in\mathcal P$ and arm $a$ of
  positive gap, with $\mathbf m^\star$, the smallest positive gap $\Delta$, $d_a$, a tilt $\theta$
  of `lem:theta`(i) for $\nu_a$ and $c_\theta$, $\varepsilon_\theta$, $c^\star$, $\varepsilon_0$,
  $\eta_0$, $\delta$ by their formulas; every $\varepsilon\in(0,\varepsilon_0]$ and $M_\varepsilon$
  by its formula; every family $X$ of values in $[0,1]$ indexed by an arm and a count and every
  run of HY (default $\vartheta$, $\gamma$) whose reward at round $n$ is $X$ at the pulled arm and
  its current count; every batch $j$ with $\log t_j$ above the threshold of `lem:constC`(a),
  $(1+\omega_{j'-1})x_{j'-1}^2\le1+\varepsilon$ for all $j'\ge j$, $j\ge$ `lW` for a rank `lW`
  $\ge2$ of the three conditions of $\ell_W$, and $j\ge$ `l10` for a rank `l10` from which, for
  every $w_0'\ge0$, every margins of the setting, every run of HY on rewards in $[0,1]$ and every
  $L\ge$ `l10`, at least $M_\varepsilon+K+2$ batches of $\{2,\dots,L-1\}$ have water level at
  least $(1-\delta)\log t_L$: with `Shi` the batches $i\in\{2,\dots,j-1\}$ of water level at least
  $(1-\delta)\log t_j$ and `Sgo` those of `Shi` whose leader at $t_{i-1}$ (HY's leader on the
  history before $t_{i-1}$) has at least $u_j=(1+\eta_0)\log t_j/(2\varepsilon^2)$ pulls by
  $t_{i-1}$: `Shi` has at least $M_\varepsilon+K+2$ elements, the leader at $t_{i-1}$ of each
  $i\in$ `Shi` has at least $t_j^{1-\delta}$ pulls by $t_i$, and $u_j\le t_j^{1-\delta}$; `Sgo`
  has at least $M_\varepsilon+2$ elements; and if every arm $c$ and count $n\ge1$ with $n\ge u_j$
  has $|\hat m_{c,n}-\mathbf m_c|\le\varepsilon$, then for every $i\in$ `Sgo` the pseudo-mean of
  the leader at $t_{i-1}$ is at most its mean plus $\varepsilon$. *Differences with
  `lem:goodhigh`:* the rank $\ell_0(\varepsilon)$ unfolded into its four conditions (equivalent);
  every outcome of the stacks and every run on it (modelling decision 20).
- **`few_observations_xone`.** In the same setting with an arm $a^\star$ of gap $0$: if every arm
  $c$ and count $n\ge1$ with $n\ge u_j$ has $|\hat m_{c,n}-\mathbf m_c|\le\varepsilon$, then (1) if
  the pseudo-mean of HY's leader at $t_{j-1}$ is below $\mathbf m^\star-2\varepsilon$, some count
  $n\in[1,u_j]$ has $n\,\mathcal K_{\inf}(\hat\nu_{a^\star,n},\mathbf m^\star-\Delta+\varepsilon)\ge
  (1-4\delta)\log t_j$; (2) if the mean of the first $N_a(t_{j-1})$ stack values of $a$ is at
  least $\mathbf m^\star-3\varepsilon$, some counts $1\le n\le n'\le u_j$ have $n\,\mathcal
  K_{\inf}(\hat\nu_{a,n},\mathbf m^\star+\varepsilon)\ge(1-4\delta)\log t_j$ and $\hat m_{a,n'}\ge
  \mathbf m^\star-3\varepsilon$. *Differences with `lem:fewC`:* the rank unfolded; the inclusions
  as implications for every outcome and every run on it; for every optimal arm $a^\star$.
- **`log_count_xone`.** In the setting of `good_high_batches_xone`: if every arm $c$ and count
  $n\ge1$ with $n\ge u_j$ has $|\hat m_{c,n}-\mathbf m_c|\le\varepsilon$, then every arm $c$ has
  $(1-\delta)\log t_j\le(\log\frac1{1-(\mathbf m^\star+\varepsilon)}+1)N_c(t_{j-1})$.
  *Differences with `lem:logcountC`:* the rank unfolded; every outcome and every run on it.
- **`opt_well_sampled_xone`.** In the setting of `few_observations_xone`, with moreover
  $U_{j-1}/2\le t_j^{1-\delta}$, $u_j\le U_{j-1}/2$, $2w_0\le\varepsilon U_{j-1}$ and $KU_{j-1}\le
  t_{j-1}$: if every arm $c$ and count $n\ge1$ with $n\ge u_j$ has $|\hat m_{c,n}-\mathbf
  m_c|\le\varepsilon$ and no count $n\in[1,u_j]$ has $n\,\mathcal K_{\inf}(\hat\nu_{a^\star,n},
  \mathbf m^\star-\Delta+\varepsilon)\ge(1-4\delta)\log t_j$, then some arm of gap $0$ has
  $U_{j-1}\le2N(t_{j-1})$ and HY's reference at $t_{j-1}$ (net size $U_{j-1}$) has gap $0$; its
  pseudo-mean lies in $[\mathbf m^\star-2\varepsilon,\mathbf m^\star+\varepsilon]$; and every arm
  $c$ of positive gap with $U_{j-1}\le2N_c(t_{j-1})$ has pseudo-mean at $t_{j-1}$ below $\mathbf
  m^\star-2\varepsilon$. *Differences with `lem:optW`:* the rank unfolded; every outcome and every
  run on it.
- **`pulls_xone`.** In the setting of `opt_well_sampled_xone` (its four conditions on $U_{j-1}$
  included), with $\bar y=\sup_\ell x_\ell^2$, $D'_\varepsilon=\mathcal K_{\inf}(\nu_a,\mathbf
  m^\star-2\varepsilon)-\varepsilon$, $N=N_a(t_{j-1})$, $D$ the primal $\mathcal K_{\inf}$ at the
  level $\mathbf m^\star-2\varepsilon$ of the empirical law of the first $N$ stack values of $a$, and
  $h$ HY's threshold at $t_{j-1}$ ($(1-\gamma_{j-1})x_{j-2}^2$ times $\log t_1$ if $j-1=1$, otherwise
  times HY's consistency level at $t_{j-1}$ with the net sizes $U_{j-1}$, $U_{j-2}$): if every arm
  $c$ and count $n\ge1$ with $n\ge u_j$ has $|\hat m_{c,n}-\mathbf m_c|\le\varepsilon$, no count
  $n\in[1,u_j]$ has $n\,\mathcal K_{\inf}(\hat\nu_{a^\star,n},\mathbf m^\star-\Delta+\varepsilon)\ge
  (1-4\delta)\log t_j$, the pseudo-mean of HY's leader at $t_{j-1}$ is at least $\mathbf
  m^\star-2\varepsilon$, and either $D>D'_\varepsilon$, or $D\le D'_\varepsilon$ and the mean of
  the first $N$ stack values of $a$ is below $\mathbf m^\star-3\varepsilon$, then: (i) $a$ is not
  HY's leader at $t_{j-1}$, nor its reference (net size $U_{j-1}$); its test divergence is at most
  its IMED divergence, $D$ is at most its test divergence, $D\ge\varepsilon^2/8$, and
  $D>D'_\varepsilon$ implies $D>D'_\varepsilon$; (ii) if $s_{j-1}\ge t_j$ or ($a$'s test
  divergence $\hat K$ is positive and $N\hat K\ge h$), and $N<N_a(t_j)$, then $N_a(t_j)\le K+(1+
  \omega_{j-1})x_{j-1}^2\log t_j/D$; (iii) if $s_{j-1}<t_j$ and not ($\hat K>0$ and $N\hat K\ge h$),
  then $N_a(t_j)-N\le U_j+K+16\bar y\log t_{j-1}/\varepsilon^2$. *Differences with `lem:pullsC`:*
  the rank unfolded; every outcome and every run on it; the last claim of (i) restates the
  definition of $\mathcal G_j$ (modelling decision 21).
- **`control_xone`.** In the setting of `few_observations_xone` without the outcome and the run
  (the rank `l10` read on the runs on LML's trajectory space), with $C_0=(4+2\kappa(\mathbf
  m^\star+\varepsilon_0))e^{2(1+2\eta_0)}$, $\bar y$, $D'_\varepsilon$ as above, $C_\varepsilon=K+
  16\bar y(\kappa(\mathbf m^\star+\varepsilon)+1)/((1-\delta)\varepsilon^2)$, $R=\kappa(\mathbf
  m^\star-2\varepsilon)-\log(1-e^{-\varepsilon/4})$, $r=\varepsilon^2/(2R^2)$, and stacks $X$
  independent on a probability space with $X_{c,k}\sim\nu_c$: for every batch $j$ with the four
  conditions of $\ell_0(\varepsilon)$, (a) the probability that some arm $c$ and count $n\ge1$,
  $n\ge u_j$, have $|\hat m_{c,n}-\mathbf m_c|>\varepsilon$ is at most $2K/(1-e^{-2\varepsilon^2})\,
  t_j^{-(1+\eta_0)}$; (b) the probability that some $n\in[1,u_j]$ has $n\,\mathcal
  K_{\inf}(\hat\nu_{a^\star,n},\mathbf m^\star-\Delta+\varepsilon)\ge(1-4\delta)\log t_j$ is at most
  $C_0u_j^3t_j^{-(1+\eta_0)}$; (c) the probability that some $1\le n\le n'\le u_j$ have $n\,\mathcal
  K_{\inf}(\hat\nu_{a,n},\mathbf m^\star+\varepsilon)\ge(1-4\delta)\log t_j$ and $\hat
  m_{a,n'}\ge\mathbf m^\star-3\varepsilon$ is at most $C_0u_j^4t_j^{-(1+\eta_0)}$; (d) for every
  $L$, $C_\varepsilon\sum_{n=1}^{t_L}n\,\mathbb P(\mathcal K_{\inf}(\hat\nu_{a,n},\mathbf
  m^\star-2\varepsilon)\le D'_\varepsilon)\le C_\varepsilon/r^2$. *Differences with
  `lem:controlC`:* the rank unfolded (`l10` for the runs on the trajectory space); (d) by
  linearity, with outer measures (modelling decision 21).
- **`divergence_tail_xone`.** In the setting of `control_xone` without $j$, with
  $n_\ell=\lceil(1-\delta)\log t_\ell/(\kappa(\mathbf m^\star+\varepsilon)+1)\rceil$, $a_{\rm dv}=
  \min(d_a/128,1)$, $A_{\rm dv}=\frac14+(\kappa(\mathbf m^\star)+\log(2/a_{\rm dv}))/\log16$,
  $c_{\rm dv}=d_a^2/(2048A_{\rm dv}^2)$, $C_{\rm dv}=3+512/(d_aa_{\rm dv}(1-\mathbf m^\star))$,
  $c_u=(1-\delta)/(\kappa(\mathbf m^\star+\varepsilon)+1)$, ranks `lW`, `l10` with their
  properties, and a rank `l4` such that `l4 - 1` satisfies the four conditions of
  $\ell_0(\varepsilon)$ and every $\ell'\ge$ `l4` satisfies: the four conditions of `lem:optW` on
  $U_{j-1}$ at $j=\ell',\ell'+1$; $\bar y\log t_{\ell'}\le(U_{\ell'}/2)(\varepsilon^2/8)$;
  $n_{\ell'}\ge e$ and $16\bar y/(\gamma_{\ell'}\varepsilon^2)\le n_{\ell'}/\log n_{\ell'}$;
  $w_0\kappa(\mathbf m^\star+\varepsilon)\le(\gamma_{\ell'}d_a/32)n_{\ell'}$, $2w_0/U_{\ell'}\le
  \gamma_{\ell'}d_a(1-\mathbf m^\star)/64$ and twice the latter is at most $\min(\varepsilon,\mathbf
  m^\star,1-\mathbf m^\star)$; $\log t_{\ell'}\ge16$ and $\log t_{\ell'-2}\ge\log t_{\ell'}/4$; and
  $y\mapsto(2K/(1-e^{-2\varepsilon^2})+2C_0(1+((1+\eta_0)y/(2\varepsilon^2))^4))e^{-(1+\eta_0)y}$ is
  non-increasing on $[\log t_{\ell'},\infty)$: for every $\ell\ge$ `l4`, with $\zeta'=\gamma_\ell
  d_a/32$ and $y=\log t_\ell$, the probability that some count $n\ge n_\ell$ has $\mathcal
  K_{\inf}(\hat\nu_{a,n},\mathbf m^\star)<d_a-\zeta'$ or $>d_a+\zeta'$ is at most $C_{\rm dv}(1+
  1/c_{\rm dv})\,y(\log y)^2\exp(-c_{\rm dv}c_u\sqrt y/(\log y)^2)$. *Differences with
  `lem:KCtail`:* the rank $\ell_4(\varepsilon)$ unfolded; $\mathsf{KC}_\ell^c$ as the union of two
  events of `EvA` (modelling decision 21).
- **`consistency_test_xone`.** In the setting of `pulls_xone` without $j$ and without the
  conditions on $U_{j-1}$ (an outcome $X$ of the stacks with values in $[0,1]$, a run of HY reading
  it, the rank `l10` for the runs on the sample space of the run), with $C_0$, $n_\ell$ and a rank
  `l4` with the properties of `divergence_tail_xone`, a batch $\ell\ge$ `l4`, and $E_\ell$ the union
  of: some arm $c$ and count $n\ge1$, $n\ge u_j$, with $|\hat m_{c,n}-\mathbf m_c|>\varepsilon$;
  some $n\in[1,u_j]$ with $n\,\mathcal K_{\inf}(\hat\nu_{a^\star,n},\mathbf m^\star-\Delta+
  \varepsilon)\ge(1-4\delta)\log t_j$; some $1\le n\le n'\le u_j$ with $n\,\mathcal
  K_{\inf}(\hat\nu_{a,n},\mathbf m^\star+\varepsilon)\ge(1-4\delta)\log t_j$ and $\hat
  m_{a,n'}\ge\mathbf m^\star-3\varepsilon$ (each for $j=\ell$ and $j=\ell+1$); some arm $c$ and
  count $n\ge1$ with $U_{\ell-1}\le2n$ and $|\hat m_{c,n}-\mathbf m_c|>\gamma_\ell d_a(1-\mathbf
  m^\star)/64$; some count $n\ge n_\ell$ with $\mathcal K_{\inf}(\hat\nu_{a,n},\mathbf m^\star)<d_a-
  \gamma_\ell d_a/32$ or $>d_a+\gamma_\ell d_a/32$; and $h$ HY's threshold at $t_\ell$
  ($(1-\gamma_\ell)x_{\ell-1}^2$ times $\log t_1$ if $\ell=1$, otherwise times HY's consistency
  level at $t_\ell$ with the net sizes $U_\ell$, $U_{\ell-1}$): if $X\notin E_\ell$, then $a$ is
  neither HY's leader at $t_\ell$ nor its reference (net size $U_\ell$), its test divergence $\hat
  K$ at $t_\ell$ is at least $\varepsilon^2/8$, $\hat K>0$ and $N_a(t_\ell)\hat K\ge h$.
  *Differences with `lem:amb` (first sentence):* the rank unfolded; every outcome and every run on
  it (modelling decision 22).
- **`consistency_test_sum_xone`.** In the setting of `divergence_tail_xone` (independent stacks
  with $X_{c,k}\sim\nu_c$, ranks `lW`, `l10`, `l4`), with $E_\ell$ as above: the sum over the
  batches $\ell\ge1$ with $s_\ell<t_{\ell+1}$ and $\ell\ge$ `l4` of $(U_{\ell+1}+K+16\bar y\log
  t_\ell/\varepsilon^2)\,\mathbb P(E_\ell)$ is finite. *Differences with `lem:amb` ("Moreover"):*
  the rank unfolded; the series in `ℝ≥0∞` (modelling decision 22).
- **`decomposition_xone`.** In the setting of `consistency_test_xone` without $\ell$ and $h$, with
  $D'_\varepsilon$, $C_\varepsilon$ as in `control_xone` and $C_1=2/d_a+4c^\star/d_a^2$: for every
  $L\ge$ `l4` $+1$, $N_a(t_L)$ is at most $\log t_L/d_a+C_1\varepsilon\log t_L+t_{\texttt{l4}}+K$,
  plus the sum over $j\in[\texttt{l4}+1,L]$ of $t_j-t_{j-1}$ times the number of the three events
  "a mean deviates at a count $\ge u_j$", "$a^\star$ explored", "$a$ explored then climbs" (at
  $j$) that hold at $X$, plus $C_\varepsilon\sum_{m=1}^{t_L}m\,\mathbf 1(\mathcal
  K_{\inf}(\hat\nu_{a,m},\mathbf m^\star-2\varepsilon)\le D'_\varepsilon)$, plus the sum over
  $\ell\in[\texttt{l4},L-1]$ with $\ell\ge1$ and $s_\ell<t_{\ell+1}$ of $(U_{\ell+1}+K+16\bar y\log
  t_\ell/\varepsilon^2)\mathbf 1(X\in E_\ell)$. *Differences with `lem:decompC`:* the rank
  unfolded, $\ell_5=$ `l4` $+1$; every outcome and every run on it (modelling decision 22).
- **`change_of_measure_stack`.** Let `alg` be batched on the grid and consistent at the batch ends
  on `unitBandits`, $\nu$ an instance, $a$ an arm of positive gap, $G$ a law on $[0,1]$ of mean
  $\max_b\mathbf m_b$ equal to $h\,\nu_a+c\,\delta_1$ with $e^{-C}\le h\le e^C$ $\nu_a$-a.s.,
  $s\in(0,1)$, $\rho^-=(1-s)G+s\delta_0$, $\rho^+=(1-s)G+s\delta_1$, and $\ell\ge2$. Let `σ` be a
  strategy on the points $(U,X)$ (a sequence in $[0,1]$, stacks) whose action at the round $r$
  and the history $h$ is a function of $U_r$ alone, with image of the uniform law equal to the
  policy of `alg` at $h$. Let $n_0$, $N$ be the counts of $a$ after $t_{\ell-1}$ and $t_\ell$
  rounds of `σ`, $Q$ the image of (the law of $(U,X)$ on $\nu$) $\otimes G^{\otimes\mathbb N}$ by
  "keep the first $n_0$ values of the stack of $a$, then put $Y$",
  $S_1^\rho=\sum_{j<n_0}\log\frac{d\nu_a}{d\rho}(X_{a,j})$ and
  $S_2^\rho=\sum_{n_0\le j<N}\log\frac{dG}{d\rho}(X_{a,j})$. Then, for both $\rho$ and every set $F$
  determined by $U$ and the first $t_\ell$ pairs (action, reward) of `σ`,
  $\int_F e^{-(S_1^\rho+S_2^\rho)}\,dQ$ is at most the probability of $F$ under the law of $(U,X)$
  on $\nu$ with $\nu_a$ replaced by $\rho$; and every set determined by $U$ and the first
  $t_{\ell-1}$ pairs has the same probability under $Q$ as under the law of $(U,X)$ on $\nu$.
  *Differences with `lem:com`:* the realization is any round-by-round realization of the learner
  (the paper's is one), without the properties of `lem:stacks`(iii); 0-based rounds and stack
  indices (modelling decision 23).
- **`typical_values`.** In the setting of `change_of_measure_stack`, let $D>0$ be such that, for
  both $\rho$, $\log\frac{d\nu_a}{d\rho}$ ($\nu_a$-a.s.) and $\log\frac{dG}{d\rho}$ ($G$-a.s.) take
  their values in intervals $[l,l+D]$, and let $\varepsilon_H>0$. For every $b>0$, the
  $Q$-probability that, for some $\rho\in\{\rho^-,\rho^+\}$,
  $S_1^\rho>n_0(\mathrm{KL}(\nu_a,\rho)+\varepsilon_H)+b$ or
  $S_2^\rho>(N-n_0)(\mathrm{KL}(G,\rho)+\varepsilon_H)+b$ is at most
  $4e^{-4\varepsilon_Hb/D^2}/(1-e^{-2\varepsilon_H^2/D^2})$, and this bound tends to $0$ as
  $b\to\infty$. *Differences with `lem:typ`:* as for `change_of_measure_stack`; $D_G$ any valid
  constant, positive (modelling decision 23).

## Open problems

- **`lem:distinct`(ii) when $M_x<0$** (statements pull request, 2026-12-02). As printed, (ii) fails
  when no batch $j\in[2,L]$ has $P(j)$ and $n_j(a)>0$ (the hypothesis is then empty and the sum
  is $0$) and $M_x<0$. $M_x$ bounds counts in every use, so the frozen statement
  `distinct_counts` adds $M\ge0$; the paper's proof is unchanged. Closed (statements pull request,
  2026-12-03): erratum E1, revised in version 5 of the paper (2026-12-03), whose (ii) opens with
  "Let $M_x\ge0$"; `distinct_counts` matches it, so no frozen statement changes.

- **Rational and real suprema in HY's $\mathcal K_{\inf}$.** `HY.pseudoKinf` takes the dual
  supremum over rational $\lambda$ (the paper's remark in `def:kinf`). Its equality with the real
  supremum for rewards in $[0,1]$ and a level $\mu\in[0,1)$ is proved (prove, 2026-11-18:
  `HY.pseudoKinf_eq_iSup_real`, `flem:rational-sup`); its equality with the primal `dInf` of the
  pseudo-empirical law is not proved (the upper bound uses only the dual formula). It does not
  affect the statements' meaning on runs, whose rewards lie in $[0,1]$ almost surely.
- **Theorem `thm:lower`(ii) is not frozen with its own hypothesis $x>1$** (modelling decision 9).
  If a separate statement is wanted, its satisfiability witness can only come after
  `hy_isConsistent` is proved, from HY on the grid $\mathsf D_2$ ($x=2$).
- **Proof-internal definitions** (`def:stacks`, `def:empkinf`, `def:tilt`, `def:Q`,
  `def:backlog`, `def:water`, `def:constA`, `def:ranksA`, `def:H`, `def:constC`,
  `def:ranksC`, `def:amb`, `def:high`, `def:hy-vocab`) are not defined (`def:evA` and `def:evC`
  are, since 2026-12-08 and 2026-12-09; `def:tilt` and `def:Q` are written inline in the
  statements that use them, decisions 14 and 23, and `def:stacks` there is P003's source space):
  proof pull requests add only lemmas and theorems, so `prove` will either write them inline or
  ask for a statements pull request.
- **Lemmas `lem:twobatches`(i), `lem:tilts`, `lem:com`, `lem:typ` and the Lean route to
  `lem:twobatches`(ii)** (prove, 2026-11-17). The Lean proof of `lem:twobatches`(ii)
  (`formalisation.tex`, `flem:twobatches`) does not use the boundary tilts, the tilted measure or
  the typical values: it uses a one-sided change of measure (`flem:com-one-sided`:
  $\rho^-\ge(1-s)\rho^+$ costs a factor $1-s$ per pull of $a$ in batch $\ell+1$) and
  multiplicative data processing (`flem:dp`); no concentration is needed. The paper uses part (i)
  only to prove part (ii). Since every result of the paper is frozen, `lem:twobatches`(i) and
  `lem:tilts` are frozen since 2026-12-03, `lem:com` and `lem:typ` since 2026-12-10 (modelling
  decision 23), and each needs its own proof (`lem:typ` proved 2026-12-10, `lem:com` 2026-12-11:
  `typical_values`, `change_of_measure_stack`).
- **All the results of the paper are frozen** (statements pull request, 2026-12-10): `lem:com`
  and `lem:typ` were the last ones (`lem:amb`, `lem:decompC` were frozen earlier on 2026-12-10,
  modelling decision 22). Two claims inside them were still missing, the explicit remainder of
  `prop:fixedC` and `thm:lower`(i) on every grid (SC1, SC2): frozen on 2026-12-23 (modelling
  decision 24).
- **`lem:stacks` and LML's array model** (statements pull request, 2026-12-08). LML's array model
  realizes `lem:stacks`(i) but need not satisfy (iii) pointwise for a batched learner; the frozen
  `stacks_realization` keeps the paper's existential realization (modelling decision 19). `prove`
  needs a realization whose action at round $n$ is a measurable function of the policy's value and
  of $U_n$ (for instance the inverse distribution function on the finite set of arms), not LML's
  `algFunction`.
