# Blueprint of P004-imed-finite-variance

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The formalisation is split (AGENTS.md §6.1; role `formalize-statements`, Size): the first statements
pull request adds the definitions with their checks and catalogue entries, and no frozen statement;
the next ones freeze every result of the paper, in the order of the table below. The second one
freezes the four main results (`thm:main`, `cor:optimal`, `thm:counter`, `cor:pareto`); the third
one the properties of $\mathcal K_{\inf}$ (Appendix `sec:dual`) and the three tools of the proof of
`prop:key` that use no run (`lem:bennett`, `lem:grid`, `lem:goodpart`); the fourth one the
remaining lemmas and the proposition (`lem:three-moments`, `lem:sup`, `prop:key`, `lem:decomp`,
`lem:termA`, `lem:termB`, `lem:termC`, `lem:moments`, `lem:jump`, `lem:explore`, `lem:pairs`),
after which every result of the paper has its frozen statements.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:model | definition | Incognita.StochasticBandits.semiBoundedLaws, Incognita.StochasticBandits.semiBoundedMomentLaws | new (`Incognita/StochasticBandits/SemiBounded.lean`); $\mathcal M_r$ = `semiBoundedMomentLaws r \ {Measure.dirac 1}`; arms, instances, means, $m^\star$, $\Delta_a$ reused (LML: `Kernel α ℝ`, `(ν a)[id]`, `gap ν a`) |
| def:kinf | definition | LMLExplore.Bandits.dInf, InformationTheory.klDiv | reused: $\mathcal K_{\inf}(P,\mu;\mathcal D)$ = `dInf D P μ` (strict inequality, `inf ∅ = ∞`), $\mathcal K_{\inf}(P,\mu)$ = `dInf semiBoundedLaws P μ`; the empirical law $\hat P[x_{1:s}]$ is written `(s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l)`, as in P000 |
| def:run | definition | Learning.Algorithm, Learning.trajMeasure, Learning.Environment.bandit, Learning.pullCount, Bandits.regret | reused (LML), as in P007; the samples $X_{a,s}$ are LML's `rewardByCount A R a s` (the array model, law `⨂ (a, m), ν a`: `hasLaw_rewardByCount_infinitePi`) |
| def:classes | definition | LMLExplore.Bandits.IsConsistent, Incognita.StochasticBandits.IsUniformlyFastConvergent | reused (LMLExplore; P007) |
| def:imed | definition | Incognita.StochasticBandits.IsIMED, Incognita.StochasticBandits.imedIndex, Incognita.StochasticBandits.imedDiv, Incognita.StochasticBandits.imedKinf, Incognita.StochasticBandits.imedBestMean, Incognita.StochasticBandits.imedProd, Incognita.StochasticBandits.imed | new (`Incognita/StochasticBandits/IMED.lean`); "IMED with any tie rule" is `IsIMED alg`; `imed` is one instance (planned roadmap name) |
| def:rate | definition | Incognita.StochasticBandits.dualObjective, Incognita.StochasticBandits.dualMaximiser, Incognita.StochasticBandits.chernoffRate | new; $\mathcal K_i$ and $\tilde\Lambda_i(\delta)$ written inline in the statements |
| def:dev | definition | Incognita.StochasticBandits.devWeight, Incognita.StochasticBandits.devFunctional | new |
| thm:main | frozen | Incognita.Statements.P004.main_constants | the constants: $0<\mathcal K_i<\infty$, and $\tilde\Lambda_i(\delta)>0$, $\Gamma(\nu_j,m^\star-\delta)<\infty$ for every admissible $\delta$; proof: Incognita.P004.main_constants (from dual_max, subopt_chernoff, and prop:key: Incognita.P004.devFunctional_lt_top) |
| thm:main | frozen | Incognita.Statements.P004.imed_pullCount_le | the finite-time bound; proof: Incognita.P004.imed_pullCount_le (`Incognita/P004/UpperBound.lean`, in LML's array model via `LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit` and `lintegral_pullCount_eq_arrayMeasure`) |
| cite:HT15-thm3 | cited | (not frozen) | compared with, not used |
| cite:GMS19-thm1 | cited | (not frozen) | used by cor:optimal and cor:pareto; LMLExplore has the consistent form (`eventually_mul_log_le_integral_pullCount_of_isConsistent`); the uniformly fast convergent form follows, since with finitely many arms a uniformly fast convergent learner is consistent (Incognita.StochasticBandits.IsUniformlyFastConvergent.isConsistent), from LMLExplore's `eventually_mul_log_le_integral_pullCount_of_isConsistent` (counts) and `eventually_mul_log_le_integral_regret_of_isConsistent` (regret); on $\mathcal M_r$, the first claim of `ufc_lower_bound`: Incognita.P004.ufc_lower_bound_pullCount (its second claim also needs lem:class) |
| cor:optimal | frozen | Incognita.Statements.P004.imed_limsup | (a); proof: Incognita.P004.imed_limsup (`Incognita/P004/Optimal.lean`, from `imed_pullCount_le`) |
| cor:optimal | frozen | Incognita.Statements.P004.best_mean_lt_one | (b), every instance of $\mathcal M_r^\alpha$ has $m^\star<1$; proof: Incognita.P004.best_mean_lt_one (from Incognita.P004.integral_id_lt_one_of_ne_dirac; $r\ge2$ unused) |
| cor:optimal | frozen | Incognita.Statements.P004.imed_isConsistent | (b), consistent and uniformly fast convergent on $\mathcal M_r$; proof: Incognita.P004.imed_isConsistent (`Incognita/P004/Optimal.lean`, from `imed_limsup`, `best_mean_lt_one`, `semiBoundedMomentLaws_anti`, and `IsUniformlyFastConvergent.isConsistent`) |
| cor:optimal | frozen | Incognita.Statements.P004.imed_tendsto_pullCount | (b), the limit of $\mathbb E N_i(T)/\log T$ and $\mathcal K_{\inf}(\nu_i,m^\star)=\mathcal K_{\inf}(\nu_i,m^\star;\mathcal M_r)$; proof: Incognita.P004.imed_tendsto_pullCount (`Incognita/P004/Optimal.lean`, pairing `imed_limsup` with `ufc_lower_bound_pullCount` via `imed_isConsistent` and `kinf_moment_class`) |
| cor:optimal | frozen | Incognita.Statements.P004.imed_tendsto_regret | (b), the limit of $R_T/\log T$; proof: Incognita.P004.imed_tendsto_regret (`Incognita/P004/Optimal.lean`, from `imed_tendsto_pullCount` and `integral_regret_eq_sum_gap_mul_integral_pullCount`) |
| cor:optimal | frozen | Incognita.Statements.P004.ufc_lower_bound | (b), the lower bounds for the learners uniformly fast convergent on $\mathcal M_r$ (Theorem `cite:GMS19-thm1` on $\mathcal M_r$, and the regret form); witness conditional, see Open problems; proof: Incognita.P004.ufc_lower_bound (counts: Incognita.P004.ufc_lower_bound_pullCount; regret: LMLExplore's `eventually_mul_log_le_integral_regret_of_isConsistent` with Incognita.P004.kinf_moment_class) |
| thm:counter | frozen | Incognita.Statements.P004.counter_power | (i); proof: Incognita.P004.counter_power (`Incognita/P004/Counterexample.lean`, in LML's array model using `jump_index_le`, `sum_sub_sum_min_le_fold_max`, `indepFun_snd_apply_pullCount_ge`, `min_div_exp_le_pullCount_of_jump`, and `dichotomy_pullCount_half`; `hm0`, `hm1`, `hq2`, `hy₀` unused) |
| thm:counter | frozen | Incognita.Statements.P004.counter_square | (ii), with the value of $\mathcal K_{\inf}(\delta_0,m(P))$; proof: Incognita.P004.counter_square (`Incognita/P004/CounterexampleSquare.lean`, from `tendsto_measureReal_pullCount_ge`, `dichotomy_pullCount_half`, `min_div_exp_le_pullCount_of_jump`, `sum_sub_sum_min_le_fold_max`, `indepFun_snd_apply_pullCount_ge`, `integral_indicator_min_ge`, `integral_indicator_neg_le`, Mathlib's `AntitoneOn.integral_le_sum_Ico` and `sum_Ioo_inv_sq_le`, and `kinf_dirac_zero`) |
| cor:pareto | frozen | Incognita.Statements.P004.pareto_law | the law $P_{q,\varpi}$ (`Incognita.StochasticBandits.paretoLowerLaw q ϖ`): in $\mathcal S$, its mean, its moments; proof: Incognita.P004.pareto_law (moments: Incognita.P004.integrable_abs_rpow_paretoLowerLaw_iff) |
| cor:pareto | frozen | Incognita.Statements.P004.pareto_regret_power | (a), the regret bound; proof: Incognita.P004.pareto_regret_power (`Incognita/P004/Pareto.lean`, from `counter_power`, `pareto_law`, `paretoLowerLaw_real_Iic_neg`, and `integral_regret_two_arm_dirac_zero`) |
| cor:pareto | frozen | Incognita.Statements.P004.imed_not_isConsistent | (a), not consistent on $\mathcal S_{1+p}$; proof: Incognita.P004.imed_not_isConsistent (`Incognita/P004/Pareto.lean`, from `pareto_regret_power` with $q=(3+p)/2$) |
| cor:pareto | frozen | Incognita.Statements.P004.pareto_square | (b); proof: Incognita.P004.pareto_square (`Incognita/P004/Pareto.lean`, from `counter_square`, `pareto_law`, `paretoLowerLaw_real_Iic_neg`, `integral_regret_two_arm_dirac_zero`, `dInf_semiBoundedLaws_dirac_zero`, and `{0, 1}` mixtures via `Incognita.klDiv_le_ofReal_neg_log_smul_add_smul`) |
| cor:pareto | frozen | Incognita.Statements.P004.pareto_example_class | (b), the example $\mathcal C=\bigcap_{r<2}\mathcal S_r$; proof: Incognita.P004.pareto_example_class |
| lem:three-moments | frozen | Incognita.Statements.P004.three_moments | both claims (the comparison of the sums, and the divergence); proof: Incognita.P004.three_moments (`Incognita/P004/ThreeMoments.lean`). The Lean proof does not use Bonferroni's inequality or the weak law: the rewards are at most $1$, so one sample $X_l\le\mu-(1-\mu)n$ with $l<n$ gives $\bar X_n\le\mu$, hence $\Prob(\bar X_n\le\mu)\ge1-(1-p_n)^n$ by independence (Incognita.P004.one_sub_pow_le_measure_mean_le), with $p_n=P(X\le\mu-(1-\mu)n)$; Markov gives $np_n\le M=\E(X-\mu)^-/(1-\mu)$ (Incognita.P004.natCast_mul_measureReal_Iic_le), and Bernoulli $np\le(1+M)(1-(1-p)^n)$ (Incognita.P004.mul_le_one_add_mul_one_sub_pow, Incognita.P004.sq_mul_measure_Iic_le); finally $\sum_nn^2p_n=\infty$ by a pointwise floor bound $(x^-)^3\le4\lvert\mu\rvert^3+48c^3(1+\sum_nn^2\ind\{x\le\mu-cn\})$ (Incognita.P004.tsum_sq_mul_measure_Iic_eq_top) |
| lem:sup | frozen | Incognita.Statements.P004.imed_count_index_le | (a), almost surely in LML's array model (decision 14); proof: Incognita.P004.imed_count_index_le (`Incognita/P004/Terms.lean`: $t\mapsto N_i(t)$ injects the rounds into $\{1,\dots,\lfloor e^x\rfloor\}$, since $\log N_i(t)\le I_i(t)=I^\star(t)\le x$; the count over all rounds is bounded through its finite subsets; $\nu\in\mathcal S^\alpha$ unused) |
| lem:sup | frozen | Incognita.Statements.P004.imed_count_bestMean_le | (b), idem; the finite-horizon pathwise bound is already proved in `Incognita/P004/UpperBound.lean` as `Incognita.P004.card_filter_bestMean_le_le_iSup_devWeight` (directly at the last counted round `t₀`, without forming the random level `M`), the statement over all rounds `t ≥ K` follows by letting `T → ∞`; proof: Incognita.P004.imed_count_bestMean_le (`Incognita/P004/Terms.lean`, from `card_filter_bestMean_le_le_iSup_devWeight` on every finite subset of the rounds) |
| prop:key | frozen | Incognita.Statements.P004.gamma_lt_top | finiteness; already proved, for `main_constants`, as Incognita.P004.devFunctional_lt_top (same hypotheses and claim). Decomposition: the pointwise split Incognita.P004.devWeight_le_split (`lem:dualfacts`(c), `lem:grid`, `lem:goodpart`); every number `k ≥ 1` of big jumps with a large good part is handled by independence with the constant `k(1/β + 2/δ)` (Incognita.P004.lintegral_bigJumps_eq, Incognita.P004.sum_choose_mul_pow_le, Incognita.P004.tsum_lintegral_bigJumps_lt_top), so the event `E1_s` and Chebyshev's inequality are not needed; a small good part by Bennett (Incognita.P004.measure_goodPart_lt_le) and Hölder (Incognita.P004.lintegral_indicator_prod_le, Incognita.P004.lintegral_smallGood_le); proof: Incognita.P004.gamma_lt_top (`Incognita/P004/Elementary.lean`, `devFunctional_lt_top`) |
| prop:key | frozen | Incognita.Statements.P004.gamma_le_bound | the explicit bound (`eq:gammabound`) that the proposition announces, for every exponent `γ ∈ (1, 2]` of Step 1 of its proof (the proof of `devFunctional_lt_top` does not track the constants, so this one follows the paper's events). Decomposition: the pointwise split Incognita.P004.devWeight_le_split_explicit (`E1_s`, `E2_s` through the grid bound $A_s$; `E3_s` with the constant $C_1$; `E4_s` with $2/\delta$, using $\bar X_s\le\mu$); Step 3 Incognita.P004.tsum_lintegral_ite_le_max; Step 4 Incognita.P004.lintegral_bigJumps_Ico_eq, Incognita.P004.sum_choose_mul_pow_le_C₂, Incognita.P004.tsum_lintegral_bigJumps_Ico_le; Step 5 Incognita.P004.measure_card_bigJumps_le (union bound and Chebyshev); Step 6 Incognita.P004.measure_goodPart_lt_le_of_le (Bennett with the variance); the Hölder bound on $A_s1_E$ is Incognita.P004.lintegral_indicator_gridSum_le, with the factor $2s+1$ instead of $(2s+1)^{1/\gamma}$ (the paper then uses $(2s+1)^{1/\gamma}\le3s$, which $2s+1\le3s$ also gives), and the two regimes of $s$ and their sum are Incognita.P004.lintegral_indicator_gridSum_le_bound, Incognita.P004.tsum_bound_le; $\gamma\le2$ is not used; proof: Incognita.P004.gamma_le_bound (`Incognita/P004/KeyExplicit.lean`) |
| cite:HT15-thm2 | cited | (not frozen) | its empirical form is lem:dualfacts(c) |
| lem:dualfacts | frozen | Incognita.Statements.P004.kinf_mono | (a); proof: Incognita.P004.kinf_mono |
| lem:dualfacts | frozen | Incognita.Statements.P004.kinf_eq_zero_or_top | (b); proof: Incognita.P004.kinf_eq_zero_or_top (mixtures with `δ_1`, Incognita.P004.le_of_forall_le_add_neg_log) |
| lem:dualfacts | frozen | Incognita.Statements.P004.kinf_empirical_dual | (c), the identity; with `imedKinf_eq_pseudoKinf` it identifies `imedKinf` with the primal $\mathcal K_{\inf}$ of the empirical law; proof: Incognita.P004.kinf_empirical_dual, from the dual formula on $[0,1]$ of P000 (`Incognita.BatchedBandits.dInf_unitLaws_eq_iSup_dual`) after the affine change of variable $y\mapsto(y-m)/(1-m)$, $m=\min(\mu,\min_l x_l)$ (Incognita.P004.dInf_empirical_eq_dInf_unitLaws, by data processing), not from cite:HT15-thm2 |
| lem:dualfacts | frozen | Incognita.Statements.P004.kinf_empirical_measurable | (c), measurability; proof: Incognita.P004.kinf_empirical_measurable (the maximum of `kinf_empirical_dual` as a supremum over the rational $\lambda$, as in the paper) |
| lem:dualfacts | frozen | Incognita.Statements.P004.kinf_dirac_zero | (d); already the library check `Incognita.StochasticBandits.dInf_semiBoundedLaws_dirac_zero` (its proof is one line); proof: Incognita.P004.kinf_dirac_zero |
| lem:optimizer | frozen | Incognita.Statements.P004.dual_max | (a); proof: Incognita.P004.dual_max: concavity from the supergradient inequality (Incognita.P004.concaveOn_dualObjective), continuity below `λ_max` by dominated convergence and at `λ_max` by Fatou's lemma with the pointwise monotone bound on each part of the logarithm (Incognita.P004.continuousWithinAt_dualObjective_right), a maximiser by compactness, and `max L = 𝒦_inf(P, μ)` from the identity at a maximiser of dual_log_integrable (not from cite:HT15-thm2); positivity from `D(λ) < 0` for a small `λ > 0` (Incognita.P004.exists_integral_sub_div_neg) |
| lem:optimizer | frozen | Incognita.Statements.P004.dual_maximiser | (b); proof: Incognita.P004.dual_maximiser, without the dual formula and without derivatives: the supergradient inequality `L(λ') ≤ φ(λ) - (λ' - λ) D(λ)` (Incognita.P004.dualObjective_le_tangent) and the continuity of `D(λ) = E_P[(X-μ)/(1-λ(X-μ))]` on `[0, λ_max)` (Incognita.P004.continuousOn_integral_sub_div) replace the derivative of Step 4; Fatou along `λ ↑ λ⋆` in both cases |
| lem:optimizer | frozen | Incognita.Statements.P004.dual_log_integrable | (c); proof: Incognita.P004.dual_log_integrable, with the identity `E V = 𝒦_inf(P, μ)` proved at the maximiser instead of taken from cite:HT15-thm2: weak duality by the variational formula of KL (Incognita.P004.ofReal_integral_log_le_dInf), and the law `G⋆ = g P + (1 - E_P g) δ_1` of the proof of lem:class (Incognita.P004.exists_mem_le_integral_id_klDiv_le) mixed with `δ_1` (Incognita.P004.dInf_le_ofReal_integral_log), from the first-order conditions of dual_maximiser |
| lem:shift | frozen | Incognita.Statements.P004.kinf_shift | proof: Incognita.P004.kinf_shift, by mixing a competitor at the level `μ'` with `δ_1` (primal), not by the dual formula of the paper |
| lem:subopt | frozen | Incognita.Statements.P004.subopt_chernoff | proof: Incognita.P004.subopt_chernoff; the bound at one $\eta\in[-1,0]$ (Incognita.P004.measure_kinf_le_le_of_mem_Icc) from lem:dualfacts(c) at $\lambda^\star$ (weak duality), Markov and independence, then the infimum over $\eta$ (Incognita.P004.measure_kinf_le_le_chernoffRate); positivity of the rate from the quadratic bound of Step 6 of the proof of lem:pa-assumptions(b) (Incognita.P004.le_chernoffRate), not by the dominated convergence of Step 4 |
| lem:class | frozen | Incognita.Statements.P004.kinf_moment_class | proof: Incognita.P004.kinf_moment_class, primal: a competitor $G\in\mathcal S$ is replaced by $(1-u)H+uP$, $H$ the truncation of $G$ moving its mass below $a$ to $1$ (Incognita.P004.truncate_mem_semiBoundedMomentLaws, Incognita.P004.dInf_moment_le_klDiv), not through the optimal law $G^\star$ of the dual formula (no Lemma `lem:optimizer`); $\mu<1$ unused |
| lem:pa-assumptions | frozen | Incognita.Statements.P004.kinf_time_uniform | (a); proof: Incognita.P004.kinf_time_uniform, Steps 1–4 on the canonical space `ℕ → ℝ` with the law `P^ℕ` of the sequence: the bets are e-variables (Incognita.P004.isEVar_bet), their products and the uniform mixture over `θ ∈ [0, 1]` (written as the uniform law of `(1 - θ, θ)` on the simplex, LMLExplore's `dirichletMeasurePi` of parameters `1`) are LMLExplore test supermartingales (`IsEVar.isTestSupermartingale_prod_piLT`, `isTestSupermartingale_lintegral`), Ville's inequality (`IsTestSupermartingale.measure_exists_le_le`) replaces Doob's; Step 3 is LMLExplore's bound for Cover's universal portfolio with the uniform prior, two assets (`portfolioWealth_const_le_choose_mul_portfolioWealth_dirichletMeasurePi_one`, through Incognita.P004.ofReal_div_le_lintegral_prod), as the paper's Idea says |
| lem:pa-assumptions | frozen | Incognita.Statements.P004.kinf_lower_deviation | (b); proof: Incognita.P004.kinf_lower_deviation, Steps 5–7: $C<\infty$ from $V^2e^{V^-/2}\le4e^V+8e^{-V}$ (Incognita.P004.devConst_lt_top, instead of $\lambda^\star\lvert X-\mu\rvert+16/e^2$), $C>0$ (Incognita.P004.devConst_pos), the quadratic bound (Incognita.P004.log_integral_exp_mul_le) and Incognita.P004.le_chernoffRate; only $P\in\mathcal S$ is used |
| lem:pa-assumptions | frozen | Incognita.Statements.P004.kinf_eq_inf_ge | (c); proof: Incognita.P004.kinf_eq_inf_ge (mixtures with `δ_1` and with `δ_0`; no case `G = δ_1`) |
| lem:decomp | frozen | Incognita.Statements.P004.imed_decomp | almost surely in LML's array model (decision 14); the pathwise bound is proved in `Incognita/P004/UpperBound.lean` as `Incognita.P004.pullCount_le_one_add_card_add_card`, and holds on the almost sure event of `Incognita.P004.ae_imedIndex_le_arrayMeasure`; proof: Incognita.P004.imed_decomp (`Incognita/P004/Terms.lean`; $T\ge1$ unused) |
| lem:termA | frozen | Incognita.Statements.P004.imed_termA | the pathwise bound, the expectation, and the finiteness under `ν_j ∈ 𝒮_2`; the first two are proved in `Incognita/P004/UpperBound.lean` (`Incognita.P004.card_filter_bestMean_le_le_iSup_devWeight`, integrated via `Bandits.ArrayModel.hasLaw_row_arrayMeasure` inside `imed_pullCount_le`), the third is `gamma_lt_top`; proof: Incognita.P004.imed_termA (`Incognita/P004/Terms.lean`; the expectation of the supremum is $\Gamma(\nu_j,\mu)$ by Incognita.P004.lintegral_iSup_devWeight_arrayMeasure; $T\ge1$ unused) |
| lem:termB | frozen | Incognita.Statements.P004.imed_termB | both inequalities, almost surely in the array model, with the sums over all `s ≥ 1`; `Incognita/P004/UpperBound.lean` has the step (`Incognita.P004.mul_dInf_le_ofReal_log_of_lt_bestMean`) and the composite bound over `1 ≤ s < T` (`Incognita.P004.card_filter_lt_bestMean_le`); proof: Incognita.P004.imed_termB (`Incognita/P004/Terms.lean`; the step $s\ge M_T\Rightarrow\mathcal K_{\inf}(\hat\nu_{i,s},m^\star)\le u_i$ is Incognita.P004.dInf_le_of_mul_dInf_le_log, shared with `card_filter_lt_bestMean_le`; $\Delta_i>0$ unused) |
| lem:termC | frozen | Incognita.Statements.P004.imed_termC | the positivity of the rate and `E T_C`, with `T_C` over all `s ≥ 1`; `Incognita/P004/UpperBound.lean` has the sum over `1 ≤ s < T` (`Incognita.P004.sum_measure_dInf_le_le`, from `subopt_chernoff` and `geom_sum_Ico_le_of_lt_one`); proof: Incognita.P004.imed_termC (`Incognita/P004/Terms.lean`: $T_C$ as a sum of indicators, its expectation the supremum of the sums of `sum_measure_dInf_le_le`; only $\delta>0$ is used, not $\delta<(1-m^\star)\mathcal K_i/2$) |
| lem:bennett | frozen | Incognita.Statements.P004.bennett | LMLExplore has Bennett's inequality (`ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_neg_mul_log_of_ae_le`), from which `prove` derives this form; proof: Incognita.P004.bennett |
| lem:grid | frozen | Incognita.Statements.P004.grid_max_le | proof: Incognita.P004.grid_max_le, factor by factor against the neighbouring grid point (Incognita.P004.one_sub_mul_le_of_le_half, Incognita.P004.one_sub_mul_le_of_half_le), not by the tangents of the paper |
| lem:moments | frozen | Incognita.Statements.P004.moments_exp_kinf | (a), both bounds; the proof of prop:key (`devFunctional_lt_top`) uses its own variants for `γ ≤ 2` (Incognita.P004.lintegral_rpow_one_sub_mul_le_one, Incognita.P004.lintegral_indicator_prod_le); proof: Incognita.P004.moments_exp_kinf (`Incognita/P004/MomentsDual.lean`: the pointwise bound `exp(γ s 𝒦_inf) ≤ e^γ ∑_{k ≤ 2s} ∏_l (1 - λ_k(X_l - μ))^γ` from `kinf_empirical_dual` and `grid_max_le`, Incognita.P004.exp_mul_dInf_empirical_le; its expectation under `P^ℕ` by independence and convexity, Incognita.P004.lintegral_gridSum_le) |
| lem:moments | frozen | Incognita.Statements.P004.moments_holder | (b), the existence of `γ ∈ (1, γ₀]` with `φ(γ) ≤ 1` and the Hölder bound for every such `γ`; proof: Incognita.P004.moments_holder (`Incognita/P004/MomentsDual.lean`: the exponent `γ = 1 + t(γ₀ - 1)` with an explicit `t`, from the weighted AM-GM inequality `φ(γ) ≤ (1-t)φ(1) + tφ(γ₀)` instead of the continuity of `φ`, Incognita.P004.exists_lintegral_rpow_le_one; Hölder's inequality applied to the measurable bound of (a) raised to the power `1/γ`, Incognita.P004.setLIntegral_exp_dInf_le) |
| lem:goodpart | frozen | Incognita.Statements.P004.goodpart_prod_le | proof: Incognita.P004.goodpart_prod_le (one variable: Incognita.P004.one_add_mul_mul_exp_neg_le); valid on the closed interval, no continuity step |
| lem:jump | frozen | Incognita.Statements.P004.jump_index_ge | with `y ≥ 0` and `log 0 = -∞` (`ENNReal.log`); the case `y > 0` is proved in `Incognita/P004/Counterexample.lean` as `Incognita.P004.jump_index_le` (from `kinf_empirical_dual` at $\lambda=1/s$ and $(1-1/s)^{s-1}\ge e^{-1}$, unified for $s\ge1$), in sequence form with the last point `x (s - 1) = -y`; proof: Incognita.P004.jump_index_ge (`Incognita/P004/Elementary.lean`; $y=0$ gives $-\infty$ on the left, $\mathcal K_{\inf}=\infty$ gives $+\infty$ on the right) |
| lem:explore | frozen | Incognita.Statements.P004.imed_explore | almost surely under `trajMeasure`, as the paper states; `Incognita/P004/CounterexampleSquare.lean` proves it almost surely in the array model for one $\varepsilon$, `Incognita.P004.ae_eventually_pullCount_ge` (using `log_sub_le_pullCount_of_empMean_le` and `strong_law_ae_real`, via a fixed upper threshold $m'\in(m,1)$ instead of the running supremum $\bar m_T$), and the weaker form in probability that the proof of thm:counter uses, `Incognita.P004.tendsto_measureReal_pullCount_ge` (dominated convergence); proof: Incognita.P004.imed_explore (`Incognita/P004/Explore.lean`: the array-model statement for the countably many $\varepsilon_n=1/(n+2)$, transferred to `trajMeasure` by the law of the trajectory, `Learning.IsAlgEnvSeq.map_trajectory`) |
| lem:pairs | frozen | Incognita.Statements.P004.max_ge_sum_sub_pairs | for `u : Fin n → ℝ`; the form with `u : ℕ → ℝ`, `range n` and `fold max 0` is proved in `Incognita/P004/Counterexample.lean` as `Incognita.P004.sum_sub_sum_min_le_fold_max` (by induction on $n$ using `max_add_min`, without sorting); proof: Incognita.P004.max_ge_sum_sub_pairs (`Incognita/P004/Elementary.lean`, from `sum_sub_sum_min_le_fold_max` for the extension of `u` by `0`) |

## Modelling decisions

1. **Laws and the model.** A law is a `Measure ℝ`. $\mathcal S$ is `semiBoundedLaws`: probability
   measures with `∀ᵐ x ∂P, x ≤ 1` (that is $P((-\infty,1])=1$) and `Integrable id P`. $\mathcal S_r$
   is `semiBoundedMomentLaws r`, with the moment condition `Integrable (fun x ↦ |x| ^ r) P`, which for
   this continuous function is the finiteness of $\mathbb E_P|X|^r$. $\mathcal M_r$ is not a new
   definition: `semiBoundedMomentLaws r \ {Measure.dirac 1}`. The roadmap's planned `momentLaws ε B`
   is another class ($\mathbb E_P|X|^{1+\varepsilon}\le B$, no upper bound on the rewards) and is not
   used here. Means are Bochner integrals `P[id]`, as in LMLExplore's `dInf` and LML's `gap`.
2. **$\mathcal K_{\inf}$** is LMLExplore's `dInf semiBoundedLaws P μ` (strict inequality on the mean,
   `inf ∅ = ∞`, in `ℝ≥0∞`); no new definition. On a class $\mathcal D$, `dInf D P μ`.
3. **Instances and learners**, as in P007: arms a `Fintype α` with `[Nontrivial α]` for $K\ge2$,
   `[MeasurableSpace α] [MeasurableSingletonClass α]`; an instance is `ν : Kernel α ℝ` with
   `[IsMarkovKernel ν]` and `∀ a, ν a ∈ semiBoundedLaws` ($\nu\in\mathcal S^\alpha$); a learner is an
   LML `Algorithm Unit α ℝ`, run by `trajMeasure alg (Environment.bandit ν)`; rounds from `0`, as in
   the paper; $N_a(T)$ is `pullCount IT.action a T`. The paper's uniform seed $U$ is the
   randomisation of LML's policies.
4. **IMED and its tie rules.** The paper's "IMED with any tie rule" is "every `alg` with
   `IsIMED alg`": after every history, the policy gives mass `1` to the arms of minimal
   `imedIndex`. The index is in `EReal`: `⊥` for an arm not yet pulled, so that IMED pulls every
   arm once before any arm twice, in an order chosen by the tie rule (the first $K$ rounds of
   Algorithm 1), and otherwise $N_a D_a + \log N_a\in[0,\infty]$, with $N\cdot\infty=\infty$ for
   $N\ge1$. $\hat m_a(t)$ is LML's `empMean'`, $\hat m^\star(t)$ is `imedBestMean` (the maximum over
   the arms), and $D_a(t)$ (`imedDiv`) is `0` for an empirical leader ($\hat m_a=\hat m^\star$,
   exact equality, as in the paper). `imed` (LMLExplore's index policy on `-imedIndex`) is one IMED
   learner (`isIMED_imed`).
5. **The empirical divergence of the index** (`imedKinf`) is written with the empirical dual
   formula of Lemma `lem:dualfacts`(c), not with `dInf` of the empirical law: `+∞` if
   $\mu\ge1$ (Lemma `lem:dualfacts`(b)), and for $\mu<1$ the supremum over the rational
   $\lambda\in[0,1/(1-\mu)]$ of `ENNReal.ofReal (log (∏ (1 - λ (x - μ))) / N_a)`, the product over
   the rewards of the arm in the history. Reason: a learner is a sequence of measurable maps
   (Definition `def:run`; the tie rule is measurable, Definition `def:imed`), and the non-vacuity of
   every frozen statement about IMED needs an IMED learner in Lean, hence a measurable index; the
   rational supremum makes the index measurable by construction (as P000's `HY.pseudoKinf`). For
   rewards at most `1` the product is a nonnegative polynomial in $\lambda$, so the rational
   supremum is its maximum on $[0,1/(1-\mu)]$, and truncating the logarithm at `0` changes nothing
   since the value at $\lambda=0$ is $0$; Lemma `lem:dualfacts`(c), to be frozen in the primal form,
   is exactly the identity `imedKinf = dInf semiBoundedLaws (empirical law) μ` on such histories, so
   the frozen statements about IMED are those of the paper once it is proved. The paper's own
   measurability argument (Lemma `lem:dualfacts`(c), "its maximum over $[0,1/(1-\mu)]$ equals its
   supremum over the countable set of rational $\lambda$") is the same construction.
   It is the formula of P000's `HY.pseudoKinf` with the weight `w₀ = 0` and the cutoff `n`:
   `imedKinf_eq_pseudoKinf` proves `imedKinf n h a μ = HY.pseudoKinf 0 h n a μ` for $\mu<1$ and
   rewards of `a` at most `1` (the closed endpoint $\lambda(1-\mu)=1$ adds nothing to the strict
   range of `pseudoKinf`). It is kept as its own definition because `pseudoKinf` is read at batch
   ends, with a weight `w₀` and a cutoff, which the paper's IMED does not have; the lemma ties the
   two. On a history where the arm has a reward above `1` the value is junk (the primal
   $\mathcal K_{\inf}$ would be $+\infty$, since $\hat\nu_a\not\ll Q$ for every $Q\in\mathcal S$);
   such histories are null under every bandit with arms in $\mathcal S$, so `IsIMED` is unaffected
   on the runs the paper considers.
6. **The dual function and $\lambda^\star$.** $L(\lambda)=\mathbb E_P\log(1-\lambda(X-\mu))$ takes
   values in $[-\infty,\infty)$ (Lemma `lem:optimizer`(a)); `dualObjective` writes it in `EReal` as
   the lower integral of the positive part of the logarithm minus that of its negative part, the
   negative part being `∞` where $1-\lambda(x-\mu)\le0$ (the paper's $\log0=-\infty$). A Bochner
   integral would give the junk value `0` when the negative part is not integrable, and
   `Real.log 0 = 0`. `dualMaximiser P μ` is a maximiser of `dualObjective P μ` on
   $[0,1/(1-\mu)]$ chosen by `Classical.choose` (the paper's "fixed once and for all"), and `0` if
   none exists (never under the hypotheses $P\in\mathcal S$, $m(P)<\mu<1$ of Definition
   `def:rate`, by Lemma `lem:optimizer`(a)).
7. **The rate** `chernoffRate P μ u` is the real supremum over the subtype `Set.Icc (-1) 0` of
   `η * u - log ∫ (1 - λ⋆ (x - μ)) ^ η ∂P` (not `⨆ η ∈ Set.Icc …`, whose empty inner suprema would be
   `0` in `ℝ`). `Real.rpow` gives `0 ^ η = 0` for `η < 0` where the paper has `+∞`; this happens
   only on a `P`-null set at a maximiser (Lemma `lem:optimizer`(b)), where the integrand has
   expectation at most `1`, and the supremum is bounded above by Jensen's inequality and Lemma
   `lem:optimizer`(c); these are the paper's hypotheses whenever $\tilde\Lambda$ is used. The paper's
   $\mathcal K_i=\mathcal K_{\inf}(\nu_i,m^\star)$ and
   $\tilde\Lambda_i(\delta)=\tilde\Lambda(\nu_i,m^\star,\mathcal K_i-\delta/(1-m^\star))$ will be
   written inline (with `(dInf semiBoundedLaws (ν i) m⋆).toReal`, finite by `thm:main`).
8. **The deviation functional.** `devWeight μ s x` is $w_s(x;\mu)$ for a sequence `x : ℕ → ℝ`
   indexed from `0` (the paper's $x_1,\dots,x_s$ are `x 0, …, x (s-1)`), in `ℝ≥0∞`, with
   $\exp(+\infty)=+\infty$ and $0\cdot\infty=0$ through the indicator of $\bar x_s\le\mu$.
   `devFunctional P μ` is $\Gamma(P,\mu)$: the lower integral `∫⁻` of `⨆ s, devWeight μ (s + 1) x`
   against Mathlib's `Measure.infinitePi fun _ : ℕ ↦ P` (the law of an i.i.d. sequence). The lower
   integral is the integral because $w_s$ is Borel (Lemma `lem:dualfacts`(c)). On a run, the
   sequence $X_{j,\cdot}$ of Lemma `lem:sup`(b) is `fun m ↦ rewardByCount A R j (m + 1) ω`, whose law
   is that product measure (LML's `hasLaw_rewardByCount_infinitePi`).
9. **Pareto lower tails.** $P_{q,\varpi}$ is `paretoLowerLaw q ϖ`:
   `ofReal (1 - ϖ) • δ_1 + ofReal ϖ • (paretoMeasure 1 q).map (fun v ↦ -v)`, the law of `V` being
   Mathlib's `ProbabilityTheory.paretoMeasure 1 q` (density $q v^{-q-1}$ on $[1,\infty)$, that is
   $P(V\ge v)=v^{-q}$).
10. **Planned forms of the statements** (next pull request): `liminf`/`limsup` of
    $\mathbb E N_i(T)/\log T$ in eventual form (`∀ c < L, ∀ᶠ T in atTop, …` and
    `∀ c > L, ∀ᶠ T in atTop, …`, the roadmap's convention); the bounds of `thm:main` in `ℝ`, with
    `Γ` through `ENNReal.toReal` after its finiteness; the "on every run" statements (`lem:sup`,
    `lem:decomp`, `lem:termA`, `lem:termB`) almost surely under `trajMeasure`, or on LML's array
    model with `rewardByCount`.
11. **Forms of the frozen main results** (second statements pull request). One statement per
    claim, grouped when the claims share their hypotheses: `thm:main` has two statements (the
    constants, and the finite-time bound), `cor:optimal` six, `thm:counter` two, `cor:pareto` four.
    The arms are `[Finite α]` when no sum over the arms appears (the linter
    `unusedFintypeInType`), `[Fintype α]` for the regret limits; `[Nontrivial α]` is the paper's
    $K\ge2$. An instance is `ν : Kernel α ℝ` with `[IsMarkovKernel ν]` (needed to form the run;
    it follows from the membership hypotheses) and `ν ∈ productClass (fun _ ↦ 𝒟)` for
    $\nu\in\mathcal D^\alpha$ (P007's `productClass`). $m^\star$ is `⨆ a, ∫ x, id x ∂(ν a)`, the
    term of LML's `gap`. The paper's two-arm instances (`thm:counter`, `cor:pareto`) are a type
    with two distinct arms `a₁ ≠ a₂` and no other, `a₁` the paper's arm $1$.
    $\mathcal K_i$ and $\Gamma$ enter the real expressions through `ENNReal.toReal`: each such
    statement concerns a case where the value is finite (`main_constants`, `best_mean_lt_one`),
    and for a lower bound a junk value would only weaken the claim. The `liminf`/`limsup` are in
    eventual form; the limits are Mathlib's `Tendsto` of a real sequence.
12. **Uniformity in the tie rule.** `thm:counter`(i) says that $T_0$ depends on $P$; its proof
    gives a $T_0$ depending on $\kappa$, $q$, $y_0$ and the tail of $P$ only. `counter_power`
    therefore puts `∃ T₀` before the learner. The other "for every large $T$" claims
    (`cor:pareto`(a)) and the `liminf`/`limsup` are stated for each learner, which is what the
    corollaries say.
13. **Forms of the frozen lemmas of the appendices** (third statements pull request).
    - *Items.* One statement per lettered item, except that the two halves of an item that share
      their hypotheses stay together (`lem:dualfacts`(b), `lem:subopt`); `lem:dualfacts`(c) has two
      statements, the identity and the measurability.
    - *Empirical laws.* The empirical law of $x_1,\dots,x_s$ is
      `(s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l)` for a sequence `x : ℕ → ℝ`
      indexed from `0`, exactly the form inside `devWeight` (decision 8), so that the lemmas apply
      to it without rewriting. It is Tau Ceti's `empiricalFiniteMeasure` of the first `s` points
      (`empiricalMeasureOfFintype_toMeasure`); the explicit sum is kept because `devWeight` already
      uses it. The measurability of `lem:dualfacts`(c), "Borel on $(-\infty,1]^s$", is stated on
      the subtype `{x : Fin s → ℝ // ∀ l, x l ≤ 1}` with the induced σ-algebra.
    - *i.i.d. samples.* "$X_1,X_2,\dots$ i.i.d. of law $P$" is a sequence `X : ℕ → Ω → ℝ` on any
      probability space, with `∀ n, HasLaw (X n) P ℙ` and `iIndepFun X ℙ` (Mathlib), so that the
      lemmas apply to LML's array model (`rewardByCount`, `hasLaw_rewardByCount_infinitePi`) as
      well as to `Measure.infinitePi`. Probabilities are the measure of the event in `ℝ≥0∞`
      (an upper bound on it is also one on the outer measure, so measurability of the event is not
      assumed), and real bounds enter through `ENNReal.ofReal`.
    - *Comparisons of $\mathcal K_{\inf}\in[0,\infty]$ with a real number* (`lem:subopt`,
      `lem:pa-assumptions`(a)–(b)) are written in `EReal`, where both embed: the event
      $\{\mathcal K_{\inf}(\hat P_s,\mu)\le u\}$ is then empty for $u<0$, and
      $n\mathcal K_{\inf}-\log(n+1)$ is `⊤` when the divergence is infinite, as in the paper.
      A finite $\mathcal K_{\inf}(P,\mu)$ (by `lem:optimizer`(a)) enters through `ENNReal.toReal`.
    - *The dual function.* `lem:optimizer` uses `dualObjective` (decision 6) for $L$, and a
      maximiser is any `λ⋆ ∈ [0, 1/(1-μ)]` with `L(λ) ≤ L(λ⋆)` on that interval, not only
      `dualMaximiser`. "Well defined with values in $[-\infty,\infty)$" is the finiteness of the
      lower integral of the positive part of the logarithm; concavity is the two-point inequality
      in `EReal`; continuity is `ContinuousOn` for the topology of `EReal`; "attains its maximum,
      equal to $\mathcal K_{\inf}(P,\mu)$" is `IsGreatest` of the image. Expectations of
      $1/(1-\lambda^\star(X-\mu))$ are lower integrals of `(ENNReal.ofReal …)⁻¹`, which gives
      $1/0=+\infty$. The variable $V=\log(1-\lambda^\star(X-\mu))$ uses `Real.log`, equal to the
      paper's $\log$ off a $P$-null set (`lem:optimizer`(b)).
    - *Maxima over $\lambda$* (`lem:grid`, `lem:goodpart`) are written pointwise, for every
      $\lambda$ in the interval (equivalent; the maximum need not be named), and the grid maximum as
      "there is a grid point $k\le2s$".
    - *Second moments* (`lem:bennett`, the constant $C$ of `lem:pa-assumptions`(b)) are lower
      integrals in `ℝ≥0∞`, which also say that they are finite; a Bochner integral would be `0`
      for a variable that is not square integrable.
14. **Forms of the remaining lemmas** (fourth statements pull request).
    - *Runs in the array model.* The lemmas "on every run" (`lem:sup`, `lem:decomp`,
      `lem:termA`, `lem:termB`) and `lem:termC` use the samples $X_{a,s}$ of Definition `def:run`
      directly (the row $X_{j,\cdot}$ in `lem:sup`(b), the empirical laws $\hat\nu_{i,s}$), which
      `trajMeasure` does not carry. They are stated in LML's array model, which is the paper's
      model of a run: the outcome `ω : Bandits.ArrayModel.ProbSpace α ℝ` is the pair of the
      uniform seeds and the reward array, $X_{a,s}$ is `ω.2 (s - 1) a`, the law is
      `Bandits.ArrayModel.arrayMeasure ν`, and `action alg t ω`, `hist alg ω t` are the arm and
      the history of round `t`. LMLExplore's `isAlgEnvSeq_bandit` and
      `lintegral_pullCount_eq_arrayMeasure` tie it to `trajMeasure` (as in the proof of
      `imed_pullCount_le`).
    - *"On every run" is "almost surely".* For a learner with `IsIMED alg`, the policy is a kernel
      concentrated on the minimisers of the index, so the drawn arm is a minimiser only almost
      surely, and the rewards are at most `1` only almost surely; the hypotheses are the paper's
      ($\nu\in\mathcal S^\alpha$, IMED with any tie rule) and the conclusion holds `∀ᵐ ω`. The
      quantifiers that the paper puts after "for every outcome" (`lem:sup`: the arms and the
      reals $x,\mu$) are inside the almost sure event.
    - *Counts.* A count of rounds $t\in\{K,\dots,T-1\}$ is the number of elements of a filter of
      `Finset.Ico K T` (`K = Fintype.card α`); a count over all $t\ge K$ or all $s\ge1$ (a set
      that may be infinite a priori) is `Set.encard`, in `ℕ∞ ⊆ ℝ≥0∞`. Expectations are lower
      integrals against `arrayMeasure ν`.
    - *`lem:explore`* concerns the counts $N_2(T)$ only, so it is stated under `trajMeasure`, as
      `counter_square`; its `liminf` is in eventual form inside the almost sure event.
    - *Exponentials and logarithms in $[-\infty,\infty]$.* $\exp(\gamma s\mathcal K_{\inf})$
      (`lem:moments`) is Mathlib's `EReal.exp` of the product in `EReal` (`exp(+∞) = +∞`), and
      $\log y$ with $\log0=-\infty$ (`lem:jump`) is `ENNReal.log (ENNReal.ofReal y)`.
    - *`prop:key`* has two statements: the finiteness, and the explicit bound (`eq:gammabound`)
      that the proposition announces, for every exponent $\gamma$ of Step 1 of its proof, with the
      constants as binders defined by hypotheses.
    - *`lem:termC`* is about $T_C$, a function of the reward array only: the learner and the
      horizon of the hypotheses of `lem:termB` are not arguments.

## Back-translations

Each frozen statement read from the Lean alone, then its differences with the paper's node.

**`main_constants`** (`thm:main`). For a finite type of at least two arms, a Markov kernel `ν` all
of whose laws are probability measures on $(-\infty,1]$ with a finite mean, with
$\sup_a\int x\,d\nu_a<1$, an arm `j` of gap $0$ whose law also has $\int|x|^2<\infty$, and an
arm `i` of positive gap: $0<\mathcal K_{\inf}(\nu_i,m^\star;\mathcal S)<\infty$, and for every
real $\delta$ with $0<\delta<(1-m^\star)\mathcal K/2$ (with $\mathcal K$ that divergence), the
rate `chernoffRate (ν i) m⋆ (𝒦 - δ/(1 - m⋆))` is positive and the deviation functional
`devFunctional (ν j) (m⋆ - δ)` is finite. Differences: none in content; $\delta$ is quantified in
the conclusion instead of being fixed in the text.

**`imed_pullCount_le`** (`thm:main`). Same instance, arms `i`, `j`, and $\delta$ in the same
range; for every learner whose policy, after every history, puts mass $1$ on the arms of minimal
IMED index, and every $T\ge1$: $\mathbb E N_i(T)\le1+\log T/(\mathcal K-2\delta/(1-m^\star))
+1/(1-e^{-\tilde\Lambda})+\Gamma(\nu_j,m^\star-\delta)$, with $\mathcal K$ and $\Gamma$ through
`toReal` (both finite by `main_constants`). Differences: none in content.

**`imed_limsup`** (`cor:optimal`(a)). Same instance and arms, any IMED learner, and any real
$c>1/\mathcal K$: eventually $\mathbb E N_i(T)\le c\log T$. Differences: the `limsup` in eventual
form; the hypotheses are those of `thm:main` without $\delta$, as in the paper.

**`best_mean_lt_one`** (`cor:optimal`(b)). For $r\ge2$ and a kernel all of whose laws lie in
`semiBoundedMomentLaws r` and differ from $\delta_1$: $\sup_a\int x\,d\nu_a<1$. Differences: none.

**`imed_isConsistent`** (`cor:optimal`(b)). For $r\ge2$, every IMED learner is consistent
(LMLExplore's `IsConsistent`) and uniformly fast convergent (`IsUniformlyFastConvergent`) on the
class of kernels with laws in $\mathcal S_r\setminus\{\delta_1\}$. Differences: none.

**`imed_tendsto_pullCount`** (`cor:optimal`(b)). For $r\ge2$, a Markov kernel with laws in
$\mathcal M_r$, an arm `i` of positive gap and an IMED learner: $\mathbb E N_i(T)/\log T\to
1/\mathcal K_{\inf}(\nu_i,m^\star)$, and $\mathcal K_{\inf}(\nu_i,m^\star;\mathcal S)=
\mathcal K_{\inf}(\nu_i,m^\star;\mathcal M_r)$ in $[0,\infty]$. Differences: none.

**`imed_tendsto_regret`** (`cor:optimal`(b)). Same setting without `i`: the expected LML regret
divided by $\log T$ tends to $\sum_{i:\Delta_i>0}\Delta_i/\mathcal K_{\inf}(\nu_i,m^\star)$.
Differences: $R_T$ is the expectation of $\sum_{t<T}\Delta_{A_t}$, equal to the paper's
$\sum_a\Delta_a\mathbb E N_a(T)$.

**`ufc_lower_bound`** (`cor:optimal`(b)). For $r\ge2$, every learner uniformly fast convergent on
$\mathcal M_r^\alpha$ and every Markov kernel of $\mathcal M_r^\alpha$: for every arm of positive
gap and every $c<1/\mathcal K_{\inf}(\nu_i,m^\star;\mathcal M_r)$, eventually
$c\log T\le\mathbb E N_i(T)$; and for every $c<\sum_{i:\Delta_i>0}\Delta_i/\mathcal
K_{\inf}(\nu_i,m^\star)$, eventually $c\log T\le\mathbb E R_T$. Differences: the "smallest possible
$\liminf$" sentence is read as this lower bound (its attainment is `imed_tendsto_regret`); "in
particular every consistent one" is not separate, since consistency implies uniform fast
convergence.

**`counter_power`** (`thm:counter`(i)). Two arms `a₁ ≠ a₂`, a Markov kernel with
$\nu_{a_1}\in\mathcal S$ of mean in $(0,1)$ and $\nu_{a_2}=\delta_0$, reals $1<q<2$, $\kappa>0$,
$y_0>0$ with $\kappa y^{-q}\le\nu_{a_1}((-\infty,-y])$ for $y\ge y_0$: there is $T_0$ such that
every IMED learner has $\kappa2^q/(64e^q)\,T^{2-q}\le\mathbb E N_{a_2}(T)$ for $T\ge T_0$.
Differences: $T_0$ is uniform in the tie rule (decision 12).

**`counter_square`** (`thm:counter`(ii)). Same two-arm instance with
$\kappa y^{-2}\le\nu_{a_1}((-\infty,-y])\le\kappa'y^{-2}$ for $y\ge y_0$, $0<\kappa\le\kappa'$:
$\mathcal K_{\inf}(\delta_0,m)=\log(1/(1-m))$ for the mean $m$ of $\nu_{a_1}$, and every IMED
learner has, for every $c<1/\log(1/(1-m))+\kappa/(4e)$, eventually $c\log T\le\mathbb E
N_{a_2}(T)$. Differences: the `liminf` in eventual form.

**`pareto_law`** (`cor:pareto`). For $q>1$ and $0<\varpi<(q-1)/(2q-1)$: `paretoLowerLaw q ϖ` is in
$\mathcal S$, its mean is $1-\varpi(2q-1)/(q-1)$, which lies in $(0,1)$, and for every real $r$,
$|x|^r$ is integrable under it if and only if $r<q$. Differences: $r$ ranges over all reals (the
paper gives no range; for $r\le0$ both sides hold).

**`pareto_regret_power`** (`cor:pareto`(a)). Two arms, $1<q<2$, $\varpi$ in the range, a Markov
kernel with $\nu_{a_1}=P_{q,\varpi}$ and $\nu_{a_2}=\delta_0$, and an IMED learner: eventually
$m\varpi2^qe^{-q}T^{2-q}/64\le\mathbb E R_T$, $m$ the mean of $\nu_{a_1}$. Differences: none.

**`imed_not_isConsistent`** (`cor:pareto`(a)). Two arms and $0<p<1$: no IMED learner is consistent
on the class of kernels with laws in $\mathcal S_{1+p}$. Differences: none.

**`pareto_square`** (`cor:pareto`(b)). Two arms, $0<\varpi<1/3$, $\nu=(P_{2,\varpi},\delta_0)$ and
an IMED learner: for every $c<m(1/\log(1/(1-m))+\varpi/(4e))$, eventually $c\log T\le\mathbb E R_T$;
and for every class $\mathcal C\subseteq\mathcal S$ containing $P_{2,\varpi}$ and every probability
law with $Q(\{0,1\}^c)=0$: $\mathcal K_{\inf}(\delta_0,m;\mathcal C)=\log(1/(1-m))$, and for every
$c<1/\mathcal K_{\inf}(\delta_0,m;\mathcal C)+\varpi/(4e)$, eventually $c\log T\le\mathbb E
N_{a_2}(T)$. Differences: the last sentence of (b) (comparison with the constant of the cited
Theorem `cite:GMS19-thm1`) is not a separate statement.

**`pareto_example_class`** (`cor:pareto`(b)). For $0<\varpi<1/3$:
$\bigcap_{r\in[1,2)}\mathcal S_r\subseteq\mathcal S$, it contains $P_{2,\varpi}$ and every
probability law with $Q(\{0,1\}^c)=0$. Differences: the paper's $\bigcap_{r<2}$ ranges over the
$r\ge1$ for which $\mathcal S_r$ is defined.

In the statements below, $\mathcal S$ is `semiBoundedLaws` (probability measures on $\mathbb R$
carried by $(-\infty,1]$ with a finite mean), $\mathcal K_{\inf}(P,\mu;\mathcal D)$ is
`dInf 𝒟 P μ` (the infimum of the relative entropies from $P$ to the laws of $\mathcal D$ of mean
above $\mu$, in $[0,\infty]$), and $\hat P_s$ is the uniform mixture of the Dirac masses at the
first $s$ points.

**`kinf_mono`** (`lem:dualfacts`(a)). For $P\in\mathcal S$ and $\mu'\le\mu$:
$\mathcal K_{\inf}(P,\mu';\mathcal S)\le\mathcal K_{\inf}(P,\mu;\mathcal S)$. Differences: none.

**`kinf_eq_zero_or_top`** (`lem:dualfacts`(b)). For $P\in\mathcal S$ and real $\mu$: if
$\mu<\int x\,dP$, or $\int x\,dP=\mu<1$, the divergence is $0$; if $\mu\ge1$ it is $\infty$.
Differences: none.

**`kinf_empirical_dual`** (`lem:dualfacts`(c)). For $\mu<1$, $s\ge1$ and a sequence whose first
$s$ terms are at most $1$: the divergence of their empirical law at $\mu$ is finite, and
$\exp(s\cdot\text{its real value})$ is the greatest value of $\lambda\mapsto\prod_{l<s}(1-\lambda
(x_l-\mu))$ on $[0,1/(1-\mu)]$. Differences: the points are indexed from $0$; the finiteness is
stated explicitly (it is implied by the paper's identity).

**`kinf_empirical_measurable`** (`lem:dualfacts`(c)). For $s\ge1$ and real $\mu$, the map from
$\{x\in\mathbb R^s: x_l\le1\ \forall l\}$ (induced σ-algebra) to $[0,\infty]$ sending $x$ to the
divergence of its empirical law at $\mu$ is measurable. Differences: none.

**`kinf_dirac_zero`** (`lem:dualfacts`(d)). For $0\le\mu<1$:
$\mathcal K_{\inf}(\delta_0,\mu;\mathcal S)=\log(1/(1-\mu))$. Differences: the standing $P$ of the
lemma, unused by (d), is absent.

**`dual_max`** (`lem:optimizer`(a)). For $P\in\mathcal S$ and $\int x\,dP<\mu<1$, with $L$ =
`dualObjective P μ` (positive part minus negative part of $\log(1-\lambda(x-\mu))$, in
$[-\infty,\infty]$): the positive part has a finite integral for every
$\lambda\in[0,1/(1-\mu)]$; $L(\lambda)\neq-\infty$ for $\lambda<1/(1-\mu)$; $L$ satisfies the
two-point concavity inequality on $[0,1/(1-\mu)]$ and is continuous there; the greatest value of
$L$ on that interval is $\mathcal K_{\inf}(P,\mu;\mathcal S)$, which is positive and finite.
Differences: "well defined" is read as the finiteness of the positive part (decision 13).

**`dual_maximiser`** (`lem:optimizer`(b)). Same $P,\mu$, and any $\lambda^\star\in[0,1/(1-\mu)]$
maximising $L$ there: $\lambda^\star>0$; $\int(1-\lambda^\star(x-\mu))^{-1}\,dP\le1$ in
$[0,\infty]$ (with $1/0=\infty$); $1-\lambda^\star(x-\mu)>0$ for $P$-almost every $x$; and the
integral is $1$ if $\lambda^\star<1/(1-\mu)$. Differences: none.

**`dual_log_integrable`** (`lem:optimizer`(c)). Same data: $\int e^{-V}\,dP\le1$, $V$ is
$P$-integrable and $\int V\,dP=\mathcal K_{\inf}(P,\mu;\mathcal S)$ (as a real), where
$V(x)=\log(1-\lambda^\star(x-\mu))$. Differences: `Real.log`, equal to $\log$ off a null set.

**`kinf_shift`** (`lem:shift`). For $Q\in\mathcal S$ and $\mu'<\mu<1$:
$\mathcal K_{\inf}(Q,\mu)\le\mathcal K_{\inf}(Q,\mu')+\log\frac{1-\mu'}{1-\mu}\le
\mathcal K_{\inf}(Q,\mu')+\frac{\mu-\mu'}{1-\mu}$ in $[0,\infty]$. Differences: none.

**`subopt_chernoff`** (`lem:subopt`). On a probability space, let $X_0,X_1,\dots$ be independent
with law $P\in\mathcal S$, $\int x\,dP<\mu<1$, $s\ge1$. For every real $u$, the probability that
the divergence at $\mu$ of the empirical law of $X_0,\dots,X_{s-1}$ is at most $u$ (compared in
$[-\infty,\infty]$) is at most $e^{-s\,\texttt{chernoffRate}(P,\mu,u)}$; and the rate is positive
for every $u<\mathcal K_{\inf}(P,\mu;\mathcal S)$. Differences: samples indexed from $0$.

**`kinf_moment_class`** (`lem:class`). For $r\ge1$, $P\in\mathcal S_r\setminus\{\delta_1\}$ and
$\mu<1$: $\mathcal K_{\inf}(P,\mu;\mathcal S_r\setminus\{\delta_1\})=\mathcal K_{\inf}(P,\mu;
\mathcal S)$. Differences: none.

**`kinf_time_uniform`** (`lem:pa-assumptions`(a)). For $X_0,X_1,\dots$ independent with law
$P\in\mathcal S_1\setminus\{\delta_1\}$ and every real $x$: the probability that some $n\ge1$ has
$n\,\mathcal K_{\inf}(\hat P_n,\int y\,dP)-\log(n+1)\ge x$ (in $[-\infty,\infty]$) is at most
$e^{-x}$. Differences: samples indexed from $0$.

**`kinf_lower_deviation`** (`lem:pa-assumptions`(b)). Same sequence, $\int x\,dP<\mu<1$, and
$C=\int V^2e^{\max(-V,0)/2}\,dP\in[0,\infty]$ with $V(x)=\log(1-\texttt{dualMaximiser}(P,\mu)
(x-\mu))$: $0<C<\infty$, and for $n\ge1$ and $0<d\le C/2$, the probability that
$\mathcal K_{\inf}(\hat P_n,\mu)\le\mathcal K_{\inf}(P,\mu)-d$ is at most $e^{-nd^2/(2C)}$.
Differences: $C$ is a binder with its definition as hypothesis.

**`kinf_eq_inf_ge`** (`lem:pa-assumptions`(c)). For $Q\in\mathcal S$ and real $\mu$:
$\mathcal K_{\inf}(Q,\mu;\mathcal S)$ equals the infimum of $\mathrm{KL}(Q,G)$ over
$G\in\mathcal S_1\setminus\{\delta_1\}$ with $\int x\,dG\ge\mu$. Differences: none.

**`bennett`** (`lem:bennett`). On a probability space, let $\xi_0,\dots,\xi_{s-1}$ be measurable,
independent, of integral $0$, with $\xi_l\le b$ a.s. for some $b>0$, and
$\sum_l\int\xi_l^2\le V$ (lower integrals) for some $V>0$. For $x>0$:
$\mathbb P(\sum_l\xi_l\ge x)\le(eV/(bx))^{x/b}$. Differences: the second moments as lower
integrals (decision 13).

**`grid_max_le`** (`lem:grid`). For $c>0$, $s\ge1$, $z\in\mathbb R^s$ with $z_l\le c$: for every
$\lambda\in[0,1/c]$ there is an integer $k\le2s$ with $\prod_l(1-\lambda z_l)\le
e\prod_l(1-\frac{k}{2cs}z_l)$. Differences: the inequality of maxima written pointwise.

**`goodpart_prod_le`** (`lem:goodpart`). For $c>0$, $s\ge1$, $z\in\mathbb R^s$ with $z_l\le c$,
a nonempty set $B$ of indices with $z_l<0$ on $B$, and $h>0$ with $\sum_{l\notin B}z_l\ge h$: for
every $\lambda\in[0,1/c]$, $\prod_l(1-\lambda z_l)\le\prod_{l\in B}\max\{1,|B|\,|z_l|/h\}$.
Differences: the bound on the maximum written pointwise.

In the run lemmas below, the arms are a finite type with at least two elements ($K$ of them), the
instance is a Markov kernel all of whose laws lie in $\mathcal S$, the learner is any LML learner
whose policy, after every history, puts mass $1$ on the arms of minimal IMED index, and the run is
LML's array model: an outcome is the pair (uniform seeds, reward array $X_{a,s}$, row $a$ read in
order), drawn from the product law in which the row of $a$ is i.i.d. of law $\nu_a$; $A_t$, the
history, $N_a(t)$, $\hat m^\star(t)$ (the largest empirical mean) and the index are those of this
run, rounds from $0$.

**`imed_count_index_le`** (`lem:sup`(a)). Almost surely, for every arm $i$ and real $x$: the
number of rounds $t\ge K$ with $A_t=i$ and $\min_aI_a(t)\le x$ is at most $e^x$ (in
$[0,\infty]$). Differences: "for every outcome" read as "almost surely" (decision 14).

**`imed_count_bestMean_le`** (`lem:sup`(b)). Almost surely, for all arms $i,j$ and every real
$\mu$: the number of rounds $t\ge K$ with $A_t=i$ and $\hat m^\star(t)\le\mu$ is at most
$\sup_{s\ge1}w_s(X_{j,\cdot};\mu)$, the row of $j$ of the reward array being the sequence.
Differences: "almost surely" (decision 14); the sequence indexed from $0$.

**`imed_decomp`** (`lem:decomp`). For an arm $i$, a real $\mu$ and $T\ge1$, almost surely
$N_i(T)\le1+|\{K\le t<T:A_t=i,\ \hat m^\star(t)\le\mu\}|+|\{K\le t<T:A_t=i,\ \hat m^\star(t)>\mu\}|$.
Differences: "almost surely".

**`imed_termA`** (`lem:termA`). For arms $i,j$, a real $\mu$ and $T\ge1$, with $T_A$ the first
count of `imed_decomp`: almost surely $T_A\le\sup_{s\ge1}w_s(X_{j,\cdot};\mu)$; the expectation of
$T_A$ under the law of the run is at most $\Gamma(\nu_j,\mu)$; and if $\nu_j\in\mathcal S_2$ and
$\mu<m_j$, then $\Gamma(\nu_j,\mu)<\infty$. Differences: "almost surely"; expectation as a lower
integral.

**`imed_termB`** (`lem:termB`). Assume moreover $m^\star<1$, an arm $i$ of positive gap and
$0<\delta<(1-m^\star)\mathcal K_i/2$ ($\mathcal K_i=\mathcal K_{\inf}(\nu_i,m^\star)$, through
`toReal`), and $T\ge1$. Almost surely: the number of rounds $K\le t<T$ with $A_t=i$ and
$\hat m^\star(t)>m^\star-\delta$ is at most the number of $s\ge1$ with
$s\,\mathcal K_{\inf}(\hat\nu_{i,s},m^\star-\delta)\le\log T$, which is at most
$\log T/(\mathcal K_i-2\delta/(1-m^\star))$ plus the number of $s\ge1$ with
$\mathcal K_{\inf}(\hat\nu_{i,s},m^\star)\le\mathcal K_i-\delta/(1-m^\star)$; here
$\hat\nu_{i,s}$ is the empirical law of the first $s$ entries of the row of $i$. Differences:
"almost surely"; the sums of indicators over $s\ge1$ written as numbers of elements.

**`imed_termC`** (`lem:termC`). Same instance, $i$, $\delta$ (no learner, no $T$): the rate
`chernoffRate`$(\nu_i,m^\star,\mathcal K_i-\delta/(1-m^\star))$ is positive, and the expectation
under the array law of the number of $s\ge1$ with
$\mathcal K_{\inf}(\hat\nu_{i,s},m^\star)\le\mathcal K_i-\delta/(1-m^\star)$ is at most
$1/(1-e^{-\text{rate}})$. Differences: the learner and $T$ of the hypotheses of `lem:termB` are
not arguments (they do not enter $T_C$).

**`gamma_lt_top`** (`prop:key`, finiteness). For $P\in\mathcal S_2$ and $\mu<m(P)$:
$\Gamma(P,\mu)<\infty$. Differences: none.

**`gamma_le_bound`** (`prop:key`, `eq:gammabound`). For $P\in\mathcal S_2$, $\mu<m(P)$, and every
$\gamma\in(1,2]$ with $\int((1-x)/(1-\mu))^\gamma\,dP\le1$: with $\delta,c,v,w,y_1,k_0,\beta,C_1,
C_2,s_1,s_3$ given by the formulas of Step 7 of the proof (moments as Bochner integrals, $k_0$ the
natural ceiling, sums over $3\le k<k_0$ and over the integers $1\le s<s_1$, $1\le s<s_3$),
$\Gamma(P,\mu)$ is at most the real number $2w/(\beta\delta)+C_2w^2/\beta^2+e\sum s(2s+1)+6es_1^3+
e\sum s(2s+1)+6es_3^3$. Differences: stated for every such $\gamma$ ("the exponent of Step 1").

**`moments_exp_kinf`** (`lem:moments`(a)). For $P\in\mathcal S$, $\mu<m(P)$, an i.i.d. sequence of
law $P$, every $s\ge1$: for every $\gamma\ge1$, $\mathbb E\exp(\gamma s\,\mathcal K_{\inf}(\hat
P_s,\mu))\le e^\gamma(2s+1)\max\{1,\varphi(\gamma)\}^s$ in $[0,\infty]$, and $\mathbb E\exp(s\,
\mathcal K_{\inf}(\hat P_s,\mu))\le e(2s+1)$. Differences: samples indexed from $0$; $\exp$ of
$[0,\infty]$-valued exponents through `EReal.exp`.

**`moments_holder`** (`lem:moments`(b)). Same data and $\gamma_0>1$ with $|x|^{\gamma_0}$
integrable: some $\gamma\in(1,\gamma_0]$ has $\varphi(\gamma)\le1$; and for every such $\gamma$,
every $s\ge1$ and every measurable event $E$,
$\int_E s\exp(s\,\mathcal K_{\inf}(\hat P_s,\mu))\,d\mathbb P\le e\,s(2s+1)^{1/\gamma}
\mathbb P(E)^{1-1/\gamma}$. Differences: none beyond the conventions of (a).

**`three_moments`** (`lem:three-moments`). For $P\in\mathcal S$, $\mu<m(P)$, an i.i.d. sequence of
law $P$ and $\int(x^-)^3\,dP=\infty$: $\sum_{s\ge1}s\,\mathbb P(\bar X_s\le\mu)\le\sum_{s\ge1}
\mathbb E\,w_s(X;\mu)$ and the left-hand side is $\infty$. Differences: samples indexed from $0$.

**`jump_index_ge`** (`lem:jump`). For $s\ge1$, reals $x_0,\dots,x_{s-2}\le1$ and $y\ge0$, with
$\hat Q$ the uniform mixture of the Dirac masses at $x_0,\dots,x_{s-2},-y$:
$\log y-1\le s\,\mathcal K_{\inf}(\hat Q,0)+\log s$ in $[-\infty,\infty]$, with $\log0=-\infty$.
Differences: points indexed from $0$.

**`imed_explore`** (`lem:explore`). Two arms $a_1\ne a_2$, $\nu_{a_1}\in\mathcal S$ of mean
$m\in(0,1)$, $\nu_{a_2}=\delta_0$, any IMED learner: for almost every trajectory (`trajMeasure`)
and every $c<1/\log(1/(1-m))$, eventually $c\log T\le N_{a_2}(T)$. Differences: the `liminf` in
eventual form.

**`max_ge_sum_sub_pairs`** (`lem:pairs`). For $n\ge1$ and nonnegative $u_0,\dots,u_{n-1}$:
$\sum_ku_k-\sum_{k<k'}\min\{u_k,u_{k'}\}\le\max_ku_k$. Differences: indices from $0$.

## Open problems

- None of the nodes frozen so far seems false or ill-posed.
- **Non-vacuity of `ufc_lower_bound`.** Its hypotheses need a learner uniformly fast convergent
  on $\mathcal M_r$; the library has none proved on a class of laws unbounded below except through
  the frozen claim `imed_isConsistent`. The witness
  `Incognita.P004.ufc_lower_bound_satisfiable` is therefore conditional: it takes as hypothesis
  that `imed` is uniformly fast convergent on $\mathcal M_2$, and gives the joint instance
  ($r=2$, `imed`, $(\delta_{1/2},\delta_0)$ with its suboptimal arm). Once
  `Incognita.P004.imed_isConsistent` is proved, `prove` can add the unconditional witness.
- Every result of the paper now has its frozen statements (fourth statements pull request).
