# Blueprint of P004-imed-finite-variance

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The formalisation is split (AGENTS.md §6.1; role `formalize-statements`, Size): the first statements
pull request adds the definitions with their checks and catalogue entries, and no frozen statement;
the next ones freeze every result of the paper, in the order of the table below. The second one
freezes the four main results (`thm:main`, `cor:optimal`, `thm:counter`, `cor:pareto`); the third
one the properties of $\mathcal K_{\inf}$ (Appendix `sec:dual`) and the three tools of the proof of
`prop:key` that use no run (`lem:bennett`, `lem:grid`, `lem:goodpart`); the remaining lemmas and
the proposition come next.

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
| lem:three-moments | frozen | (next statements pull request) | |
| lem:sup | frozen | (next statements pull request) | items (a) and (b); the finite-horizon pathwise bound of (b) is proved in `Incognita/P004/UpperBound.lean` as `Incognita.P004.card_filter_bestMean_le_le_iSup_devWeight` (directly at the last counted round `t₀`, without forming the random level `M`) |
| prop:key | frozen | (next statements pull request) | proved before its freezing, for `main_constants`: Incognita.P004.devFunctional_lt_top (`Γ(P, μ) < ∞` for `P ∈ semiBoundedMomentLaws 2` and `μ < m(P)`; finiteness only, not the explicit bound `eq:gammabound`). Decomposition: the pointwise split Incognita.P004.devWeight_le_split (`lem:dualfacts`(c), `lem:grid`, `lem:goodpart`); every number `k ≥ 1` of big jumps with a large good part is handled by independence with the constant `k(1/β + 2/δ)` (Incognita.P004.lintegral_bigJumps_eq, Incognita.P004.sum_choose_mul_pow_le, Incognita.P004.tsum_lintegral_bigJumps_lt_top), so the event `E1_s` and Chebyshev's inequality are not needed; a small good part by Bennett (Incognita.P004.measure_goodPart_lt_le) and Hölder (Incognita.P004.lintegral_indicator_prod_le, Incognita.P004.lintegral_smallGood_le) |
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
| lem:decomp | frozen | (next statements pull request) | proved in `Incognita/P004/UpperBound.lean` as `Incognita.P004.pullCount_le_one_add_card_add_card` (pathwise in the array model) |
| lem:termA | frozen | (next statements pull request) | proved in `Incognita/P004/UpperBound.lean` (`Incognita.P004.card_filter_bestMean_le_le_iSup_devWeight`, integrated via `Bandits.ArrayModel.hasLaw_row_arrayMeasure` inside `imed_pullCount_le`) |
| lem:termB | frozen | (next statements pull request) | proved in `Incognita/P004/UpperBound.lean` (`Incognita.P004.mul_dInf_le_ofReal_log_of_lt_bestMean`, `Incognita.P004.card_filter_lt_bestMean_le`, using a finite sum over `1 ≤ s < T`) |
| lem:termC | frozen | (next statements pull request) | proved in `Incognita/P004/UpperBound.lean` as `Incognita.P004.sum_measure_dInf_le_le` (from `subopt_chernoff` and `geom_sum_Ico_le_of_lt_one`) |
| lem:bennett | frozen | Incognita.Statements.P004.bennett | LMLExplore has Bennett's inequality (`ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_neg_mul_log_of_ae_le`), from which `prove` derives this form; proof: Incognita.P004.bennett |
| lem:grid | frozen | Incognita.Statements.P004.grid_max_le | proof: Incognita.P004.grid_max_le, factor by factor against the neighbouring grid point (Incognita.P004.one_sub_mul_le_of_le_half, Incognita.P004.one_sub_mul_le_of_half_le), not by the tangents of the paper |
| lem:moments | frozen | (next statements pull request) | items (a) and (b); not proved as stated: the proof of prop:key uses its steps, the convexity bound `E_P(1 - λ(X-μ))^γ ≤ 1` (Incognita.P004.lintegral_rpow_one_sub_mul_le_one, with the explicit exponent from `u^γ ≤ u + (γ-1)u²` instead of continuity) and the Hölder bound on an event (Incognita.P004.lintegral_indicator_prod_le) |
| lem:goodpart | frozen | Incognita.Statements.P004.goodpart_prod_le | proof: Incognita.P004.goodpart_prod_le (one variable: Incognita.P004.one_add_mul_mul_exp_neg_le); valid on the closed interval, no continuity step |
| lem:jump | frozen | (next statements pull request) | proved in `Incognita/P004/Counterexample.lean` as `Incognita.P004.jump_index_le` (from `kinf_empirical_dual` at $\lambda=1/s$ and $(1-1/s)^{s-1}\ge e^{-1}$, unified for $s\ge1$) |
| lem:explore | frozen | (next statements pull request) | proved in `Incognita/P004/CounterexampleSquare.lean` as `Incognita.P004.tendsto_measureReal_pullCount_ge` (using `log_sub_le_pullCount_of_empMean_le`, `strong_law_ae_real`, and dominated convergence, via a fixed upper threshold $m'\in(m,1)$ instead of the running supremum $\bar m_T$) |
| lem:pairs | frozen | (next statements pull request) | proved in `Incognita/P004/Counterexample.lean` as `Incognita.P004.sum_sub_sum_min_le_fold_max` (by induction on $n$ using `max_add_min`, without sorting) |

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

## Open problems

- None of the nodes frozen so far seems false or ill-posed.
- **Non-vacuity of `ufc_lower_bound`.** Its hypotheses need a learner uniformly fast convergent
  on $\mathcal M_r$; the library has none proved on a class of laws unbounded below except through
  the frozen claim `imed_isConsistent`. The witness
  `Incognita.P004.ufc_lower_bound_satisfiable` is therefore conditional: it takes as hypothesis
  that `imed` is uniformly fast convergent on $\mathcal M_2$, and gives the joint instance
  ($r=2$, `imed`, $(\delta_{1/2},\delta_0)$ with its suboptimal arm). Once
  `Incognita.P004.imed_isConsistent` is proved, `prove` can add the unconditional witness.
- Not yet frozen (next statements pull requests): `lem:three-moments`, `lem:sup`, `prop:key`,
  `lem:moments` (the remaining tools of Appendix `sec:proof-key`), `lem:decomp`, `lem:termA`,
  `lem:termB`, `lem:termC` (the run lemmas of Appendix `sec:proof-main`), and `lem:jump`,
  `lem:explore`, `lem:pairs` (Appendix `sec:proofs-counter`).
