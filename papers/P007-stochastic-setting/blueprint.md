# Blueprint of P007-stochastic-setting

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:laws | definition | MeasureTheory.Measure, InformationTheory.klDiv, LMLExplore.klBer, ProbabilityTheory.bernoulliMeasure | reused: a law is a probability measure on `ℝ`; $\mathcal P_1$ written inline as `IsProbabilityMeasure Q ∧ Integrable id Q`; $m(P)$ = `∫ x, id x ∂P` (`P[id]`); KL = `klDiv`; kl = `LMLExplore.klBer`; Ber(p) = `bernoulliMeasure (1 : ℝ) 0 p` |
| def:kinf | definition | LMLExplore.Bandits.dInf | reused: $\mathcal K_{\inf}(P,\mu;\mathcal D)$ = `dInf D P μ` (strict inequality, `inf ∅ = ∞`, in `ℝ≥0∞`); a model is a set `D` with `∀ Q ∈ D, IsProbabilityMeasure Q ∧ Integrable id Q` |
| def:models | definition | Incognita.BatchedBandits.unitLaws, Incognita.StochasticBandits.semiBoundedLaws, Incognita.StochasticBandits.momentLaws, ProbabilityTheory.variance, Incognita.StochasticBandits.kurtosis, Incognita.StochasticBandits.kurtosisLaws, ProbabilityTheory.gaussianReal, Incognita.StochasticBandits.gaussianLaws | $\mathcal P[0,1]$ reused from P006; $\mathcal B$ = `Set.range fun p : unitInterval ↦ bernoulliMeasure (1 : ℝ) 0 p` (as in LMLExplore's `dInf_range_bernoulliMeasure`); $\mathcal S$ reused from P004 (`semiBoundedLaws`, the same set); $\sigma^2$ = Mathlib's `variance id P`; $\mathcal N(\mu,v)$ = Mathlib's `gaussianReal μ v`; $\mathcal L_{\varepsilon,B}$, kurt, $\mathcal H_\kappa$, $\mathcal G$ new (`Incognita/StochasticBandits/Models.lean`) |
| def:instance | definition | ProbabilityTheory.Kernel, Bandits.gap | reused (LML): an instance is `ν : Kernel α ℝ`, arms `[Fintype α] [Nontrivial α]`; $m^\star$ = `⨆ b, (ν b)[id]`; $\Delta_a$ = `gap ν a`; unique optimal arm $a^\star$: `∀ a ≠ aStar, 0 < gap ν a` |
| def:product | definition | Incognita.StochasticBandits.productClass | new; $\mathcal D^\alpha$ = `productClass (fun _ ↦ D)` |
| def:learner | definition | Learning.Algorithm | reused (LML): `Algorithm Unit α ℝ` (anytime); a horizon-dependent learner is `π : ℕ → Algorithm Unit α ℝ`, `π T` used at the horizon `T` (roadmap's convention; no new definition) |
| def:run | definition | Learning.trajMeasure, Learning.Environment.bandit | reused (LML): $\mathbb P_{\pi,\nu}$ = `trajMeasure alg (Environment.bandit ν)`; rounds from 0 |
| def:regret | definition | Learning.pullCount, Bandits.regret | reused (LML): $N_a(t)$ = `pullCount IT.action a t`; $\hat R_T$ = `regret ν IT.action T`; $R_T$ its integral |
| def:consistent | definition | LMLExplore.Bandits.IsConsistent, Incognita.StochasticBandits.IsAlphaConsistent, Incognita.StochasticBandits.IsAlphaConsistentFamily | consistency reused (LMLExplore); `γ`-consistency new, `IsAlphaConsistent 0` is `IsConsistent` (`isAlphaConsistent_zero_iff`); a consistent horizon-dependent learner is `IsAlphaConsistentFamily 0` (the roadmap's planned `IsConsistentFamily`, not defined separately to avoid a second name for the same predicate) |
| def:ufc | definition | Incognita.StochasticBandits.IsUniformlyFastConvergent, Incognita.StochasticBandits.IsUniformlySuperFastConvergent | new (`Incognita/StochasticBandits/UCB.lean`) |
| def:smarter | definition | Incognita.StochasticBandits.IsSmarterThanUniform | new (`Incognita/StochasticBandits/LearnerClasses.lean`) |
| def:gl | definition | Incognita.StochasticBandits.alt, Incognita.StochasticBandits.gravesLai | new; `alt E ν` is defined for every `ν` (no optimal arm of `ν` optimal in `ν'`) and equals the paper's $\mathrm{Alt}(\nu;\mathcal E)$ under a unique optimal arm (`mem_alt_iff_of_unique`); `gravesLai E ν` in `ℝ≥0∞` |
| lem:gl-reduction | frozen | Incognita.Statements.P007.gravesLai_reduction | $\mathrm{Alt}_0$ and the reduced problem written inline (`w : α → NNReal` summed over `Finset.univ.erase aStar`, no new definition); the Lean proofs of thm:main and prop:gl-zero work with the weights in `[0, ∞]^α` directly, with the weight `∞` on `a⋆` (formalisation.tex, flem:top-cost, flem:top-constraint); proof: Incognita.P007.gravesLai_reduction, from the same two lemmas |
| thm:main | frozen | Incognita.Statements.P007.gravesLai_productClass | proof: Incognita.P007.gravesLai_productClass |
| prop:gl-zero | frozen | Incognita.Statements.P007.gravesLai_eq_zero_of_identifies | proof: Incognita.P007.gravesLai_eq_zero_of_identifies |
| cor:lower | frozen | Incognita.Statements.P007.lower_bound_gravesLai | proof: Incognita.P007.lower_bound_gravesLai; route: thm:main and LMLExplore's `eventually_mul_log_le_integral_regret_of_isConsistent` |
| lem:kinf-basic | frozen | Incognita.Statements.P007.kinf_mono, Incognita.Statements.P007.kinf_anti, Incognita.Statements.P007.kinf_eq_top, Incognita.Statements.P007.kinf_eq_zero | items (i)–(iv); (ii) is LMLExplore's `dInf_anti`; proofs: `Incognita.P007.` and the same names (`Incognita/P007/KInf.lean`) |
| lem:kinf-unit | frozen | Incognita.Statements.P007.kinf_unit_pos_lt_top, Incognita.Statements.P007.kinf_unit_mean, Incognita.Statements.P007.kinf_bernoulli | items (i) (two claims) and (ii); the value on $\mathcal B$ is LMLExplore's `dInf_range_bernoulliMeasure`; on $\mathcal P[0,1]$, P006's `kinf_bernoulli`; item (i) from P006's `kinf_bounds`; proofs: `Incognita.P007.` and the same names |
| lem:kinf-p1 | frozen | Incognita.Statements.P007.kinf_finiteMean | $\mathcal P_1$ written inline; proof: Incognita.P007.kinf_finiteMean (through `mix_dirac` and P004's `le_of_forall_le_add_neg_log`) |
| lem:kinf-gauss | frozen | Incognita.Statements.P007.kinf_gaussian | uses `gaussianLaws`; proof: Incognita.P007.kinf_gaussian (the minimisation over the variance is LMLExplore's `ofReal_log_one_add_div_le_klDiv_gaussianReal` and `klDiv_gaussianReal_gaussianReal_add_sq`) |
| lem:semi | frozen | Incognita.Statements.P007.kinf_semiBounded, Incognita.Statements.P007.semiBounded_bestMean_lt_one_iff, Incognita.Statements.P007.kinf_semiBounded_le_unit, Incognita.Statements.P007.momentLaws_basic | items (i)–(iv); uses `semiBoundedLaws`, `momentLaws`; (iv) in part: `dirac_zero_mem_momentLaws`, `dirac_not_mem_momentLaws`; proofs: `Incognita.P007.` and the same names (`Incognita/P007/Semi.lean`); the bound of (i) is the limit `μ' ↑ m(P)` of P004's `kinf_shift` |
| lem:kurt | frozen | Incognita.Statements.P007.kurtosis_ge_one, Incognita.Statements.P007.kurtosis_affine, Incognita.Statements.P007.kurtosisLaws_witnesses, Incognita.Statements.P007.kurtosisLaws_exclusions | items (i)–(iv); uses `kurtosis`, `kurtosisLaws`; (iv) for $\delta_x$: `dirac_not_mem_kurtosisLaws`; proofs: `Incognita.P007.` and the same names (`Incognita/P007/Kurtosis.lean`); in (ii) each claim is proved in one direction for every affine map and applied to the inverse map, with `KL` invariance from Mathlib's `klDiv_map_le` in both directions |
| lem:classes | frozen | Incognita.Statements.P007.classes_mono, Incognita.Statements.P007.isAlphaConsistent_mono, Incognita.Statements.P007.isConsistent_isUniformlyFastConvergent, Incognita.Statements.P007.isUniformlySuperFastConvergent_isConsistent, Incognita.Statements.P007.isConsistentFamily_const | items (i)–(v), one statement each, (i) with one conjunct per anytime class; (i) for consistency is LMLExplore's `IsConsistent.mono`; (iv) is the library lemmas `Incognita.StochasticBandits.IsUniformlySuperFastConvergent.isConsistent` and `.isUniformlyFastConvergent`, the two parts used by prop:ucb; (v) is `isAlphaConsistentFamily_const_iff` with `isAlphaConsistent_zero_iff`; (iii) is `Incognita.BatchedBandits.tendsto_integral_pullCount_div_rpow_of_isConsistent`; proofs: `Incognita.P007.` and the same names (`Incognita/P007/Classes.lean`) |
| lem:stack | frozen | Incognita.Statements.P007.rewardByCount_stack | reused (LML): the enlarged run is `P.prod (streamMeasure ν)`, `Y_{a,s}` is `rewardByCount A R a s` and `τ_{a,s}` is `stepsUntil A a s` (`FiniteActions.lean`, `RewardByCountMeasure.lean`); the three claims are LML's `iIndepFun_rewardByCount`, `hasLaw_rewardByCount` and `sum_rewardByCount_eq_sumRewards`; the proofs of prop:ucb and prop:ucb-tails use LML's `prob_exists_pullCount_eq_and_sumRewards_mem_le` instead of the enlarged run; proof: Incognita.P007.rewardByCount_stack (`Incognita/P007/Stack.lean`) |
| def:ucb | definition | Incognita.StochasticBandits.hoeffdingIndex, Incognita.StochasticBandits.IsHoeffdingUCB, Incognita.StochasticBandits.hoeffdingUCB | new; "UCB with some tie rule" is `IsHoeffdingUCB alg` (every policy kernel concentrated on the argmax of the index (`eq:ucb`)); `hoeffdingUCB` is the instance with LML's `argmax` tie rule |
| prop:ucb | frozen | Incognita.Statements.P007.ucb_pullCount_le, Incognita.Statements.P007.ucb_isUniformlySuperFastConvergent, Incognita.Statements.P007.ucb_isConsistent, Incognita.Statements.P007.ucb_isUniformlyFastConvergent | one statement per claim: the bound for `T ≥ 1`; super-fast with the constant 13 (which is the bound for `T ≥ 2`); consistent on both classes; uniformly fast convergent on both classes; proofs: `Incognita.P007.` and the same names |
| lem:constant | frozen | Incognita.Statements.P007.const_pullCount_regret, Incognita.Statements.P007.uniform_pullCount_regret, Incognita.Statements.P007.not_isAlphaConsistent_const, Incognita.Statements.P007.not_isConsistent_const, Incognita.Statements.P007.not_isUniformlyFastConvergent_const, Incognita.Statements.P007.not_isUniformlySuperFastConvergent_const, Incognita.Statements.P007.not_isSmarterThanUniform_const, Incognita.Statements.P007.bernoulli_exists_suboptimal, Incognita.Statements.P007.isSmarterThanUniform_uniform, Incognita.Statements.P007.not_isAlphaConsistent_uniform | item (i); item (ii); the exclusions of `Cons^b` (`γ`-consistency, its case `γ = 0`, uniform fast and super-fast convergence, smarter than uniform); the example $\mathcal B^\alpha$; the two claims on $\pi^{\mathrm u}$; proofs of the three statements `not_isConsistent_const`, `not_isUniformlyFastConvergent_const` and `not_isUniformlySuperFastConvergent_const`: `Incognita.P007.` and the same names (the last two are the library checks `Incognita.StochasticBandits.not_isUniformlyFastConvergent_const` and `not_isUniformlySuperFastConvergent_const`); for `prove`, the seven others follow from `Incognita.StochasticBandits.integral_pullCount_const_self` and `not_isSmarterThanUniform_const`, from `Incognita.P007.gap_bernoulliBandit_ite` (the example, at an arm `a ≠ b` of mean 1), and from `integral_regret_const`, `integral_pullCount_uniform_eq`, `integral_regret_uniform`, `not_isAlphaConsistent_const`, `isSmarterThanUniform_uniform` and `not_isAlphaConsistent_uniform` of `Incognita.P007.KnownCases` |
| flem:opt-mean | lemma (formalisation.tex) | Incognita.StochasticBandits.iSup_integral_eq_of_unique | `m⋆ = m(ν_{a⋆})` under a unique optimal arm |
| flem:top-cost | lemma (formalisation.tex) | Incognita.StochasticBandits.sum_update_top_mul_ofReal_gap | the weight `∞` on `a⋆` costs nothing |
| flem:top-constraint | lemma (formalisation.tex) | Incognita.StochasticBandits.one_le_sum_mul_klDiv_of_ne | the weight `∞` on `a⋆` meets every constraint that moves `ν_{a⋆}` (Gibbs: Mathlib's `klDiv_eq_zero_iff`) |
| flem:gl-zero | lemma (formalisation.tex) | Incognita.StochasticBandits.gravesLai_eq_zero_of_identifies | prop:gl-zero for finite laws at `a⋆`; formal route to prop:gl-zero |
| flem:weight-lower | lemma (formalisation.tex) | Incognita.StochasticBandits.inv_dInf_le_of_feasible | Step 1 of the proof of thm:main, without the reduction |
| flem:main-lower | lemma (formalisation.tex) | Incognita.StochasticBandits.le_gravesLai_productClass | Steps 1–2 of the proof of thm:main |
| flem:feasible-margin | lemma (formalisation.tex) | Incognita.StochasticBandits.feasible_update_inv_dInf_add | Step 3 of the proof of thm:main with weights `1/𝒦_a + δ`, `δ > 0` (the paper's `θ` since version 2, E1); version 1's `δ = 0` fails when `𝒦_b = ∞` and `KL(ν_b, ν'_b) = ∞` (remark in formalisation.tex) |
| flem:main-upper | lemma (formalisation.tex) | Incognita.StochasticBandits.gravesLai_productClass_le | Step 3 of the proof of thm:main, `δ = 1/n → 0` |
| flem:main | lemma (formalisation.tex) | Incognita.StochasticBandits.gravesLai_productClass | thm:main for models of finite measures; formal route to thm:main |
| flem:const-consistent | lemma (formalisation.tex) | Incognita.StochasticBandits.not_isConsistent_const | `Cons^b` is not consistent; formal route to lem:constant (with the existing `not_isUniformlyFastConvergent_const`, `not_isUniformlySuperFastConvergent_const`) |
| def:pairwise | definition | Incognita.StochasticBandits.IsPairwiseSymmetricOptimal | new |
| def:monotonic | definition | Incognita.StochasticBandits.IsMonotonic | new; $\nu'\preccurlyeq\nu$ written inline as two hypotheses |
| def:tails | definition | Incognita.StochasticBandits.HasUpperTailedPullCount, Incognita.StochasticBandits.HasUpperTailedRegret | new; $\Delta_{\min}$ written inline |
| def:family | definition | Incognita.StochasticBandits.IsAlphaConsistentFamily, Incognita.StochasticBandits.IsUniformlyFastConvergentFamily, Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily, Incognita.StochasticBandits.IsSmarterThanUniformFamily, Incognita.StochasticBandits.IsPairwiseSymmetricOptimalFamily, Incognita.StochasticBandits.IsMonotonicFamily, Incognita.StochasticBandits.HasUpperTailedPullCountFamily, Incognita.StochasticBandits.HasUpperTailedRegretFamily | new; each one is its anytime predicate with the run of `π T` (resp. `π n`) at the horizon `T` (resp. `n`) |
| lem:gms-classes | frozen | Incognita.Statements.P007.uniform_isPairwiseSymmetricOptimal_isMonotonic, Incognita.Statements.P007.not_isPairwiseSymmetricOptimal_const, Incognita.Statements.P007.not_isPairwiseSymmetricOptimal_const_bernoulli, Incognita.Statements.P007.not_isMonotonic_switch | items (i), (ii) (and its example on $\mathcal B^\alpha$), (iii); $\pi^{\mathrm{u}}$ = LML's `Learning.Algorithm.uniform`, $\pi^{\mathrm{sw}}$ = `Incognita.StochasticBandits.switchAlgorithm b c`; (ii) is the check `Incognita.StochasticBandits.not_isPairwiseSymmetricOptimal_const`; proof of (i): Incognita.P007.uniform_isPairwiseSymmetricOptimal_isMonotonic (`Incognita/P007/Uniform.lean`: the actions of $\pi^{\mathrm u}$ have the law `infinitePi` of `uniformOn univ` on every instance, invariant under the transposition of two arms); proofs of (ii): Incognita.P007.not_isPairwiseSymmetricOptimal_const, Incognita.P007.not_isPairwiseSymmetricOptimal_const_bernoulli (`Incognita/P007/GmsClasses.lean`; the example at the instance with every arm `Ber(0)`); proof of (iii): Incognita.P007.not_isMonotonic_switch (`Incognita/P007/Switch.lean`: the paper's instances, through `ae_action_switchAlgorithm`, `hasLaw_feedback_zero_switchAlgorithm` and `integral_pullCount_two_switchAlgorithm`, `E[N_a(2)] = P_{ν_b}(X_0 > 1/2)` for `a = c` and `0` for the other arms `a ≠ b`) |
| lem:tails | frozen | Incognita.Statements.P007.upperTailedRegret_of_pullCount, Incognita.Statements.P007.not_hasUpperTailed_const, Incognita.Statements.P007.not_hasUpperTailed_const_bernoulli | items (i) (with the constants: the condition of def:tails written out) and (ii) (and its example on $\mathcal B^\alpha$); proofs: Incognita.P007.upperTailedRegret_of_pullCount, Incognita.P007.not_hasUpperTailed_const, Incognita.P007.not_hasUpperTailed_const_bernoulli (`Incognita/P007/Tails.lean`); the example uses the instance with mean 1 at an arm `a ≠ b` and 0 elsewhere |
| prop:ucb-tails | frozen | Incognita.Statements.P007.ucb_tail_pullCount, Incognita.Statements.P007.ucb_tail_regret | `ucb_tail_pullCount`: the display, which is also the `f`-upper tailed counts of the last sentence with the constants 10 and 1 (def:tails unfolded, $f(n) = (\log n)^2$); proof: Incognita.P007.ucb_tail_pullCount; `ucb_tail_regret`: the `f`-upper tailed pseudo-regret of the last sentence, with the constants $10(K-1)$ and $K-1$; for `prove`, it is `Incognita.P007.upperTailedRegret_of_pullCount` with `C = 10`, `C̃ = 1`, applied to `ucb_tail_pullCount` (as in `Incognita.P007.KnownCases.ucb_hasUpperTailedRegret`) |
| lem:family | frozen | Incognita.Statements.P007.family_const_iff | one conjunct per property; the checks `*Family_const_iff` of `LearnerClasses.lean` are its eight cases; proof: Incognita.P007.family_const_iff |
| cite:INC-P006-prop:kinf | cited | Incognita.Statements.P006.kinf_eq_top_of_one_le, Incognita.Statements.P006.kinf_eq_zero_of_lt_mean, Incognita.Statements.P006.kinf_bounds, Incognita.Statements.P006.kinf_bernoulli, Incognita.Statements.P006.kinf_bounds_of_gap_pos | the frozen statements of P006, items (i)–(v) |
| cite:GMS19-thm1 | cited | LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_isConsistent | reused, in the consistent (not uniformly fast convergent) form, which is what cor:lower uses |
| lem:mix | frozen | Incognita.Statements.P007.mix_dirac | P006's `klDiv_le_ofReal_neg_log_smul_add_smul` is the mixture bound; proof: Incognita.P007.mix_dirac |
| lem:kl | frozen | Incognita.Statements.P007.klBer_basic | proof: Incognita.P007.klBer_basic (continuity and monotonicity from P006's `klBer_monotone_pinsker`) |
| lem:ucb-basic | frozen | Incognita.Statements.P007.ucb_ae_action_mem_argmax, Incognita.Statements.P007.ucb_prob_underestimate_le | items (a) and (b), on the run (their events depend on the run only); the forms used by the proof of prop:ucb are `Incognita.P007.ae_hoeffdingIndex_le_action` (a) and `Incognita.P007.prob_underestimate_le` ((b) in the form `P(E_t) ≤ t / (t + 1)⁴`, LML's union bound over the counts `prob_exists_empMean_sub_le_neg_sqrt_le`, which implies the paper's `(t + 1)⁻³`); proofs: Incognita.P007.ucb_ae_action_mem_argmax, Incognita.P007.ucb_prob_underestimate_le (`Incognita/P007/UCBBasic.lean`) |
| lem:ucb-decomp | frozen | Incognita.Statements.P007.ucb_pullCount_decomp | the paper's form, on the enlarged run of lem:stack (`Ȳ_{a,s}` from `rewardByCount`), in `ℝ≥0∞`; the form used by the proof of prop:ucb is `Incognita.P007.pullCount_le_add_sum_indicator`: pointwise, along a run whose actions maximise the index, with `B = ∑_{s ∈ [u, T)} 1(B_s)`, `B_s` the event that at some round `a` has `s` samples whose sum exceeds `s m_a + s Δ / 2` (no enlarged run); proof: Incognita.P007.ucb_pullCount_decomp (`Incognita/P007/UCBDecomp.lean`: the counting step `Incognita.P006.pullCount_le_add_sum_indicator_of_forall`, for any events `E_t`, `B_s`, with the strict inequality `Incognita.P007.lt_sumRewards_sub_of_not_underestimate` and LML's `sum_rewardByCount_eq_sumRewards`, read in `ℝ≥0∞`) |
| lem:ucb-terms | frozen | Incognita.Statements.P007.ucb_terms_le | the paper's form, with the terms of `ucb_pullCount_decomp`, expectations in `ℝ≥0∞`; the forms used by the proof of prop:ucb are `Incognita.P007.prob_underestimate_le`, `Incognita.P007.sum_Ico_div_pow_four_le`, `Incognita.P007.prob_exists_pullCount_eq_and_le_sumRewards_sub_le`, `Incognita.P007.sum_Ico_exp_le`: `E[A] ≤ 1/4` by telescoping (`∑_{t ≥ 1} t / (t + 1)⁴ ≤ 1/4`) and `E[B] ≤ 2 / Δ²`, assembled in `Incognita.P007.ucb_pullCount_le`; proof: Incognita.P007.ucb_terms_le (`Incognita/P007/UCBTerms.lean`: `E_t` depends on the run only, bounded by `prob_underestimate_le`; for `B`, Hoeffding's inequality for the rewards by count `Incognita.P007.prob_le_sum_rewardByCount_sub_le`, from LML's `iIndepFun_rewardByCount_add_one_action` and `hasLaw_rewardByCount_add_one` (lem:stack), then `sum_Ico_exp_le`) |

## Modelling decisions

- **Arms and instances.** As in the roadmap's Lean conventions and in P006: arms a type `α` with
  `[Fintype α]`, and `[Nontrivial α]` for the paper's $K\ge2$; `[MeasurableSpace α]
  [MeasurableSingletonClass α]` wherever an instance has to be built from a family of laws (a kernel
  on a finite discrete type is any family). An instance is `ν : Kernel α ℝ`; the paper's condition
  $\nu_a\in\mathcal P_1$ is written as a hypothesis (`IsProbabilityMeasure (ν a) ∧ Integrable id
  (ν a)`, or `[IsMarkovKernel ν]` plus integrability) where a statement needs it, or follows from
  `ν ∈ productClass D` and the hypothesis that the models lie in $\mathcal P_1$.
- **Means.** Bochner integrals `∫ x, id x ∂Q` (`Q[id]`), as in LML's `gap` and LMLExplore's
  `dInf`; they are the paper's means on $\mathcal P_1$, and every frozen statement restricts to
  $\mathcal P_1$ as the paper does (models are subsets of $\mathcal P_1$, Definition `def:kinf`).
- **$\mathcal K_{\inf}$** is LMLExplore's `dInf`, which has the strict inequality and
  `inf ∅ = ∞`, as the roadmap pins. No new definition.
- **Unique optimal arm.** `∀ a ≠ aStar, 0 < gap ν a`, with `aStar` a variable of the statement.
- **Alternatives.** `alt E ν := {ν' ∈ E | ∀ a, gap ν a = 0 → 0 < gap ν' a}`. It does not take
  `a⋆` as an argument, so that `gravesLai E ν` is a function of `E` and `ν` as in the paper; under a
  unique optimal arm it is the paper's set (`mem_alt_iff_of_unique`).
- **Graves–Lai constant.** `gravesLai E ν := ⨅ w ∈ feasible, ∑ a, w a * ENNReal.ofReal (gap ν a)`
  over `w : α → ℝ≥0∞` with `1 ≤ ∑ a, w a * klDiv (ν a) (ν' a)` for every `ν' ∈ alt E ν`: the
  paper's weights in $[0,\infty]$, with `0 * ∞ = 0` and `x + ∞ = ∞` of `ℝ≥0∞`, and `inf ∅ = ∞`.
- **Quotients.** $\Delta_a/\mathcal K_{\inf}$ is the division of `ℝ≥0∞` (`x / 0 = ∞` for `x ≠ 0`,
  `x / ∞ = 0`), as in LMLExplore's Lai–Robbins bound; the sum of thm:main runs over
  `Finset.univ.filter (fun a ↦ 0 < gap ν a)`, the arms `a ≠ a⋆`.
- **liminf.** cor:lower is in eventual form, `∀ c, ENNReal.ofReal c < C → ∀ᶠ T, c log T ≤ R_T`,
  as in LMLExplore and as the roadmap pins.
- **Learners.** LML's `Algorithm Unit α ℝ`, run by `trajMeasure`, which needs no
  `[StandardBorelSpace α]`. LMLExplore's Lai–Robbins bound assumes it; no frozen statement does,
  since it follows from `[Fintype α] [MeasurableSingletonClass α]` (Mathlib's
  `standardBorelSpace_of_discreteMeasurableSpace`).
- **The constant learner** $\pi^b$ is LML's `Algorithm.const (Measure.dirac b)`.
- **UCB and its tie rules.** The index (`eq:ucb`) is `hoeffdingIndex n h a` in `EReal`: `⊤` for an
  arm never pulled, `μ̂_a + √(2 log (n + 1) / N_a)` otherwise, built from LML's `pullCount'` and
  `empMean'` on histories. The paper's learner "UCB with the tie rule `(ρ_t)`" is `π = (ρ_t)`, so
  "for every tie rule" becomes "for every `alg` with `IsHoeffdingUCB alg`", the predicate that
  every policy kernel gives mass 1 to the argmax set. `hoeffdingUCB` (LMLExplore's
  `indexAlgorithm`) is one such learner.
- **Models of `def:models`** (`Incognita/StochasticBandits/Models.lean`). `momentLaws ε B` bounds
  the moment by a lower Lebesgue integral, `∫⁻ x, ofReal (|x| ^ (1 + ε)) ∂P ≤ ofReal B`, so that an
  infinite moment is excluded as in the paper (a Bochner integral would give it the junk value `0`);
  `semiBoundedLaws_inter_momentLaws_subset` relates it to P004's `semiBoundedMomentLaws`.
  `kurtosis P` is Mathlib's `centralMoment id 4 P / variance id P ^ 2`, a junk value outside the laws
  with a finite fourth moment and a positive variance; `kurtosisLaws κ` imposes both conditions, as
  the paper's $\mathcal H_\kappa$ does. `gaussianLaws` is `{gaussianReal μ v | v > 0}`, and
  `gaussianMeanVarBandit_mem_productClass_gaussianLaws_iff` / `mem_productClass_gaussianLaws_iff`
  identify `productClass (fun _ ↦ gaussianLaws)` with LMLExplore's `gaussianMeanVarBandit θ` with
  positive arm variances. The models
  are stated for every real parameter (the paper takes `ε, B > 0` and `κ > 1`); the statements that
  use them carry the paper's ranges. $\mathcal S$ is P004's `semiBoundedLaws`, the same set.
- **Classes of learners** (`Incognita/StochasticBandits/LearnerClasses.lean`). Every class
  quantifies over the Markov kernels of `E`, as LMLExplore's `IsConsistent` and the existing
  `IsUniformlyFastConvergent`. Optimal arms are the arms of gap `0`, suboptimal arms those of
  positive gap; "a unique optimal arm" in `def:tails` is `∃! a, gap ν a = 0`, and
  $\Delta_{\min}=\min_{a\ne a^\star}\Delta_a$ is `⨅ a : {a // 0 < gap ν a}, gap ν a`. "The same
  law" in `def:pairwise` is the equality of the images of `trajMeasure` under
  `ω ↦ (N_a(T), N_{a'}(T))` and its swap. In `def:monotonic`, `ν' ≼ ν` is two hypotheses (the
  optimal arms of `ν` keep their laws; the other arms have means at most those of `ν`). In
  `def:tails`, `f : ℕ → ℝ` (only `n ≥ 2` matters) and the bound is `ENNReal.ofReal (C̃ / f n)`.
- **Horizon-dependent learners.** `π : ℕ → Algorithm Unit α ℝ`, as the roadmap pins; each family
  predicate is its anytime predicate with the run of `π T` at the horizon `T`. The constant family
  `fun _ ↦ alg` has a family property exactly when `alg` has the property, by definition
  (`*Family_const_iff`, which are `lem:family`).
- **Learners of `lem:constant` and `lem:gms-classes`.** $\pi^{\mathrm u}$ is LML's
  `Algorithm.uniform` (the constant law `uniformOn Set.univ`); $\pi^{\mathrm{sw}}$ is
  `switchAlgorithm b c`, a deterministic LML algorithm.
- **Convergence classes.** `IsUniformlyFastConvergent alg E` and
  `IsUniformlySuperFastConvergent alg E C` quantify over the Markov kernels of `E`, the arms with
  `0 < gap ν a`, and `p ∈ (0, 1]` (resp. `T ≥ 2`), as in Definition `def:ufc`; expectations are
  integrals of `pullCount IT.action a T` under `trajMeasure`.
- **Area-1 lemmas (`lem:gl-reduction`, Section 5, Appendix C).** No new definitions are needed.
  - `lem:gl-reduction`: `Alt₀(ν; E)` is written inline as `ν' ∈ alt E ν` with `ν' aStar = ν aStar`,
    and finite nonnegative weights on `α \ {a⋆}` are written as `w : α → ℝ≥0` with sums over
    `Finset.univ.erase aStar` (the coordinate `w aStar` appears nowhere, so the infimum is
    identical to that over `{a // a ≠ aStar} → ℝ≥0`).
  - `lem:mix`: `(1 - η) P + η δ_x` is `ENNReal.ofReal (1 - η) • P + ENNReal.ofReal η • Measure.dirac x`,
    with `η ∈ [0, 1)`.
  - `lem:kl`: `kl(p, q)` is LMLExplore's `klBer p q` in `ℝ≥0∞`; finiteness on `[p, 1)` is
    `klBer p q ≠ ⊤`, and continuity/monotonicity on `[p, 1)` are in `ℝ≥0∞` (equivalent to real
    continuity/monotonicity on the finite values).
  - `lem:kinf-basic` and `lem:kinf-unit`: split by item (`kinf_mono`, `kinf_anti`, `kinf_eq_top`,
    `kinf_eq_zero`; `kinf_unit_pos_lt_top`, `kinf_unit_mean`, `kinf_bernoulli`) so each frozen
    statement carries only the hypotheses its item uses.
  - `lem:kinf-p1`: `𝒫_1` is written inline as `{Q : Measure ℝ | IsProbabilityMeasure Q ∧ Integrable id Q}`.
  - `lem:kinf-gauss`: variance `v : NNReal` with `0 < v`, `𝒩(μ₀, v)` is Mathlib's
    `gaussianReal μ₀ v`, matching `gaussianLaws`.
  - `lem:semi`: split by item (`kinf_semiBounded`, `semiBounded_bestMean_lt_one_iff`,
    `kinf_semiBounded_le_unit`, `momentLaws_basic`). In (ii), `m⋆` is `⨆ a, ∫ x, id x ∂(ν a)`.
    In (iv), `Q ∈ 𝒫_1` is `IsProbabilityMeasure Q ∧ Integrable id Q`, so the Bochner integral
    `∫ x, |x| ∂Q` is genuine.
  - `lem:kurt`: split by item (`kurtosis_ge_one`, `kurtosis_affine`, `kurtosisLaws_witnesses`,
    `kurtosisLaws_exclusions`). In (i), the unused global `κ > 1` is omitted. In (iii), `Ber(1/2)`
    uses `Set.projIcc 0 1 zero_le_one (1 / 2)` as the `unitInterval` parameter, avoiding tactic
    proof terms in the frozen type, and `𝒩(μ₀, v)` quantifies over `μ₀ : ℝ` and `v : NNReal` with
    `0 < v` (Definition `def:models`).
- **Area-2 lemmas (Section 6, Appendix D).** No new definitions are needed: every object is in
  `LearnerClasses.lean`, `UCB.lean`, LML (`rewardByCount`, `stepsUntil`, `streamMeasure`,
  `Algorithm.uniform`, `IsAlgEnvSeq`) or LMLExplore (`IsConsistent`).
  - Items are split into statements as for Area 1: one statement per item of `lem:classes`,
    `lem:gms-classes`, `lem:tails` and `lem:ucb-basic`; one statement with one conjunct per property
    for `lem:classes`(i) and `lem:family`; one statement with both bounds for `lem:ucb-terms`. Each
    statement carries the hypotheses its item uses; the parameters of a lemma's preamble that an
    item does not mention (`γ'`, `C`, `E'`, `b ≠ c`, `π`, `a⋆`) are omitted from it, and the
    docstring says so.
  - The examples "(for example `ℬ^α`)" of `lem:gms-classes`(ii) and `lem:tails`(ii) are frozen as
    their conclusion on `ℬ^α` (`*_bernoulli`), which is what the parenthesis gives with the item.
  - Classes of learners quantify over sets of kernels; the paper's convention that the laws of an
    instance lie in `𝒫_1` is kept as the hypothesis `hν1` on the specific instance of an exclusion
    (as in `lem:constant`), and dropped where the statement is about every instance of a class
    (`lem:classes`, `lem:family`, `lem:tails`(i)), where it is not used.
  - `lem:stack`: "a run on `(Ω, ℱ, P)`" is LML's `IsAlgEnvSeq O A R π (Environment.bandit ν) P` on
    any probability space (not only `trajMeasure`); the enlarged run is `P.prod (streamMeasure ν)`,
    whose second factor has independent entries `ω.2 s a ∼ ν_a`, the paper's `Z_{a,s}` (entries
    `s = 0` unused). `Y_{a,s}` is `rewardByCount A R a s`, defined with `stepsUntil A a s`, the
    paper's `τ_{a,s}`. Independence is `iIndepFun` over `{p : α × ℕ // p.2 ≠ 0}`.
  - `lem:ucb-basic`: on `trajMeasure` (no enlargement), since both events depend on the run only.
    `U_b(t)` is `hoeffdingIndex t (history IT.obs IT.action IT.feedback t ω) b`, `M_t(H_t)` the set
    of its maximisers, `m⋆` is `⨆ b, ∫ x, id x ∂(ν b)` and "`a⋆` optimal" is `gap ν aStar = 0`.
  - `lem:ucb-decomp`, `lem:ucb-terms`: on the enlarged run
    `(trajMeasure alg (Environment.bandit ν)).prod (streamMeasure ν)`, with
    `Ȳ_{a,s} = (∑_{j ∈ [1, s]} rewardByCount IT.action IT.feedback a j ω) / s`. The number `u` is a
    variable with its defining equation `u = max 1 ⌈8 log T / Δ²⌉₊`. The random variables and the
    expectations are in `ℝ≥0∞` (`∫⁻`), since the term `B = ∑_{s ≥ u}` may be infinite; it is
    `∑' i, 1(B_{u+i})`.
  - `lem:tails`(i): the constants of the hypothesis and of the conclusion are explicit, so the
    condition of Definition `def:tails` is written out (as in `HasUpperTailedPullCount` and
    `HasUpperTailedRegret`, which are its existential forms); `K - 1` is
    `(Fintype.card α : ℝ) - 1`. In (ii), "`f` unbounded" is `¬ BddAbove (f '' Set.Ici 2)`.
  - `[Finite α]` replaces `[Fintype α]`, and `[DecidableEq α]` is dropped, in the statements whose
    type does not use them (Mathlib's linters).
- **The rest of `lem:constant` and of `prop:ucb-tails`** (entries SC1–SC4 of
  `statement-corrections.md`). No new definitions are needed.
  - `lem:constant`: one statement per item and one per claim of the "Consequently" sentence. The
    convention `ν_a ∈ 𝒫_1` is the hypothesis `hν1` where an instance is given, as in the older
    statements of the lemma, and `T ≥ 1` is kept, although neither is needed; "smarter than uniform
    on every class" has no instance and no such hypothesis. `R_T` is the integral of LML's `regret`.
  - The example "(for example `ℬ^α`)" is frozen as the existence, for every `b`, of an instance of
    `ℬ^α` with the hypotheses of the exclusions (SC2), so that it applies to the five of them at
    once.
  - `prop:ucb-tails`: `HasUpperTailedRegret` would hide the constants under an existential, so its
    condition is written out with `10 (K - 1)` and `K - 1`, as for `lem:tails`(i).

## Back-translations

### Incognita.Statements.P007.gravesLai_productClass (thm:main)

Read from the Lean: let `α` be a finite type with at least two elements and the discrete
σ-algebra, and for each arm `a` let `D a` be a set of probability measures on `ℝ` with finite
first moment. Let `ν` be a kernel from `α` to `ℝ` with `ν a ∈ D a` for every `a`, and `aStar` an arm
such that every other arm has a positive gap (largest mean minus its mean). Then the infimum, over
the weights `w : α → [0, ∞]` such that `∑_a w_a KL(ν_a, ν'_a) ≥ 1` for every kernel `ν'` with
`ν' a ∈ D a` for all `a` in which every optimal arm of `ν` has a positive gap, of
`∑_a w_a Δ_a`, equals the sum over the arms of positive gap of `Δ_a / dInf (D a) (ν a) m⋆`, in
`[0, ∞]`.

Differences with the paper's node: none in substance. The alternatives are described through all
optimal arms of `ν`, which under the hypothesis is the arm `a⋆` alone; the sum over `a ≠ a⋆` is
written over the arms of positive gap, the same set; the "in particular" sentence is the case of a
constant family.

### Incognita.Statements.P007.gravesLai_eq_zero_of_identifies (prop:gl-zero)

Read from the Lean: for a finite type `α` with at least two elements, a set `E` of kernels whose
laws are probability measures with finite mean, and a kernel `ν` with the same property and a unique
optimal arm `aStar`: if every `ν' ∈ E` with `ν' aStar = ν aStar` equals `ν`, then
`gravesLai E ν = 0`.

Differences with the paper's node: none; the finite-mean hypotheses are the paper's convention that
instances are families of laws of $\mathcal P_1$. As in the paper, `ν ∈ E` is not assumed.

### Incognita.Statements.P007.lower_bound_gravesLai (cor:lower)

Read from the Lean: for a finite type `α` with at least two elements (discrete σ-algebra), a
set `D` of probability measures with finite mean, an algorithm consistent (LMLExplore's sense) on
the kernels with all arms in `D`, a Markov kernel `ν` with all arms in `D` and a unique optimal arm,
and a real `c` with `ofReal c < gravesLai (productClass (fun _ ↦ D)) ν`: eventually in `n`,
`c log n` is at most the expected regret `E[∑_{t<n} Δ_{A_t}]` of the algorithm on `ν`.

Differences with the paper's node: the `liminf` in $[0,\infty]$ is in eventual form; the two are
equivalent (for `C > 0` every `c < C` is covered; for `C = 0` the paper's claim is trivial since
the regret is nonnegative, and the Lean statement claims nothing).

### Incognita.Statements.P007.not_isConsistent_const (lem:constant, consistency part)

Read from the Lean: for a finite type `α` with at least two elements, a set `E` of kernels that
contains a Markov kernel `ν` with finite means in which the arm `b` has a positive gap, the
algorithm that always plays `b` is not consistent on `E` in LMLExplore's sense.

Differences with the paper's node: this is the part "$\pi^b$ is not consistent (γ = 0)" of the
consequence of `lem:constant`; the other parts are the statements below.

### Incognita.Statements.P007.const_pullCount_regret (lem:constant(i))

Read from the Lean: for a finite type `α` with at least two elements (discrete σ-algebra), a Markov
kernel `ν` from `α` to `ℝ` with finite means, an arm `b` and `T ≥ 1`: under the run on `ν` of the
algorithm that draws every arm from the Dirac mass at `b`, the expected number of pulls of `b` in
the rounds `0, …, T - 1` is `T`, and the expected pseudo-regret after `T` rounds is
`gap ν b * T`.

Differences with the paper's node: none.

### Incognita.Statements.P007.uniform_pullCount_regret (lem:constant(ii))

Read from the Lean: for such an `α` with `K` elements, such a `ν` and `T ≥ 1`: under the run of the
algorithm that draws every arm from the uniform law on `α`, every arm `a` has an expected number of
pulls `T / K` in the rounds `0, …, T - 1`, and the expected pseudo-regret after `T` rounds is
`(T / K) ∑_a gap ν a`.

Differences with the paper's node: none.

### Incognita.Statements.P007.not_isAlphaConsistent_const (lem:constant, `γ`-consistency)

Read from the Lean: for such an `α`, a set `E` of kernels that contains a Markov kernel `ν` with
finite means in which `b` has a positive gap, and `γ ∈ [0, 1)`: it is false that, for every Markov
`ν' ∈ E` and every real `p > γ`, the expected pseudo-regret at `T` of the algorithm that always
plays `b`, divided by `T^p`, tends to `0`.

Differences with the paper's node: none.

### Incognita.Statements.P007.not_isSmarterThanUniform_const (lem:constant, smarter than uniform)

Read from the Lean: for the same `E`, `ν` and `b`, it is false that, for every Markov `ν' ∈ E`,
every arm `a` of gap `0` in `ν'` and every `T ≥ 1`, the algorithm that always plays `b` has
`E[N_a(T)] ≥ T / K`.

Differences with the paper's node: none.

### Incognita.Statements.P007.bernoulli_exists_suboptimal (lem:constant, example)

Read from the Lean: for a finite type `α` with at least two elements (discrete σ-algebra) and every
`b : α`, some kernel `ν` whose laws are all Bernoulli laws `Ber(p)`, `p ∈ [0, 1]`, is Markov, has
finite means and gives `b` a positive gap.

Differences with the paper's node: none; the parenthesis "(for example `ℬ^α`)" says that `ℬ^α` is a
class as in the sentence, that is that it contains such an instance.

### Incognita.Statements.P007.isSmarterThanUniform_uniform (lem:constant, uniform learner)

Read from the Lean: for every set `E` of kernels, every Markov `ν ∈ E`, every arm `a` of gap `0` and
every `T ≥ 1`, the uniform algorithm has `E[N_a(T)] ≥ T / K`.

Differences with the paper's node: none (the convention `ν_a ∈ 𝒫_1` is not assumed).

### Incognita.Statements.P007.not_isAlphaConsistent_uniform (lem:constant, uniform learner)

Read from the Lean: for a set `E` of kernels that contains a Markov kernel `ν` with finite means and
an arm of positive gap, and `γ ∈ [0, 1)`, the uniform algorithm is not `γ`-consistent on `E` (same
reading as for `not_isAlphaConsistent_const`).

Differences with the paper's node: none.

### Incognita.Statements.P007.not_isUniformlyFastConvergent_const (lem:constant, fast convergence)

Read from the Lean: for a finite type `α` with at least two elements (discrete σ-algebra), a set
`E` of kernels that contains a Markov kernel `ν` with finite means in which the arm `b` has a
positive gap, the algorithm that always plays `b` is not uniformly fast convergent on `E`: it is
false that `E[N_a(T)] / T^p → 0` for every Markov `ν' ∈ E`, every arm `a` of positive gap in `ν'`
and every `p ∈ (0, 1]`.

Differences with the paper's node: none; the other parts of the lemma are as above.

### Incognita.Statements.P007.not_isUniformlySuperFastConvergent_const (lem:constant, super-fast convergence)

Read from the Lean: under the same hypotheses, there is no real `C` such that the algorithm that
always plays `b` satisfies `E[N_a(T)] ≤ C log T / Δ_a²` for every Markov `ν' ∈ E`, every arm `a` of
positive gap in `ν'` and every `T ≥ 2`.

Differences with the paper's node: the paper takes `C > 0`; excluding every real `C` is the
stronger statement, and it is still true.

### Incognita.Statements.P007.ucb_pullCount_le (prop:ucb, first display)

Read from the Lean: for a finite type of at least two arms (discrete σ-algebra), every algorithm
whose policies are concentrated on the maximisers of `hoeffdingIndex`, every Markov kernel whose
laws are all concentrated on `[0, 1]`, every arm `a` of positive gap and every `T ≥ 1`, the expected
number of pulls of `a` in the rounds `0, …, T - 1` is at most
`8 log T / Δ_a² + 2 / Δ_a² + 5 / 4`.

Differences with the paper's node: none.

### Incognita.Statements.P007.ucb_isUniformlySuperFastConvergent (prop:ucb)

Read from the Lean: for such an algorithm, every Markov kernel with laws on `[0, 1]`, every arm of
positive gap and every `T ≥ 2`, `E[N_a(T)] ≤ 13 log T / Δ_a²`.

Differences with the paper's node: none (the paper's second inequality and "uniformly super-fast
convergent with the constant 13" are this one statement).

### Incognita.Statements.P007.ucb_isConsistent (prop:ucb)

Read from the Lean: such an algorithm is consistent (LMLExplore's `IsConsistent`) on the kernels
with laws on `[0, 1]`, and on the kernels whose laws are Bernoulli laws `Ber(p)`, `p ∈ [0, 1]`.

Differences with the paper's node: none.

### Incognita.Statements.P007.ucb_isUniformlyFastConvergent (prop:ucb)

Read from the Lean: such an algorithm is uniformly fast convergent on the same two classes: for
every Markov kernel of the class, every arm of positive gap and every `p ∈ (0, 1]`,
`E[N_a(T)] / T^p → 0`.

Differences with the paper's node: none.

### Incognita.Statements.P007.ucb_tail_pullCount (prop:ucb-tails)

Read from the Lean: for such an algorithm, every Markov kernel with laws on `[0, 1]`, every arm `a`
of positive gap and every `T ≥ 2`, the probability under the run that
`N_a(T) ≥ 10 log T / Δ_a²` is at most `1 / (log T)²`.

Differences with the paper's node: none for the display. The counts of the "Hence" sentence are this
statement (Definition `def:tails` with `f(n) = (log n)²`, `C = 10`, `C̃ = 1`, whose condition asks it
only of the instances with a unique optimal arm); the pseudo-regret is the statement below.

### Incognita.Statements.P007.ucb_tail_regret (prop:ucb-tails, last sentence)

Read from the Lean: for a finite type of `K ≥ 2` arms (discrete σ-algebra), an algorithm whose
policies are concentrated on the maximisers of `hoeffdingIndex`, a Markov kernel with laws on
`[0, 1]` and exactly one arm of gap `0`, and `n ≥ 2`: the probability under the run that the
pseudo-regret after `n` rounds is at least `10 (K - 1) log n / Δ_min` is at most
`(K - 1) / (log n)²`, where `Δ_min` is the infimum of the positive gaps.

Differences with the paper's node: none; the class of Definition `def:tails` is written out with the
paper's two constants, the same for every instance and every such algorithm.

### Incognita.Statements.P007.gravesLai_reduction (lem:gl-reduction)

Read from the Lean: for a finite type `α` with at least two elements, decidable equality and a
measurable space, a set `E` of kernels whose laws are probability measures with finite mean, a
kernel `ν` with the same property and a unique optimal arm `aStar` (`∀ a ≠ aStar, 0 < gap ν a`),
`gravesLai E ν` equals the infimum over `w : α → ℝ≥0` such that
`1 ≤ ∑_{a ≠ aStar} (w a : ℝ≥0∞) * klDiv (ν a) (ν' a)` for every `ν' ∈ alt E ν` with
`ν' aStar = ν aStar`, of `∑_{a ≠ aStar} (w a : ℝ≥0∞) * ofReal (gap ν a)`.

Differences with the paper's node: `w ∈ [0, ∞)^{α \ {a⋆}}` is written as `w : α → ℝ≥0` summed over
`Finset.univ.erase aStar`, which yields the identical infimum because `w aStar` never appears.

### Incognita.Statements.P007.mix_dirac (lem:mix)

Read from the Lean: for a probability measure `P` on `ℝ`, a real `x` and `η ∈ [0, 1)`, the mixture
`Q := ofReal (1 - η) • P + ofReal η • dirac x` is a probability measure with
`klDiv P Q ≤ ofReal (log (1 / (1 - η)))`; and if `id` is `P`-integrable, then `id` is
`Q`-integrable with `∫ y, id y ∂Q = (1 - η) * ∫ y, id y ∂P + η * x`.

Differences with the paper's node: none; `IsProbabilityMeasure Q` is made explicit in the
conclusion.

### Incognita.Statements.P007.klBer_basic (lem:kl)

Read from the Lean: for `p ∈ [0, 1)`, `LMLExplore.klBer p` is finite (`≠ ⊤`), continuous and
monotone on `[p, 1)`, vanishes at `p`, and is strictly positive on `(p, 1]`.

Differences with the paper's node: continuity and monotonicity are in `ℝ≥0∞`, agreeing with real
continuity and monotonicity on the finite values of `[p, 1)`.

### Incognita.Statements.P007.kinf_mono (lem:kinf-basic(i))

Read from the Lean: for a set `D` of probability measures on `ℝ` with finite mean, a probability
measure `P` on `ℝ` and reals `μ ≤ μ'`, `dInf D P μ ≤ dInf D P μ'`.

Differences with the paper's node: the unused second model `D'` of the preamble is omitted.

### Incognita.Statements.P007.kinf_anti (lem:kinf-basic(ii))

Read from the Lean: for sets `D ⊆ D'` of probability measures on `ℝ` with finite mean, a
probability measure `P` on `ℝ` and `μ ∈ ℝ`, `dInf D' P μ ≤ dInf D P μ`.

Differences with the paper's node: the unused `μ'` of the preamble is omitted.

### Incognita.Statements.P007.kinf_eq_top (lem:kinf-basic(iii))

Read from the Lean: for a set `D` of probability measures on `ℝ` with finite mean, a probability
measure `P` on `ℝ` and `μ ∈ ℝ` such that every `Q ∈ D` has `∫ x, id x ∂Q ≤ μ`, `dInf D P μ = ⊤`.

Differences with the paper's node: the unused `D'` and `μ'` of the preamble are omitted.

### Incognita.Statements.P007.kinf_eq_zero (lem:kinf-basic(iv))

Read from the Lean: for a set `D` of probability measures on `ℝ` with finite mean, a probability
measure `P ∈ D` and `μ < ∫ x, id x ∂P`, `dInf D P μ = 0`.

Differences with the paper's node: the unused `D'` and `μ'` of the preamble are omitted.

### Incognita.Statements.P007.kinf_unit_pos_lt_top (lem:kinf-unit(i), first claim)

Read from the Lean: for `P ∈ unitLaws` and `∫ x, id x ∂P < μ < 1`,
`0 < dInf unitLaws P μ` and `dInf unitLaws P μ < ⊤`.

Differences with the paper's node: none.

### Incognita.Statements.P007.kinf_unit_mean (lem:kinf-unit(i), second claim)

Read from the Lean: for `P ∈ unitLaws` with `∫ x, id x ∂P < 1`,
`dInf unitLaws P (∫ x, id x ∂P) = 0`.

Differences with the paper's node: the unused `μ` of the preamble is omitted.

### Incognita.Statements.P007.kinf_bernoulli (lem:kinf-unit(ii))

Read from the Lean: for `p : unitInterval` and `μ ∈ ℝ` with `(p : ℝ) ≤ μ < 1`, both
`dInf unitLaws (bernoulliMeasure 1 0 p) μ` and
`dInf (Set.range fun q : unitInterval ↦ bernoulliMeasure 1 0 q) (bernoulliMeasure 1 0 p) μ` equal
`klBer p μ`.

Differences with the paper's node: none (`Ber(p)` is automatically in `unitLaws`).

### Incognita.Statements.P007.kinf_finiteMean (lem:kinf-p1)

Read from the Lean: for every probability measure `P` on `ℝ` with `Integrable id P` and every
`μ ∈ ℝ`, `dInf {Q | IsProbabilityMeasure Q ∧ Integrable id Q} P μ = 0`.

Differences with the paper's node: none.

### Incognita.Statements.P007.kinf_gaussian (lem:kinf-gauss)

Read from the Lean: for every `μ₀ : ℝ`, `v : NNReal` with `0 < v`, and `μ ≥ μ₀`,
`dInf gaussianLaws (gaussianReal μ₀ v) μ = ofReal (1 / 2 * log (1 + (μ - μ₀)^2 / v))`.

Differences with the paper's node: none (`v : NNReal` with `0 < v` is the paper's `v > 0`).

### Incognita.Statements.P007.kinf_semiBounded (lem:semi(i))

Read from the Lean: for `P ∈ semiBoundedLaws` and `μ : ℝ`, `dInf semiBoundedLaws P μ = ⊤ ↔ 1 ≤ μ`;
and if `∫ x, id x ∂P ≤ μ` and `μ < 1`, then
`dInf semiBoundedLaws P μ ≤ ofReal (log ((1 - ∫ x, id x ∂P) / (1 - μ)))`.

Differences with the paper's node: the unused `ε` and `B` of the preamble are omitted.

### Incognita.Statements.P007.semiBounded_bestMean_lt_one_iff (lem:semi(ii))

Read from the Lean: for a finite type `α` with at least two elements and a measurable space, and a
kernel `ν` with `ν a ∈ semiBoundedLaws` for every `a`, `(⨆ a, ∫ x, id x ∂(ν a)) < 1` if and only
if `ν a ≠ dirac 1` for every `a`.

Differences with the paper's node: the unused `P`, `μ`, `ε` and `B` of the preamble are omitted.

### Incognita.Statements.P007.kinf_semiBounded_le_unit (lem:semi(iii))

Read from the Lean: for `P ∈ unitLaws` and `μ : ℝ`,
`dInf semiBoundedLaws P μ ≤ dInf unitLaws P μ`.

Differences with the paper's node: the unused `ε` and `B` of the preamble are omitted.

### Incognita.Statements.P007.momentLaws_basic (lem:semi(iv))

Read from the Lean: for `ε > 0` and `B > 0`, every `Q ∈ momentLaws ε B` is a probability measure
with `Integrable id Q` and `∫ x, |x| ∂Q ≤ B ^ (1 / (1 + ε))`; `dirac 0 ∈ momentLaws ε B`; and for
every `x` with `B < |x| ^ (1 + ε)`, `dirac x ∉ momentLaws ε B`.

Differences with the paper's node: the unused `P` and `μ` of the preamble are omitted.

### Incognita.Statements.P007.kurtosis_ge_one (lem:kurt(i))

Read from the Lean: for every probability measure `P` on `ℝ` with `Integrable (fun x ↦ x ^ 4) P`
and `0 < variance id P`, `1 ≤ kurtosis P`.

Differences with the paper's node: the unused `κ > 1` of the preamble is omitted.

### Incognita.Statements.P007.kurtosis_affine (lem:kurt(ii))

Read from the Lean: for `κ > 1`, `c : ℝ`, `b > 0`, a probability measure `P` on `ℝ`, and
`φ x := c + b * x`: if `Integrable (fun x ↦ x ^ 4) P` and `0 < variance id P`, then
`kurtosis (P.map φ) = kurtosis P`; `P.map φ ∈ kurtosisLaws κ ↔ P ∈ kurtosisLaws κ`; and for every
`μ : ℝ`, `dInf (kurtosisLaws κ) (P.map φ) (φ μ) = dInf (kurtosisLaws κ) P μ`.

Differences with the paper's node: none.

### Incognita.Statements.P007.kurtosisLaws_witnesses (lem:kurt(iii))

Read from the Lean: for `κ > 1`, `bernoulliMeasure 1 0 (Set.projIcc 0 1 zero_le_one (1 / 2))` lies
in `kurtosisLaws κ`, and for every `μ₀ : ℝ` and `v : NNReal` with `0 < v`,
`gaussianReal μ₀ v ∈ kurtosisLaws κ ↔ 3 ≤ κ`.

Differences with the paper's node: none (`Set.projIcc 0 1 zero_le_one (1 / 2)` is the `unitInterval`
parameter `1 / 2`, avoiding tactic proofs in the type).

### Incognita.Statements.P007.kurtosisLaws_exclusions (lem:kurt(iv))

Read from the Lean: for `κ > 1`, `dirac x ∉ kurtosisLaws κ` for every `x : ℝ`, and
`bernoulliMeasure 1 0 p ∉ kurtosisLaws κ` for every `p : unitInterval` with `0 < p < 1` and
`p (1 - p) < 1 / (κ + 3)`.

Differences with the paper's node: none.

### Incognita.Statements.P007.classes_mono (lem:classes(i))

Read from the Lean: for a finite type `α` with at least two elements (discrete σ-algebra), sets
`E ⊆ E'` of kernels, an algorithm `π`, `C > 0` and `γ ∈ [0, 1)`: if `π` is `γ`-consistent on `E'`
(for every Markov `ν ∈ E'` and `p > γ`, `R_T / T^p → 0`) then on `E`; likewise for LMLExplore's
consistency, for uniform fast convergence, for uniform super-fast convergence with the constant `C`
and for being smarter than the uniform learner.

Differences with the paper's node: the horizon-dependent consistency of def:consistent (a property
of families, not of the learner `π` of the lemma) is not included; `γ'` is omitted.

### Incognita.Statements.P007.isAlphaConsistent_mono (lem:classes(ii))

Read from the Lean: for `0 ≤ γ ≤ γ' < 1`, an algorithm that is `γ`-consistent on a set `E` of
kernels is `γ'`-consistent on `E`.

Differences with the paper's node: none (`E'`, `C` omitted).

### Incognita.Statements.P007.isConsistent_isUniformlyFastConvergent (lem:classes(iii))

Read from the Lean: an algorithm consistent on `E` (LMLExplore) is uniformly fast convergent on
`E`: for every Markov `ν ∈ E`, every arm `a` with `0 < gap ν a` and every `p ∈ (0, 1]`,
`E[N_a(T)] / T^p → 0`.

Differences with the paper's node: none (`E'`, `C`, `γ`, `γ'` omitted).

### Incognita.Statements.P007.isUniformlySuperFastConvergent_isConsistent (lem:classes(iv))

Read from the Lean: for `C > 0`, an algorithm with `E[N_a(T)] ≤ C log T / gap ν a ^ 2` for every
Markov `ν ∈ E`, every arm of positive gap and every `T ≥ 2` is consistent on `E` and uniformly fast
convergent on `E`.

Differences with the paper's node: none.

### Incognita.Statements.P007.isConsistentFamily_const (lem:classes(v))

Read from the Lean: if `π` is consistent on `E` (LMLExplore), the family `fun _ ↦ π` is
`0`-consistent as a horizon-dependent learner: for every Markov `ν ∈ E` and every `p > 0`, the
expected regret of `π` at horizon `T`, divided by `T^p`, tends to `0`.

Differences with the paper's node: none.

### Incognita.Statements.P007.rewardByCount_stack (lem:stack)

Read from the Lean: for a finite type of at least two arms, a Markov kernel `ν` and any sequence
`(A, R)` on a probability space `(Ω, P)` that is an algorithm–environment sequence of `π` with the
bandit `ν`, under `P ⊗ streamMeasure ν` on `Ω × (ℕ → α → ℝ)`: the variables
`rewardByCount A R a s` (`s ≥ 1`; the reward of the round of the `s`-th pull of `a`, or the
auxiliary entry `ω.2 s a` if there is no such round) are mutually independent, each with law
`ν a`; and at every point and every round `t`, if `a` has been pulled before `t`, its empirical
mean is the average of `rewardByCount A R a j` over `j ∈ [1, N_a(t)]`.

Differences with the paper's node: none in substance; the auxiliary array is indexed by `ℕ` (its
entries `s = 0` are unused).

### Incognita.Statements.P007.ucb_ae_action_mem_argmax (lem:ucb-basic(a))

Read from the Lean: for an algorithm whose policies are concentrated on the maximisers of
`hoeffdingIndex`, and a Markov kernel with laws on `[0, 1]`, almost surely under the run, at every
round `t` the arm pulled maximises `hoeffdingIndex t` of the history before `t`.

Differences with the paper's node: stated on the run rather than on the enlarged run (the event
depends on the run only).

### Incognita.Statements.P007.ucb_prob_underestimate_le (lem:ucb-basic(b))

Read from the Lean: for such an algorithm and kernel, an arm `aStar` of gap `0` and `t ≥ 1`, the
probability that `aStar` has been pulled before `t` and its index at `t` is at most the best mean
`⨆ b, ∫ x, id x ∂(ν b)` is at most `1 / (t + 1)³`.

Differences with the paper's node: as for (a).

### Incognita.Statements.P007.ucb_pullCount_decomp (lem:ucb-decomp)

Read from the Lean: for such an algorithm and kernel, an arm `a` of positive gap `Δ`, an arm
`aStar` of gap `0`, `T ≥ 1` and `u = max 1 ⌈8 log T / Δ²⌉₊`: almost surely under
`trajMeasure ⊗ streamMeasure ν`, `N_a(T)` is at most `u`, plus the number of rounds `t ∈ [1, T)`
at which `aStar` has been pulled and has index at most the best mean, plus the number of `s ≥ u`
such that the average of `rewardByCount … a j` over `j ∈ [1, s]` exceeds the mean of `ν a` by more
than `Δ / 2` (in `[0, ∞]`).

Differences with the paper's node: none.

### Incognita.Statements.P007.ucb_terms_le (lem:ucb-terms)

Read from the Lean: under the same hypotheses, the expectation under `trajMeasure ⊗ streamMeasure ν`
of the second term above is at most `1 / 4`, and that of the third term at most `2 / Δ²` (lower
integrals in `[0, ∞]`).

Differences with the paper's node: none.

### Incognita.Statements.P007.uniform_isPairwiseSymmetricOptimal_isMonotonic (lem:gms-classes(i))

Read from the Lean: for a finite type of at least two arms (discrete σ-algebra) and every set `E`
of kernels, LML's uniform algorithm (every arm drawn from the uniform law, whatever the history) is
pairwise symmetric for optimal arms on `E` and monotonic on `E`.

Differences with the paper's node: none.

### Incognita.Statements.P007.not_isPairwiseSymmetricOptimal_const (lem:gms-classes(ii))

Read from the Lean: if `E` contains a Markov kernel `ν` with finite means and two distinct arms
`a`, `b` of gap `0` with `ν a = ν b`, the algorithm that always pulls `b` is not pairwise symmetric
for optimal arms on `E`.

Differences with the paper's node: none.

### Incognita.Statements.P007.not_isPairwiseSymmetricOptimal_const_bernoulli (lem:gms-classes(ii), example)

Read from the Lean: for every arm `b`, the algorithm that always pulls `b` is not pairwise
symmetric for optimal arms on the kernels whose laws are all Bernoulli laws.

Differences with the paper's node: the parenthesis "(for example `ℬ^α`)" says that `ℬ^α` is such a
class; the statement freezes the resulting conclusion.

### Incognita.Statements.P007.not_isMonotonic_switch (lem:gms-classes(iii))

Read from the Lean: for arms `b ≠ c`, `switchAlgorithm b c` (pull `b` at round `0`, then `b` if the
reward of round `0` is at most `1/2`, else `c`) is not monotonic on the kernels whose laws are all
Bernoulli laws.

Differences with the paper's node: none.

### Incognita.Statements.P007.upperTailedRegret_of_pullCount (lem:tails(i))

Read from the Lean: for a finite type of `K ≥ 2` arms, a set `E` of kernels, `f` positive on
`n ≥ 2`, an algorithm `π` and `C, C̃ > 0` such that, for every Markov `ν ∈ E` with a unique arm of
gap `0`, every arm `a` of positive gap and every `n ≥ 2`,
`P(N_a(n) ≥ C log n / Δ_a²) ≤ C̃ / f(n)`: then for every such `ν` and `n ≥ 2`,
`P(regret_n ≥ (K - 1) C log n / Δ_min) ≤ (K - 1) C̃ / f(n)`, where `regret_n` is the pseudo-regret
and `Δ_min` the infimum of the positive gaps.

Differences with the paper's node: none (the convention `ν_a ∈ 𝒫_1` is not assumed).

### Incognita.Statements.P007.not_hasUpperTailed_const (lem:tails(ii))

Read from the Lean: for `f` positive on `n ≥ 2` and unbounded on `{2, 3, …}`, and a set `E`
containing a Markov kernel `ν` with finite means, a unique arm of gap `0` and `0 < gap ν b`, the
algorithm that always pulls `b` has neither `f`-upper tailed counts nor `f`-upper tailed
pseudo-regret on `E` (no constants `C, C̃ > 0` work).

Differences with the paper's node: none.

### Incognita.Statements.P007.not_hasUpperTailed_const_bernoulli (lem:tails(ii), example)

Read from the Lean: for such an `f` and every arm `b`, the same conclusion on the kernels whose laws
are all Bernoulli laws.

Differences with the paper's node: as for the example of lem:gms-classes(ii).

### Incognita.Statements.P007.family_const_iff (lem:family)

Read from the Lean: for every set `E` of kernels, algorithm `π`, reals `γ, C` and `f : ℕ → ℝ`, the
constant family `fun _ ↦ π` has each of the eight family properties (γ-consistency, uniform fast
convergence, uniform super-fast convergence with `C`, smarter than uniform, pairwise symmetric,
monotonic, `f`-upper tailed counts, `f`-upper tailed pseudo-regret) if and only if `π` has the
corresponding anytime property.

Differences with the paper's node: `γ`, `C`, `f` range over all values, not only the paper's
ranges (a stronger statement).

## Open problems

- Every claim of `lem:constant` and of `prop:ucb-tails`, the two results that were only partly
  frozen, now has its frozen statement (SC1–SC4 of `statement-corrections.md`).
- No node seems false or ill-posed.
