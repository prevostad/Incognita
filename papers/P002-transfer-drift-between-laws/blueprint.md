# Blueprint of P002-transfer-drift-between-laws

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:laws | definition | `Incognita.TransferBandits.probVecs`, `lawVec`, `vecMean`, `vecKL`, `vecKs` | `𝒫_S`, the vector of a law, `m`, `KL`, `K_S`; `Incognita/TransferBandits/LawDrift.lean` |
| def:ipm | definition | `Incognita.TransferBandits.ipm`, `IsTestClass`, `tvClass`, `ksClass`, `w1Class`, `meanClass`, `HasMeanProperty` | `d_𝓕` and the four examples; `(M)` is `HasMeanProperty` |
| def:model | definition | `Incognita.TransferBandits.supportBandits`, `bestMean`; reused from P003: `TransferAlgorithm`, `gameMeasure`, `constSize`, `onlineCount` | laws of the game are kernels carried by `S` |
| def:class | definition | `Incognita.TransferBandits.lawDriftClass`, `IsLawConsistent` | `Θ`, `Cons(N')` |
| def:constant | definition | `Incognita.TransferBandits.altPairs`, `programme`, `driftConstant`, `armConstant`, `IsKLProj` | `Γ_a(μ)`, `J_a(x,c;μ)`, `D_a(c)`; `Q⋆`, `Q'⋆` through `IsKLProj` |
| def:algo | definition | `Incognita.TransferBandits.klucbLawTransfer` | with `explorationRate`, `lawIndex`, `empVec`, `lawStat`, `statIndex`, `lawPolicyMeasure`; `Incognita/TransferBandits/LawTransferAlgorithm.lean` |
| prop:lower | frozen | `Incognita.Statements.P002.lower_bound` | |
| thm:main | frozen | (i) `Incognita.Statements.P002.upper_bound_klucb`; (ii) `Incognita.Statements.P002.upper_bound_transfer` | |
| cor:optimal | frozen | `Incognita.Statements.P002.optimal_isLawConsistent`, `…optimal_tendsto_pulls`, `…optimal_tendsto_regret`, `…optimal_regret_lower` | one theorem per claim |
| prop:order | frozen | (a) `Incognita.Statements.P002.order_mean`; (b) `…order_le_mean`; (c) `…order_chain` | |
| prop:criteria | frozen | (a) `Incognita.Statements.P002.criteria_gain_over_mean`; (b) `…criteria_source_helps` (first sentence), `…criteria_source_helps_mean` (the mean gap) | |
| prop:threshold | frozen | (a) `Incognita.Statements.P002.threshold_iff`; (b) `…threshold_mean_w1`; (c) `…threshold_tv`, `…threshold_tv_attained` (the maximum over `α`); the maximum `ω_d` and the minimum `G^d` `…threshold_attained` | `ω_d` is `reachGain`, `G^d` is `thresholdKL`; the attainments resolve SC1 (decision 19) |
| prop:order (b) | proof | `Incognita.P002.order_le_mean` | `Incognita/P002/Order.lean`; `Incognita.TransferBandits.driftConstant_le_of_ipm_le` (formalisation.tex, flem:order-mono) and `vecKs_lawVec_pos` (`K_0 > 0`, flem:ks-pos), in `Incognita/TransferBandits/LawDriftOrder.lean` |
| prop:order (c) | proof | `Incognita.P002.order_chain` | `Incognita/P002/Order.lean`; `driftConstant_le_of_ipm_le` with `ipm_ksClass_le_ipm_tvClass`, `ipm_w1Class_le_ipm_ksClass` (Abel summation `abs_sum_mul_sub_le`, formalisation.tex, flem:abel) and `abs_vecMean_sub_le_ipm_w1Class` (lem:ipm-order) |
| prop:order (a) | proof | `Incognita.P002.order_mean` | `Incognita/P002/Order.lean`; `Incognita.TransferBandits.ofReal_driftConstant_meanClass` from `programme_meanClass` (`J^mean(x,c) = x K_0 + c K'_0`, formalisation.tex, flem:programme-mean), which uses `exists_vecMean_eq_vecKL_le` (flem:mix) instead of the projections `Q⋆`, `Q'⋆`; `K_0, K'_0 < ∞` by `vecKs_ne_top` (flem:ks-finite); all in `Incognita/TransferBandits/LawDriftMean.lean` |
| prop:criteria (b), mean gap | proof | `Incognita.P002.criteria_source_helps_mean` | `Incognita/P002/Criteria.lean`; `Incognita.TransferBandits.ofReal_driftConstant_meanClass_lt_iff` (formalisation.tex, flem:criteria-mean): below `μ⋆ + L_a` from prop:order (a), above it from `ofReal_driftConstant_meanClass_lt` (flem:mean-high, a direct bound, as the paper's route through lem:criterion-point and `Q⋆` is not needed); `LawDriftMean.lean` |
| prop:tv (a) | proof | `Incognita.P002.tv_projections` | `Incognita/P002/TV.lean`; `Incognita.TransferBandits.vecMean_eq_of_isKLProj` (`m(Q'⋆) = μ⋆ - L_a` when `K'_0 > 0`, part of lem:projection, formalisation.tex, flem:proj-level), `vecMean_sub_le_mul_ipm_tvClass` and `eq_of_vecMean_sub_eq_mul_ipm_tvClass` (flem:tv-width); `Incognita/TransferBandits/LawDriftTV.lean` |
| lem:ipm-order | lemma | (added by prove), the order only: `Incognita.TransferBandits.abs_vecMean_sub_le_ipm_w1Class`, `…ipm_w1Class_le_ipm_ksClass`, `…ipm_ksClass_le_ipm_tvClass` | the Abel identity itself is replaced by the bound `abs_sum_mul_sub_le` (flem:abel); the mean property of the four examples: `hasMeanProperty_meanClass`, `hasMeanProperty_tvClass` (`LawDriftChecks.lean`) and the three inequalities above |
| prop:threshold (a) | proof | `Incognita.P002.threshold_iff` | `Incognita/P002/Threshold.lean`; `Incognita.TransferBandits.driftConstant_eq_zero_iff` from `programme_zero_eq_mul_thresholdKL` (via `exists_reachGain_eq`) and `one_le_programme_zero_of_forall_pos` (lem:J-zero); `Incognita/TransferBandits/LawDriftCompact.lean` |
| prop:threshold (b) | proof | `Incognita.P002.threshold_mean_w1` | `Incognita/P002/Threshold.lean`; mean gap: `Incognita.TransferBandits.reachGain_meanClass` (`LawDriftChecks.lean`); `W₁`: `Incognita.TransferBandits.reachGain_w1Class` from `reachGain_eq_min` (formalisation.tex, flem:reach-min, flem:reach-w1); `G^d = K'_0`: `thresholdKL_eq_vecKs` (flem:threshold-ks); all in `Incognita/TransferBandits/LawDriftReach.lean` |
| prop:threshold (c) | proof | `Incognita.P002.threshold_tv` | `Incognita/P002/Threshold.lean`; `Incognita.TransferBandits.reachGain_tvClass` (`LawDriftReach.lean`, formalisation.tex, flem:reach-tv), from `ipm_tvClass` (lem:ipm (c)) |
| prop:threshold (`ω_d`, `G^d` attained) | proof | `Incognita.P002.threshold_attained` | `Incognita/P002/Threshold.lean`; `ω_d`: `exists_reachGain_eq`; `G^d`: `J(0, 1; μ⋆) = G^d` (`programme_zero_eq_mul_thresholdKL`), whose minimum over `Γ_a(μ⋆)` (nonempty by `(δ_{x_max}, δ_{x_max})`) is attained (`exists_programme_eq`), and the source member `q'` of the minimiser satisfies `m(q') + ω_d(q') ≥ μ⋆` |
| prop:threshold (c), maximum attained | proof | `Incognita.P002.threshold_tv_attained` | `Incognita/P002/Threshold.lean`; `threshold_tv`, then Mathlib's `IsCompact.isGreatest_sSup` on the image of the compact set `{0 ≤ w ≤ q', ∑ w ≤ L_a}` |
| prop:criteria (a) | proof | `Incognita.P002.criteria_gain_over_mean` | `Incognita/P002/Criteria.lean`; `Incognita.TransferBandits.driftConstant_lt_meanClass_iff` from `driftConstant_lt_iff_one_lt_programme` (lem:criterion-point), `exists_programme_eq` (lem:J (a)), and `eq_of_isKLProj` (uniqueness part of lem:projection); `Incognita/TransferBandits/LawDriftProj.lean` |
| prop:criteria (b), general | proof | `Incognita.P002.criteria_source_helps` | `Incognita/P002/Criteria.lean`; `Incognita.TransferBandits.ofReal_driftConstant_lt_inv_vecKs_iff` from `driftConstant_lt_iff_one_lt_programme`, `exists_programme_eq`, `eq_of_isKLProj` and `vecKL_eq_zero_iff` (Gibbs); `LawDriftProj.lean` |
| prop:tv (b) | proof | `Incognita.P002.tv_strict_gain` | `Incognita/P002/TV.lean`; from `tv_projections` (prop:tv (a)) and `criteria_gain_over_mean` (prop:criteria (a)) |
| prop:tv (c) | proof | `Incognita.P002.tv_strict_gain_self` | `Incognita/P002/TV.lean`; both projections are tilts of `ν_a` (`Incognita.TransferBandits.exists_mul_eq_of_isKLProj`, lem:projection), equal at two atoms only if `λ = λ'` and `λ' L_a = 0`; then `tv_strict_gain` (prop:tv (b)) |
| cor:optimal (claim 4) | proof | `Incognita.P002.optimal_regret_lower` | `Incognita/P002/LowerBound.lean`; `lower_bound` (prop:lower) for each suboptimal arm, where `c̄_a = c_a` (`limsup_div_log_eq_ofReal`), then `liminf` of a weighted sum in `ℝ≥0∞` (superadditivity); does not use thm:main |
| prop:bernoulli | frozen | `Incognita.Statements.P002.bernoulli_no_gain` | |
| prop:bernoulli | proof | `Incognita.P002.bernoulli_no_gain` | `Incognita/P002/NoGain.lean`; from `exists_isKLProj`, `isKLProj_eq_zero_of_eq_zero`, `criteria_gain_over_mean`, `order_le_mean`, and `order_mean` |
| prop:w1 | frozen | `Incognita.Statements.P002.w1_no_gain` | |
| prop:w1 | proof | `Incognita.P002.w1_no_gain` | `Incognita/P002/W1.lean`; the projections `Q⋆`, `Q'⋆` of `ν_a` at `μ⋆` and `μ⋆ - L_a` are in likelihood-ratio order (`Incognita.TransferBandits.apply_mul_apply_le_of_isKLProj`, Step 1, from the tilts `exists_mul_eq_of_isKLProj`), so `W₁(Q⋆, Q'⋆) ≤ m(Q⋆) - m(Q'⋆) ≤ L_a` (`ipm_w1Class_le_of_lr`, Step 2, through `sum_mul_sub_nonneg_of_lr` instead of the distribution functions of lem:lr and the Abel summation); then `criteria_gain_over_mean`, `order_le_mean`, `order_mean`, as in prop:bernoulli; `Incognita/TransferBandits/LawDriftLR.lean` |
| prop:tv | frozen | (a) `Incognita.Statements.P002.tv_projections`; (b) `…tv_strict_gain`; (c) `…tv_strict_gain_self` | |
| lem:ipm | frozen | (a) `Incognita.Statements.P002.ipm_pseudometric`; (b) `…ipm_convex`; (c) `…ipm_tv`; (d) `…ipm_continuous` | |
| lem:ipm-order | frozen | the Abel identity `Incognita.Statements.P002.ipm_order_abel`; the order and `(M)` `…ipm_order` | |
| lem:lsc | frozen | (a) `Incognita.Statements.P002.lsc_vecKL`; (b) `…lsc_inf` | (b) with `𝒵` nonempty (E1, resolved by version 3: no frozen statement changes) |
| lem:projection | frozen | binding case `Incognita.Statements.P002.projection`; case `ℓ ≤ m(ρ)` `…projection_of_le` | |
| lem:lr | frozen | `Incognita.Statements.P002.lr_order` | |
| lem:J | frozen | (a), (b) `Incognita.Statements.P002.programme_attained`; (c) `…programme_concave` | |
| lem:J-zero | frozen | `Incognita.Statements.P002.programme_tendsto_zero` | |
| lem:delta | frozen | `Incognita.Statements.P002.exploration_rate` | |
| lem:kl-lower | frozen | `Incognita.Statements.P002.kl_lower` | |
| lem:criterion-point | frozen | `Incognita.Statements.P002.criterion_point` | |
| lem:weak-duality | frozen | `Incognita.Statements.P002.weak_duality` | |
| lem:types | frozen | `Incognita.Statements.P002.types` | (a), (b), (c) in one statement; `κ_q(θ)` is `Incognita.TransferBandits.tvRate` (`LawDriftRate.lean`, decision 18) |
| lem:D | frozen | (a), (b) `Incognita.Statements.P002.constant_sup`; the case `μ⋆ = x_max` `…constant_degenerate` | |
| lem:index | frozen | `Incognita.Statements.P002.index_attained` | |
| lem:decomposition | frozen | `Incognita.Statements.P002.decomposition` | on the law of the game (decision 16) |
| lem:optimal-arm | frozen | `Incognita.Statements.P002.optimal_arm` | on the law of the game (decision 16) |
| lem:sub-reduction | frozen | `Incognita.Statements.P002.sub_reduction`; the minimum `Φ_s` `…sub_reduction_attained` | on the stacks (decision 17); the attainment resolves SC2 (decision 19) |
| lem:sub-kl | frozen | `Incognita.Statements.P002.sub_kl` | on the stacks (decision 17) |
| lem:sub-constant | frozen | `Incognita.Statements.P002.sub_constant` | on the law of the game (decision 16) |
| lem:deviation | frozen | `Incognita.Statements.P002.deviation` | i.i.d. draws (decision 15) |
| lem:source | frozen | `Incognita.Statements.P002.source_moment` | i.i.d. draws (decision 15) |
| cite:GMS19-6 | lemma | for the transfer game directly: `Incognita.P003.fundamental_inequality` ([INC-P003, cor:fundamental]) | replaces Step 1 of the proof of prop:lower (the source as forced pulls of a `2K`-armed bandit); used in `Incognita.P002.exp_neg_le_one_sub_integral_onlineCount` |
| cite:GMS19-11 | lemma | (added by prove) | |
| lem:ipm | lemma | `Incognita.TransferBandits.ipm_triangle`, `ipm_mix_eq`, `abs_ipm_sub_ipm_le`, `continuous_ipm` | `Incognita/TransferBandits/LawDriftCompact.lean` (`ipm_tvClass` in `LawDriftChecks.lean`) |
| lem:ipm-order | lemma | (added by prove) | |
| lem:lsc | lemma | second-argument continuity: `Incognita.TransferBandits.continuousOn_vecKL`; (a), first claim (`KL` on `𝒫_S²`): `lowerSemicontinuousOn_vecKL` (the factor `β` not needed so far); (b) for `K_S(·, ℓ)` in the law: `eventually_lt_vecKs` | `LawDriftCompact.lean`; continuity on `𝒫_S` into `ℝ≥0∞` suffices for compactness attainment in Section 6; (a) on `𝒫_S × 𝒫_S`, from the coordinate terms `r log (r/q) + q - r` (lower semicontinuous on `[0,∞)²`); (b) only for the infimum `K_S` (used by lem:sub-kl), by compactness of the sublevel set of `(r, q) ↦ KL(r, q)` over `𝒫_S × {m ≥ ℓ}` instead of the general parametric statement; the semicontinuity in the level `ℓ` from the left (proof of thm:main (i)): `eventually_lt_vecKs_nhdsLT` |
| lem:types | lemma | (a), (b): `Incognita.TransferBandits.measure_empVec_eq_le` (one type: `P(q̂_n = r) ≤ exp (-n K)` for `K ≤ KL(r, q)`), `measure_empVec_mem_le` (union bound over the at most `(n + 1)^|S|` types); (c): not proved (neither `κ_q(θ) > 0` nor `P(TV(q̂_n, q) ≥ θ) ≤ (n + 1)^|S| exp (-n κ_q(θ))`); substitute available: LMLExplore's `LMLExplore.measure_sum_abs_empirical_preimage_sub_ge_le` (`P(ε ≤ ∑_y |q̂_n(y) - q(y)|) ≤ (2^|S| - 2) exp (-n ε² / 2)`, through the cells of a map `ℝ → S`), that is `(2^|S| - 2) exp (-2 n θ²)` in TV: a different bound (other prefactor, rate `2θ² ≤ κ_q(θ)` by Pinsker), neither implies the other; later proofs (lem:source, lem:sub-kl, lem:sub-constant) must use it, or the Pinsker bound `κ_q(θ) ≥ 2θ²` (in `ℓ¹`: `θ²/2`, as lem:deviation does), in place of `κ_q` | `Incognita/TransferBandits/LawDriftTypes.lean`; draws `X j` independent with law `P` carried by `S`, the empirical vector written with the counts of `lawStat`; (b) by a likelihood-ratio bound (`∏_{j<n} r(X_j)/q(X_j) = exp (n KL)` on `{q̂_n = r}`, of expectation `≤ 1`) instead of counting the sequences of a type |
| lem:projection | lemma | `Incognita.TransferBandits.exists_isKLProj`, `isKLProj_eq_zero_of_eq_zero`, `eq_of_isKLProj`, `vecMean_eq_of_isKLProj`, `vecKs_pos`, `vecKs_ne_top`, `exists_mul_eq_of_isKLProj` | existence via compactness (`LawDriftProj.lean`), support restriction via mass shift to `x_max`, uniqueness via strict concavity of `log`; the tilted form `Q(y) (1 - λ (y - ℓ)) = ρ(y)` on all of `S`, `0 < λ ≤ 1/(x_max - ℓ)`, in `LawDriftTilt.lean`: the paper's construction (Step 1, intermediate value theorem; when `ρ(x_max) > 0` an explicit point `λ₁` with `h(λ₁) > 0` replaces the limit `h → ∞`) and optimality (Step 2, `vecKL_le_of_mul_eq`), then uniqueness `eq_of_isKLProj` |
| lem:lr | lemma | in the form used by prop:w1: `Incognita.TransferBandits.sum_mul_sub_nonneg_of_lr` | likelihood-ratio order gives `∑_y g(y)(P - P')(y) ≥ 0` for nondecreasing `g` (symmetrised double sum), which contains `m(Q) ≥ m(P)` and replaces `F_Q ≤ F_P`; `LawDriftLR.lean` |
| lem:J | lemma | (a) `Incognita.TransferBandits.exists_programme_eq`, (c) increment bound `programme_add_mul_vecKs_le` | `LawDriftCompact.lean`; finiteness (b) and concavity/continuity on `(0,∞)` in `Incognita/P002/Programme.lean` (rows lem:J (a), (b) and lem:J (c) below) |
| lem:J-zero | lemma | `Incognita.TransferBandits.one_le_programme_zero_of_forall_pos` | `LawDriftCompact.lean` (the `1 ≤ J(x,c)` implication used by prop:threshold (a)); the limit itself: `tendsto_programme_nhdsGT_zero` |
| lem:D | lemma | Step 3 of the proof only (strict pairs): `Incognita.P002.exists_strict_pair`, with `exists_perturbation` | `Incognita/P002/LowerBound.lean`; from `J(x, c; μ) < 1` and `x > 0`, a pair with `m(q) > μ`, `d(q, q') < l`, finite divergences and `x K + c K' < 1` (`x_max > μ` is derived, not assumed); the supremum form (a) and the margin (b) are not needed by prop:lower |
| lem:index | lemma | (added by prove) | |
| def:proof-notation | definition | written in the frozen statements | `Δ_a = bestMean ν - (ν a)[id]`, `η`, `θ`, admissible `ε` and the counts `A_T`, `B_T` are written out where they are used (decisions 16, 17); no Lean object |
| lem:decomposition | lemma | for a fixed source data `s`, along a run of a section of the learner (an LML bandit algorithm playing `π_n(s, ·)`, `exists_algorithm_section`): pathwise `Incognita.TransferBandits.pullCount_le_one_add_card_add_card` (a.s.), in expectation `lintegral_pullCount_le_one_add_sum_add_sum` | `Incognita/TransferBandits/LawTransferRun.lean`; from the run lemmas `action_ae_eq_of_lt` (rounds `n < K` pull `(Fintype.equivFin α).symm n`) and `index_le_index_action` (rounds `n ≥ K` pull a maximiser: the uniform law on the maximisers charges no other arm); split at `U_i(t) ≤ c` and `c < U_a(t)` instead of the paper's `< c` and `≥ c` (same deterministic argument; the strict inequality lets lem:sub-reduction do without lem:index); Lean round `n` is the paper's `t + 1` with `t = n` |
| lem:optimal-arm | proof | `Incognita.P002.optimal_arm` | `Incognita/P002/OptimalArm.lean`; the paper's argument with its strict event and its constants: pathwise, `U_{i⋆}(t) < μ⋆ - ε` and `δ_t > Λ` give `N_{i⋆}(t) H(ν̂_{i⋆}(t)) > δ_t - Λ` (`Incognita.P002.lt_mul_iInf_vecKL_of_lawIndex_lt`, with the minimiser of `H` for every nonnegative vector, `exists_mem_vecKL_eq_iInf_of_nonneg`, from `continuousOn_vecKL_of_nonneg` of `Index.lean`, made public); one round by the union over the number of pulls `m ≥ 1` (LMLExplore's `measure_exists_lt_pullCount_armObs_le`) and `deviation` with `ϱ = η/2` (`measure_statIndex_lt_le`); `E[A_T | source] ≤ e^Λ (1 + C₂ (1 + log log T))` with `card_explorationRate_le`, `sum_exp_neg_explorationRate_le` (`sum_measure_statIndex_lt_le`); then source by source on the law of the game (a section of the learner, `onlineKernel_apply_eq_map_trajMeasure`), `q̄'` and `E e^Λ ≤ C₁` from `source_moment`; `C₂ < ∞` by Pinsker (`tsum_add_one_pow_mul_ereal_exp_mul_tvRate_lt_top`); the library's `sum_measure_statIndex_le_le` (non-strict event, level `ε/2`, Pinsker's rate, factor `e`) does not give the frozen constants |
| lem:optimal-arm | lemma | for a fixed source data, Steps 1–3: `Incognita.TransferBandits.explorationRate_le_or_lt_mul_deviation` (Steps 1–2, pathwise), `sum_measure_statIndex_le_le` (Step 3: `∑_{t ∈ [K,T)} P(U_i(t) ≤ m(ν_i) - ε) ≤ e^Λ + ∑_{t<T} ∑_{m≤t} (m+1)^|S| exp(-(δ_t - Λ - 1) - m θ κ)`) | `Incognita/TransferBandits/LawTransferOptimalArm.lean`; the source enters through any `q'` with `d(ν_i, q') ≤ L_i - ϱ` and `N'_i KL(ν̂'_i, q') ≤ Λ` (the `q̄'` of lem:source with `ϱ = η/2`); no minimiser of `H`: `N H < δ_t - Λ` gives a `q` of the constraint set directly; level `ε/2` in lem:deviation so that the index is strictly above `m(ν_i) - ε`, whence the event `N H > δ_t - Λ - 1` (factor `e`); the union over the number of pulls through LMLExplore's `measure_exists_lt_pullCount_armObs_le`.; the sum over `t` with lem:delta: `sum_sum_exp_neg_explorationRate_le`, whence `sum_measure_statIndex_le_le_log_log` (`E[A_T | source] ≤ e^Λ + e^{Λ+1} (2 + log log T) C₂`, the factor `e` from the level `ε/2`, the `2` from the round `t = 0`); the integration over the source data is done in `exists_lintegral_onlineCount_le` (proof of thm:main (i)) |
| lem:sub-reduction | lemma | in expectation, for a fixed source data: `Incognita.TransferBandits.sum_measure_action_eq_and_lt_statIndex_le` (first inequality, the paper's `∑_s 𝟙(Φ_s ≤ δ_T)` as the expected number of sizes `m < T` at which a pair of `Γ_a(ℓ)` fits in the budget, for the first `m` rewards of `a` in LML's stream `streamMeasure ν`), `sum_measure_action_eq_and_lt_statIndex_le_vecKs` (second inequality, `B^0_T`) | `Incognita/TransferBandits/LawTransferReduction.lean`; the counting over the values of `N_a(t)` is LMLExplore's `sum_measure_action_eq_and_pullCount_armObs_le`; the counts read by the index are `pullCount` and the counts of `armObs` (`onlineCount_histPairs_history`, `sum_ite_histPairs_history`); holds along a run of any algorithm; no attainment of the index (lem:index) needed, as the level `ℓ` is strictly below it; `δ_t ≤ δ_T` by `explorationRate_mono` |
| lem:sub-kl | lemma | `Incognita.TransferBandits.exists_sum_measure_mul_vecKs_le`, the constant: `tsum_add_one_pow_mul_exp_neg_ne_top` | `Incognita/TransferBandits/LawTransferSubKL.lean`; for `0 < x < K_S(ν_a, ℓ)` (the paper's `x = K_ε - ξ`), a radius `ϱ` such that `∑_{m<T} P(m K_S(ν̂_{a,m}, ℓ) ≤ u) ≤ u/x + 1 + ∑_m (m+1)^|S| e^{-m ϱ²/2}` for all `T` and `u ≥ 0` (the `+1` counts `m = 0`); the neighbourhood is an `ℓ¹` ball (`eventually_lt_vecKs`, lem:lsc), and lem:types (c) is replaced by the method of types with Pinsker's bound `KL ≥ ϱ²/2`, as in lem:deviation; `K_ε ∈ (0,∞)` is left to the caller (`vecKs_pos`, `vecKs_ne_top`) |
| lem:sub-constant | lemma | Steps 1–4 of the proof: `Incognita.P002.exists_lt_mul_vecKL_add_mul_vecKL`, `sum_measure_exists_altPairs_le`, `lintegral_card_le` | `Incognita/P002/SubConstant.lean`; see the row lem:sub-constant (proof) below |
| lem:deviation | lemma | `Incognita.TransferBandits.measure_lt_mul_deviation_le` | `Incognita/TransferBandits/LawDriftDeviation.lean`; Steps 1–3 for one type in `ofReal_le_vecKL_of_lt_mul_deviation`; `H_ϱ` is an infimum in `ℝ≥0∞`; the rate `κ_p(θ)` is replaced by its Pinsker lower bound `θ²/2` (an infeasible type has `∑_y |r(y) - p(y)| > θ`); the event is `ENNReal.ofReal u < n * H_ϱ(p̂_n)`, i.e. `n H_ϱ(p̂_n) > max(u, 0)`: the hypothesis `u ≥ 0` enters through `ENNReal.ofReal u` (for `u < 0` the event `n H_ϱ(p̂_n) > u` is the whole space); `ϱ ≤ 1` is not used |
| lem:source | lemma | `Incognita.TransferBandits.lintegral_exp_mul_iInf_vecKL_le`; pointwise: `mul_iInf_vecKL_le`; `d(p', q̄') ≤ η/2`: `ipm_smul_add_smul_le`, `ipm_le_one` | `Incognita/TransferBandits/LawTransferSource.lean`; `Λ` is `N' inf {KL(p̂', q') : d(p', q') ≤ η/2}` (attained, `exists_mem_vecKL_eq_iInf`), at most the paper's `N' KL(p̂', q̄')`; the bound `E e^Λ ≤ 1 + (n+1)^|S| exp(-n (η/2)(η/2)²/2)` at the size `n`, with Pinsker's `(η/2)²/2` for `κ_{p'}(η/2)`; the sum over the types by indicators of `{p̂' = c/n}` |
| thm:main (i) (finite horizon) | proof | `Incognita.TransferBandits.exists_lintegral_onlineCount_le` | `Incognita/TransferBandits/LawTransferUpper.lean`; the first display of the proof of thm:main (i): for an optimal arm `i` with `d(ν_i, ν'_i) < L_i`, `ε ∈ (0,1]` and `0 < x < K_S(ν_a, μ⋆ - ε)`, a finite `C` with `E[N_a(T)] ≤ C (2 + log log T) + δ_T / x` for all source sizes and `T ≥ 3`; source by source (`lintegral_onlineCount_gameMeasure`, a section of the learner), lem:decomposition, lem:optimal-arm with `ϱ = η/2`, lem:sub-reduction and lem:sub-kl, then lem:source on the stack of `i` (`iIndepFun_stack_sourceMeasure`); the `limsup` is in `Incognita/P002/UpperBound.lean` (row thm:main (i) below) |
| lem:delta | lemma | `Incognita.TransferBandits.sum_exp_neg_explorationRate_le`, `card_explorationRate_le` | `Incognita/TransferBandits/LawTransferRate.lean`; the integral comparison replaced by the telescoping bound `1/(t log t) ≤ log log t - log log (t - 1)` (`one_div_mul_log_le_log_log_sub`); the count among `1, …, N` for every `N` |
| lem:kl-lower | lemma | in exponential form: `Incognita.BatchedBandits.exp_neg_div_le_of_klBer_le` (`kl(q, p) ≤ D` gives `exp (-(D + log 2) / q) ≤ p`) | already in the library (proved for [INC-P006] from the decomposition [GMS19, (11)], cite:GMS19-11) |
| prop:lower (Step 2) | proof | `Incognita.P002.exp_neg_le_one_sub_integral_onlineCount` | `Incognita/P002/Lower.lean`; change of measure in the transfer game with `Z = 1 - N_a(T)/T`, for two pairs that differ only on `a` |
| prop:lower (Steps 3–4, one pair) | proof | `Incognita.P002.eventually_mul_log_le_integral_onlineCount` | `Incognita/P002/Lower.lean`; for one alternative pair of `Θ` that agrees with `(ν, ν')` outside `a`, with finite `K = KL(ν_a, ν₂_a)` and `K' = KL(ν'_a, ν₂'_a)`, and `N'_a(T) ≤ c log T` eventually: if `x K + c K' < 1`, then eventually `x log T ≤ E N_a(T)` (a margin replaces the paper's `α → 0`) |
| prop:lower | proof | `Incognita.P002.lower_bound` | `Incognita/P002/LowerBound.lean`; for `0 < x < D_a(c̄_a)`, `J_a(x, c̄_a) < 1` (definition of `D_a`), a strict pair (lem:D, Step 3), a rate `c > c̄_a` with `x K + c K' < 1`, the instance with `(ν_a, ν'_a)` replaced by `∑_y q(y) δ_y`, `∑_y q'(y) δ_y` (`exists_update_mem_lawDriftClass`), `klDiv = vecKL` for laws carried by `S` (`Incognita.TransferBandits.klDiv_eq_vecKL`, `LawDriftMeasure.lean`), Steps 3–4 for one pair, and the passage to the `liminf` (`ofReal_le_liminf_div_log`); the supremum form of lem:D (a) is not used |
| lem:criterion-point | lemma | `Incognita.TransferBandits.driftConstant_lt_iff_one_lt_programme` | `LawDriftCompact.lean`; proved directly without concavity by scaling `x₀` by `t < 1` |
| lem:weak-duality | lemma | (added by prove) | |
| lem:ipm (a) | proof | `Incognita.P002.ipm_pseudometric` | `Incognita/P002/IPM.lean`; symmetry (a private `ipm_comm`), `ipm_self`, `Incognita.TransferBandits.ipm_triangle` |
| lem:ipm (b) | proof | `Incognita.P002.ipm_convex` | `Incognita/P002/IPM.lean`; joint convexity termwise (`|(1-τ)u + τv| ≤ (1-τ)|u| + τ|v|` under the supremum); the common-law identity is `ipm_mix_eq`; the particular case `d((1-τ)q + τr, q) = τ d(r, q)` from the pointwise identity `((1-τ)q + τr) - q = τ (r - q)` (a private `ipm_eq_mul_of_sub_eq`) |
| lem:ipm (c) | proof | `Incognita.P002.ipm_tv` | `Incognita/P002/IPM.lean`; `ipm_tvClass` (`d_TV = ∑ (q - q')_+`), the maximum attained at `𝟙_{q > q'}`, `d ≤ TV` by `ipm_mono`, `TV ≤ 1` by `ipm_le_one`, the mean bound by `hasMeanProperty_tvClass` |
| lem:ipm (d) | proof | `Incognita.P002.ipm_continuous` | `Incognita/P002/IPM.lean`; the paper's argument (triangle inequality twice, `d ≤ TV`, `TV` symmetric on `𝒫_S`); continuity is `continuous_ipm` |
| lem:ipm-order (identity) | proof | `Incognita.P002.ipm_order_abel` | `Incognita/P002/IPM.lean`; the enumeration read on `ℕ` (`j ↦ e(min j M)`), then Mathlib's Abel summation `Finset.sum_range_by_parts'` and `∑_y (q - q')(y) = 0`; the partial sums `F_q(y_i)` matched with the sums over `j ≤ i` by a bijection (a private `sum_filter_le_eq_sum_range`) |
| lem:ipm-order (order) | proof | `Incognita.P002.ipm_order` | `Incognita/P002/IPM.lean`; `abs_vecMean_sub_le_ipm_w1Class`, `ipm_w1Class_le_ipm_ksClass`, `ipm_ksClass_le_ipm_tvClass`; the mean property of the four classes from these and `hasMeanProperty_tvClass`, `hasMeanProperty_meanClass` |
| lem:lsc (a) | proof | `Incognita.P002.lsc_vecKL` | `Incognita/P002/LSC.lean`; `KL` on `𝒫_S²` is `lowerSemicontinuousOn_vecKL`; for `β KL` at `β₀ > 0`, a finite level `c` with `y < β₀ c` and `c < KL(r₀, q₀)`, then continuity of `β ↦ β c` and lower semicontinuity of `KL` (at `β₀ = 0` the value is `0`) |
| lem:lsc (b) | proof | `Incognita.P002.lsc_inf` | `Incognita/P002/LSC.lean`; attainment by Mathlib's `LowerSemicontinuousOn.exists_isMinOn`; semicontinuity by LMLExplore's Berge theorem `UpperHemicontinuousAt.lowerSemicontinuousAt_biInf` for the constant correspondence `𝒵` (instead of the paper's sequences); `h ≠ -∞` not used; `𝒵` nonempty (E1) |
| lem:projection | proof | `Incognita.P002.projection` (binding case), `Incognita.P002.projection_of_le` (case `ℓ ≤ m(ρ)`) | `Incognita/P002/Projection.lean`; existence `exists_isKLProj`, the tilt `exists_mul_eq_of_isKLProj` (from which the three support claims follow), mean `vecMean_eq_of_isKLProj`, uniqueness `eq_of_isKLProj`, `K_S ∈ (0,∞)` by `vecKs_pos`, `vecKs_ne_top`; the case `ℓ ≤ m(ρ)` by `vecKL_self`, `vecKL_eq_zero_iff`, `vecKs_eq_zero` |
| lem:lr | proof | `Incognita.P002.lr_order` | `Incognita/P002/LR.lean`; `sum_mul_sub_nonneg_of_lr` with `g = -𝟙_{(-∞, s]}` (`F_Q ≤ F_P`) and `g = id` (`m(P) ≤ m(Q)`), instead of the paper's sum over `y ≤ s < y'` and the Abel identity |
| lem:criterion-point | proof | `Incognita.P002.criterion_point` | `Incognita/P002/CriterionPoint.lean`; `driftConstant_lt_iff_one_lt_programme` with `K_0 > 0` from `vecKs_lawVec_pos`; the hypothesis `J^d(x₀, c) ≥ 1` is not used (the equivalence holds for every `x₀ > 0`) |
| lem:delta | proof | `Incognita.P002.exploration_rate` | `Incognita/P002/Rate.lean`; `sum_exp_neg_explorationRate_le`, and `card_explorationRate_le` for the rounds among `1, …, ⌊e^z⌋`; finiteness because `δ_t` is nondecreasing (`explorationRate_mono`): a round `t` of the set brings `1, …, t` with it, so `t ≤ e^z`; `z ≥ 0` is not used |
| lem:J (a), (b) | proof | `Incognita.P002.programme_attained` | `Incognita/P002/Programme.lean`; compactness `isCompact_altPairs`, the pair `(δ_{x_max}, δ_{x_max})`, attainment `exists_programme_eq`; finiteness `Incognita.P002.programme_ne_top` from a pair `(q, q)` with a common law `q = (1 - t)(ν_a + ν'_a)/2 + t δ_{x_max}`, `t = μ/x_max` (`d(q, q) = 0`), instead of the paper's `(q, (1 - τ) q + τ ν'_a)` |
| lem:J (c) | proof | `Incognita.P002.programme_concave` | `Incognita/P002/Programme.lean`; monotonicity and the increment bound from `programme_add_mul_vecKs_le`; concavity in `ℝ≥0∞` pair by pair (`Incognita.P002.ofReal_mul_add_ofReal_mul_programme_le`), read through `toReal` (finite by `programme_ne_top`); continuity by Mathlib's `ConcaveOn.continuousOn` |
| lem:J-zero | proof | `Incognita.P002.programme_tendsto_zero` | `Incognita/P002/Programme.lean`; `Incognita.TransferBandits.tendsto_programme_nhdsGT_zero` (`LawDriftCompact.lean`): below by the increment bound, above by the paper's perturbation of a minimiser of `J(0, c; μ)` (`exists_altPairs_perturbation`) with `λ` chosen first, then `x` small |
| thm:main (i) | proof | `Incognita.P002.upper_bound_klucb` | `Incognita/P002/UpperBound.lean`; for `0 < x < K_S(ν_a, μ⋆)`, a level `μ⋆ - ε` with `x < K_S(ν_a, μ⋆ - ε)` (`Incognita.TransferBandits.eventually_lt_vecKs_nhdsLT`, `LawDriftCompact.lean`: the laws with `KL(ν_a, q) ≤ x'` form a compact set whose means stay below `μ⋆`), then `exists_lintegral_onlineCount_le` divided by `log T` (`δ_T / log T → 1`, `log log T / log T → 0`) gives `limsup ≤ 1/x` (`Incognita.P002.limsup_lintegral_onlineCount_div_log_le`); `x ↑ K_S(ν_a, μ⋆)` last, in `ℝ≥0∞` (so `K_S = ∞` gives `0`); the paper's `ξ → 0`, `ε → 0` |
| cor:optimal (claim 1) | proof | `Incognita.P002.optimal_isLawConsistent` | `Incognita/P002/Optimal.lean`; on a pair of `Θ` every arm, in particular an optimal one, has `d(ν_i, ν'_i) < L_i`, so `upper_bound_klucb` (thm:main (i)) gives `E[N_k(T)] ≤ B log T` eventually (`1/K_S(ν_k, μ⋆) < ∞` by `vecKs_lawVec_pos`), and `log T / T^c → 0`; the real expectation through `Incognita.P008.lintegral_onlineCount_eq_ofReal`; thm:main (ii) and the rates `c_k` are not used |
| lem:weak-duality | proof | `Incognita.P002.weak_duality` | `Incognita/P002/WeakDuality.lean`; the paper's two steps: Step 1 `Incognita.P002.sum_mul_sub_le_ipm_of_mem_convexHull` (a half-space contains `𝓕` and `1 - 𝓕`, hence their convex hull: Mathlib's `convexHull_min`, `convex_halfSpace_le`), Step 2 `Incognita.P002.sum_mul_log_add_one_le` (termwise `log t ≤ t - 1` at `t = q(y) φ(y)/ρ(y)`); pairs with an infinite divergence are bounded at once |
| lem:kl-lower | proof | `Incognita.P002.kl_lower` | `Incognita/P002/KLLower.lean`; LMLExplore's `klBerReal_eq_neg_binEntropy_sub` for `p̃ ∈ (0,1)` with `h(p) ≤ log 2` and `(1 - p) log (1 - p̃) ≤ 0` (the decomposition of cite:GMS19-11); the endpoints `p̃ ∈ {0, 1}` directly |
| lem:D (a), (b) | proof | `Incognita.P002.constant_sup` | `Incognita/P002/Constant.lean`; pointwise equivalence `1 ≤ x KL + c KL' ↔ R ≤ x` in `ℝ≥0∞` for the first supremum, `exists_strict_pair` (from `LowerBound.lean`) for the second supremum, and `programme_concave` / `programme_tendsto_zero` with `programme_add_mul_vecKs_le` for (b) |
| lem:D (degenerate) | proof | `Incognita.P002.constant_degenerate` | `Incognita/P002/Constant.lean`; `vecMean_le_of_le`, `exists_apply_pos_lt_of_vecMean_lt`, `vecMean_lt_of_apply_pos`, `vecKL_eq_top` |
| lem:index | proof | `Incognita.P002.index_attained` | `Incognita/P002/Index.lean`; continuity of `vecKL r ·` on `𝒫_S` for any nonnegative `r` (`continuousOn_vecKL_of_nonneg`, by rescaling `r` to `𝒫_S` when `∑ r > 0`, reducing to `continuousOn_vecKL`), then compactness of the closed subset of `𝒫_S²` and attainment of `vecMean` |
| lem:types | proof | `Incognita.P002.types` | `Incognita/P002/Types.lean`; cardinality via `empVec` from `S → Fin (n + 1)`; `measure_empVec_eq_le_ereal_exp` and `measure_empVec_mem_le_ereal_exp` extending `LawDriftTypes.lean` to `EReal.exp` (including `KL = ∞`); `tvRate > 0` via Pinsker (`ofReal_sq_div_two_le_tvRate`) |
| lem:deviation | proof | `Incognita.P002.deviation` | `Incognita/P002/Deviation.lean`; attainment via `isCompact_probVecs` and `continuousOn_vecKL`; paper's Steps 1–3 directly in `ℝ≥0∞` with `tvRate`, then `measure_empVec_mem_le_ereal_exp` |
| lem:decomposition | proof | `Incognita.P002.decomposition` | `Incognita/P002/Decomposition.lean`; the paper's pathwise argument with its split at `< μ⋆ - ε` and `≥ μ⋆ - ε` (`Incognita.P002.card_le_one_add_card_add_card`, over the rounds `Fin T`); on the law of the game, the learner pulls the first `K` arms in order and a maximiser of the index almost surely (`Incognita.P002.ae_run_gameMeasure`: source by source a section of the learner, `onlineKernel_apply_eq_map_trajMeasure`, then the run lemmas `action_ae_eq_of_lt`, `index_le_index_action`; the event is measurable, `measurableSet_setOf_run`); none of the hypotheses on `ε`, `i`, `a`, `T` is used |
| lem:sub-reduction | proof | `Incognita.P002.sub_reduction` | `Incognita/P002/SubReduction.lean`; pathwise in the stack model, the paper's argument: at a round of `B_T` the index is attained (lem:index, `index_attained`) by a pair of `Γ_a(μ⋆ - ε)` within the budget `δ_t ≤ δ_T` (`Incognita.P002.iInf_altPairs_le_of_le_statIndex`), so `Φ_{N_a(t)} ≤ δ_T`; the empirical law of `a` read by the index is that of the first `N_a(t)` values of its stack (`Incognita.P002.sum_ite_histPairs_hist_arrayModel`, from LML's `ArrayModel.reward_eq`); `t ↦ N_a(t)` is injective on the rounds where `a` is pulled, with values in `[1, T]` almost surely (`action_ae_eq_of_lt` on LML's `isAlgEnvSeq_arrayMeasure`); the second inequality drops the source term; the hypotheses on `ν'`, `i` and `ε` are not used |
| lem:sub-reduction (`Φ_s` attained) | proof | `Incognita.P002.sub_reduction_attained` | `Incognita/P002/SubReduction.lean`; Step 1 of the paper's proof: `Γ_a(μ⋆ - ε)` compact (`isCompact_altPairs`) and nonempty, by the pair `(ν_i, ν_i)` of the optimal arm instead of `(δ_{x_max}, δ_{x_max})`; the objective is continuous on it (`continuousOn_vecKL_of_nonneg`: the empirical vectors may have mass below `1`), not only lower semicontinuous |
| lem:sub-kl | proof | `Incognita.P002.sub_kl` | `Incognita/P002/SubKL.lean`; the paper's argument with its constant `C₃` (rate `κ_{ν_a}(ϱ)`, sizes `s ≥ 1`): an `ℓ¹` ball of radius `2ϱ` on which `K_S(·, μ⋆ - ε) > 𝒦_ε - ξ` (`eventually_lt_vecKs`, lem:lsc), total variation `≥ ϱ` outside it (`Incognita.P002.sum_abs_sub_le_two_mul_sum_max`), lem:types (c) through `measure_empVec_mem_le_ereal_exp`; `C₃ < ∞` by Pinsker (`Incognita.P002.tsum_add_one_pow_mul_ereal_exp_tvRate_lt_top`); `𝒦_ε > 0` by `vecKs_lawVec_pos`, `𝒦_ε < ∞` by `vecKs_ne_top` at `x_max ≥ μ⋆`; the library's `exists_sum_measure_mul_vecKs_le` has Pinsker's rate and an extra `1` (size `m = 0`), so it does not give the frozen constant |
| lem:sub-constant | proof | `Incognita.P002.sub_constant` | `Incognita/P002/SubConstant.lean`; the paper's argument. Step 1: `Incognita.P002.exists_lt_mul_vecKL_add_mul_vecKL` (the margin `J_a(D + γ, c) ≥ 1 + γ 𝒦₀` of `constant_sup` survives on `ℓ¹` balls around `ν_a`, `ν'_a`, for `β > c - ϱ` and levels `μ > μ⋆ - ϱ`), by compactness of the pairs (Mathlib's `IsCompact.eventually_forall_of_forall_eventually`) and `lsc_vecKL` instead of the function `ψ` and lem:lsc (b); only lower bounds on `β` and `μ` (`ψ` is monotone in both). Steps 2–3: `sum_measure_exists_altPairs_le` (sizes `m ≥ (D + γ) log T` whose empirical law is in the ball do not fit in the budget `δ_T ≤ M log T`), with Pinsker's rate `ϱ²/2` in place of `κ_{ν_a}(ϱ)`. Step 4: `lintegral_card_le`, source by source, the reduction `sum_measure_action_eq_and_lt_statIndex_le` at a strict level `μ⋆ - ε'`, `ε < ε' < ϱ₀` (the frozen `B_T` has `U_a(t) ≥ μ⋆ - ε`), lem:sub-kl (`exists_sum_measure_mul_vecKs_le`) on the source samples of `a` outside the ball, of probability `≤ (N'_a + 1)^|S| e^{-N'_a ϱ²/2} → 0`; `ϱ₀ = min (ϱ, Δ_a)` |
| thm:main (ii) | proof | `Incognita.P002.upper_bound_transfer` | `Incognita/P002/UpperBoundTransfer.lean`; the paper's proof: for `c_a = 0` or `μ⋆ = x_max`, `1/K_S(ν_a, μ⋆) ≤ D_a(c_a)` (`Incognita.P002.inv_vecKs_le_armConstant`: `programme_zero` and lem:criterion-point; `K_S = ∞` from `constant_degenerate`) and thm:main (i); otherwise `decomposition`, `optimal_arm` (`C₁ < ∞` from `source_moment`) and `sub_constant` at `ε = min (ϱ₀, 1, Δ_a)/2`, then `γ → 0`; the expectation of the decomposition needs the measurability of `A_T` (`measurable_card_filter_lawStat`) |
| cor:optimal (claims 2, 3) | proof | `Incognita.P002.optimal_tendsto_pulls`, `Incognita.P002.optimal_tendsto_regret` | `Incognita/P002/UpperBoundTransfer.lean`; `lower_bound` (with `c̄_a = c_a`, `limsup_div_log_eq_ofReal`, consistency by `optimal_isLawConsistent`) and `upper_bound_transfer` (an optimal arm satisfies the drift condition on `Θ`); the regret arm by arm, the optimal arms having `Δ_k = 0` |
| lem:source | proof | `Incognita.P002.source_moment` | `Incognita/P002/SourceMoment.lean`; `ipm_mix_eq` and `ipm_le_one` for `d(q̄', p') ≤ η/2`; finiteness of `C₁` from `ofReal_sq_div_two_le_tvRate` and `tsum_add_one_pow_mul_exp_neg_ne_top`; exponential moment by summing over types `S → Fin (n + 1)` with `vecKL_mix_le_mul` and `measure_empVec_eq_le_ereal_exp` |

## Modelling decisions

Files: `Incognita/TransferBandits/LawDrift.lean` (laws on `S`, IPMs, `Θ`, `Cons(N')`, the
constant), `Incognita/TransferBandits/LawTransferAlgorithm.lean` (the algorithm),
`Incognita/TransferBandits/LawDriftChecks.lean` (checks of §6.4), `Incognita/P002/Witnesses.lean`.
P002 has no library dependency (`depends_on = []`), but it lives in the roadmap TransferBandits,
whose definitions paper P003 fixed the Lean model of the game: P002 reuses it, so that the
results of P003 (the divergence decomposition, cor:fundamental) apply to its learners.

1. **Support and laws.** `S : Finset ℝ`, with `S ⊆ [0,1]` and `2 ≤ S.card` as hypotheses of
   every statement (def:laws). A law on `S` is a probability vector `q : S → ℝ` (`probVecs S`,
   functions on the subtype of `S`); Mathlib's `stdSimplex` is deprecated at the pinned version,
   so `probVecs` is defined by the paper's formula. The mean `vecMean q = ∑_y q(y) y`.
2. **Instances.** As in P003 (decision 2 of its blueprint): an instance is a Markov kernel
   `ν : Kernel α ℝ`; here its laws are carried by `S` (`supportBandits S α`: `ν a Sᶜ = 0`). The
   vector of a law is `lawVec S P = y ↦ P {y}` (as a real number), the paper's identification of
   a law on `S` with its vector. The mean of arm `k` is the Bochner integral `(ν k)[id]` (as in
   P003; it equals `m(ν_k)` for a law carried by `S`), `μ⋆ = bestMean ν = ⨆ k, (ν k)[id]`, and
   "`μ_a < μ⋆`" is `(ν a)[id] < bestMean ν`.
3. **KL and `K_S`.** `vecKL r q ∈ ℝ≥0∞` is the paper's finite sum over `{r > 0}`, `∞` when
   `q(y) = 0 < r(y)`; `vecKs S ρ ℓ` is the infimum in `ℝ≥0∞` over `probVecs S ∩ {m ≥ ℓ}`
   (`inf ∅ = ∞`). Mathlib's `klDiv` is not used for the programme (the paper defines `KL` by the
   sum); relating the two on finite supports is a lemma for `prove`.
4. **Integral probability metrics.** `ipm 𝓕 q q' = ⨆ f : 𝓕, |∑_y f(y)(q(y) - q'(y))|`, a real
   supremum; every statement assumes `IsTestClass 𝓕` (`𝓕` nonempty, values in `[0,1]`), so the
   supremum is that of a nonempty bounded set. The four examples are the sets of def:ipm:
   `tvClass S` (all `f : S → [0,1]`), `ksClass S` (the indicators of `(-∞, s]`, `s ∈ ℝ`),
   `w1Class S` (the `1`-Lipschitz `f : S → [0,1]`, Lipschitz for `|y - z|` on `S`),
   `meanClass S = {y ↦ y}`. "A pseudo-distance of def:ipm" / "every `d`" is `ipm 𝓕` for every
   `𝓕` with `IsTestClass 𝓕`; a superscript `D^d_a` is `armConstant 𝓕`.
5. **The constant.** `altPairs 𝓕 l μ` is `Γ_a(μ)` with `l = L_a`; `programme 𝓕 l r r' μ x c` is
   `J_a(x, c; μ)` in `ℝ≥0∞` with `ENNReal.ofReal x * KL + ENNReal.ofReal c * KL` (so `0 · ∞ = 0`,
   the paper's convention) and `inf ∅ = ∞`; `driftConstant … μ c = sInf {x > 0 : 1 ≤ J}` is a
   real infimum (for a suboptimal arm the set is nonempty, so `sInf ∅ = 0` never enters);
   `armConstant 𝓕 L ν ν' a c` reads it at `r = ν_a`, `r' = ν'_a`, `l = L_a`, `μ = μ⋆`.
6. **Source sizes and the game.** The sizes are deterministic, `N' : ℕ → α → ℕ`; the game at
   horizon `T` is P003's `gameMeasure ν' (constSize (N' T)) ν π T` (a constant size rule), and
   `N_a(T)` is `onlineCount a` of the online history (rounds `0, …, T-1`, the paper's rounds
   `1, …, T`). Learners are P003's `TransferAlgorithm α` (kernels of the source data and the
   history): the paper's learners (measurable functions of the source sample, of `V_0, …, V_{t-1}`
   and of the past observations) are such kernels, and conversely.
7. **Asymptotic statements.** `E[N_a(T)]` is the lower integral in `ℝ≥0∞`, and the ratios
   `E[N_a(T)] / log T` are divisions in `ℝ≥0∞` by `ENNReal.ofReal (Real.log T)`, so `limsup`,
   `liminf` and limits are those of the complete lattice `ℝ≥0∞`, without the junk values of real
   `limsup` (AGENTS.md §6.5); the finitely many horizons `T ≤ 1` (`log T = 0`) do not matter. Real
   constants enter through `ENNReal.ofReal`, and `1/K_S` is the inverse in `ℝ≥0∞` (`1/∞ = 0`, the
   paper's reading). The rates `N'_a(T)/log T → c_a` are real limits; `c̄_a` of prop:lower is the
   `limsup` in `ℝ≥0∞`, assumed `< ∞`, read through `toReal`. The regret `R_T` and `𝓡` are sums in
   `ℝ≥0∞` with the nonnegative weights `ENNReal.ofReal (μ⋆ - μ_k)`, where the gap `μ⋆ - μ_k` is
   LML's `Bandits.gap ν k` (`(⨆ i, (ν i)[id]) - (ν k)[id]`, equal to `bestMean ν - (ν k)[id]` by
   definition), so that LML's gap API applies to these statements as written.
8. **Consistency.** `IsLawConsistent 𝓕 L N' π` is `Cons(N')` verbatim, written like P003's
   `IsConsistent`: Bochner expectations of the (bounded) pull counts divided by `T ^ c`, tending to
   `0`, for every pair of `Θ = lawDriftClass 𝓕 L`, every suboptimal arm and every `c > 0`.
   The class `𝒞_𝟏` of P003 is inside every `Cons(N')` (`isLawConsistent_of_isConsistent_one`), so
   the source-ignoring KL-UCB of LMLExplore witnesses it.
9. **The algorithm** (`klucbLawTransfer 𝓕 L`). Round `n` (0-based) is the paper's round `n + 1`.
   For `n < K` it pulls the arm `(Fintype.equivFin α).symm n` (the paper's "pull arm `t`" for an
   enumeration of the arms). For `n ≥ K` it computes the index with the history of `t = n`
   rounds (the paper's "end of round `t ≥ K`") and draws an arm uniformly (`uniformOn`) among
   the maximisers (the paper's uniform tie-breaking with `V_t`). The index `lawIndex` is the
   supremum in `EReal` of the means of the feasible `q` (`sup ∅ = ⊥`, the paper's
   `max ∅ = -∞`; lem:index says the maximum is attained). The counts `N_k(t) KL`,
   `N'_k KL` are products in `ℝ≥0∞`, so `N'_k KL(ν̂'_k, q') = 0` when `N'_k = 0` (the paper's
   convention), and the empirical source law is then the zero vector, which plays no role. The
   policy factors through the counts `lawStat` (sizes `sourceCount`, values of the source equal to
   each `y ∈ S`, pulls `onlineCount` of P003, pulls with reward `y`), a countable set of
   statistics, which makes it measurable
   (`Kernel.ofFunOfCountable`). Values outside `S` are not counted; they have probability `0`
   under every instance on `S`.
10. **Projections.** `Q⋆` and `Q'⋆` (def:constant) are not defined as Lean objects: the
    statements that use them quantify over every `Q` with `IsKLProj (ν_a) μ⋆ Q` (and `Q'` with
    `IsKLProj (ν'_a) (μ⋆ - L_a) Q'`), which by lem:projection (existence and uniqueness) are
    exactly `Q⋆` and `Q'⋆`. This avoids a choice function with a junk value. Since these
    premises sit after the binders, each witness of the four statements that use them
    (`criteria_gain_over_mean`, `criteria_source_helps`, `tv_projections`, `tv_strict_gain`)
    exhibits the projections, in the binding case `ℓ > m(ρ)`: for `ρ = δ_0` on a support with
    maximum `x_max > 0` and a level `ℓ ∈ [0, x_max]`, the projection is
    `(1 - ℓ/x_max) δ_0 + (ℓ/x_max) δ_{x_max}` (`Incognita.TransferBandits.isKLProj_single_zero`,
    from `q(0) ≤ 1 - m(q)/x_max`). The Dirac vectors are Mathlib's `Pi.single y 1`.
11. **`x_max`, `x_min`.** In the statements of Section 6 of the paper they are `S.max' hSne` and
    `S.min' hSne`, with a hypothesis `hSne : S.Nonempty` that only names the proof (it follows
    from `2 ≤ S.card`). "`μ⋆ < x_max`" is `bestMean ν < S.max' hSne`.
12. **`[Nonempty α]`.** The statements that mention the algorithm carry the instance
    `[Nonempty α]` (the kernels of the algorithm need it); it follows from `2 ≤ Fintype.card α`.
13. **Nodes with several claims** get one theorem per item (thm:main, prop:order,
    prop:threshold, prop:tv) or per claim (cor:optimal: four; prop:criteria (b): its first
    sentence and its reading for the mean gap). A claim with several conclusions in one item is
    one conjunction (prop:order (c), prop:threshold (b), prop:tv (a)).
14. **Hypotheses of the corollary kept.** `optimal_isLawConsistent` keeps the hypotheses of
    cor:optimal although its conclusion does not use them (the paper states it under them).
15. **I.i.d. draws** (lem:types, lem:deviation, lem:source). "The empirical law of `n` i.i.d. draws
    from `q ∈ 𝒫_S`": `q = lawVec S P` for a probability measure `P` on `ℝ` carried by `S`, the
    draws are random variables `X j : Ω → ℝ` (`j ∈ ℕ`) on a probability space, independent
    (`iIndepFun`), each of law `P`, and `q̂_n = empVec (y ↦ #{j < n : X j = y}) n`, the counts of
    `lawStat` (the model of `LawDriftTypes.lean`, so the source stacks of P003 and the reward stacks
    of LML are instances). It is the paper's `q̂_n` on the full-measure event that every draw lies
    in `S`; claims about every outcome (lem:types (a), the bound `d(q̄', p') ≤ η/2` of lem:source)
    are stated almost surely.
16. **The game** (lem:decomposition, lem:optimal-arm, lem:sub-constant). The setting of
    def:proof-notation is the hypotheses of `upper_bound_klucb` with the arm `i⋆` named (`i`), and
    an admissible `ε` is `0 < ε ≤ 1`, `ε < bestMean ν - (ν a)[id]`. The counts live on the pairs
    `x = (source data, history of T rounds)` of the law of the game at horizon `T`,
    `gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T` (decision 6). The paper's
    round `t + 1` is the Lean round `t : Fin T`, so `A_{t+1} = (x.2 t).1`, and `U_k(t)` is the index
    computed from the source data and the first `t` rounds,
    `statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t _ x.2)) k` (an `EReal`, compared with
    `μ⋆ - ε`); `A_T`, `B_T` are the numbers of `t : Fin T` with `K ≤ t` and the condition. The
    decomposition is stated almost surely (the kernels of the learner pull the first arms and a
    maximiser of the index only almost surely); expectations are lower integrals, and
    "`≤ (D + γ) log T + o(log T)`" is a `limsup` in `ℝ≥0∞` of the ratio to `log T` (decision 7).
17. **The stacks** (lem:sub-reduction, lem:sub-kl). `Φ_s` and `B^0_T` read the first `s` values of
    the stack of arm `a`, also those the learner has not observed, so they are not functions of
    the history and cannot be stated on the law of the game. They are stated on the paper's model
    (def:model: source sample, stacks, randomisation): for each source data `s` of the game at
    horizon `T` (sizes `N'(T)`), the online phase is LML's array model `Bandits.ArrayModel` of the
    section `alg` of the learner at `s` (any LML algorithm with
    `alg.policy n (pairsHist x, ()) = (klucbLawTransfer 𝓕 L).policy n (s, x)`; one exists,
    `exists_algorithm_section`), whose law `arrayMeasure ν` draws a uniform randomisation `ω.1` and
    i.i.d. stacks `ω.2 j k ~ ν_k`, a pull of `k` reading the next unread value of its stack. Under
    it the history has the law of the game given `s` (both are runs of `alg`, `IsAlgEnvSeq`). The
    pathwise inequalities of lem:sub-reduction are stated almost surely, and `E B^0_T` of lem:sub-kl
    is the lower integral under `arrayMeasure ν` (it reads no learner).
18. **The rate `κ_q(θ)` and `e^{-x}`.** `κ_q(θ)` is the new definition `tvRate q θ ∈ [0, ∞]`
    (`LawDriftRate.lean`, catalogue entry `tvRate.toml`). For `x ∈ [0, ∞]`, `e^{-x}` is
    `EReal.exp (-x)` (Mathlib's extended exponential, `e^{-∞} = 0`, the paper's convention), and
    `e^Λ` is `EReal.exp Λ`; the constants `C₁`, `C₂`, `C₃` are suprema and sums in `ℝ≥0∞`, with the
    sums over `s ≥ 1` written over `s + 1`, `s ∈ ℕ`, and their finiteness ("`< ∞`") a conjunct.
19. **Maxima and minima** (SC1, SC2). `reachGain`, `thresholdKL` and the `Φ` of `sub_reduction` are a
    supremum and infima, so that they are defined without a proof of existence; where a result of the
    paper writes `max` or `min`, the attainment is a frozen statement of its own, with the hypotheses
    of the statement it completes. For `ω_d`, `G^d` and the maximum over `α` it is Mathlib's
    `IsGreatest` / `IsLeast` of the set of the values (as in `ipm_tv`); for `Φ_s` it is a pair of
    `Γ_a(μ⋆ - ε)` whose objective equals the infimum (as in `programme_attained`). No new
    definition. Routes for `prove`: `exists_reachGain_eq` (`ω_d`); `exists_programme_eq` at `x = 0`,
    `c = 1` with `programme_zero_eq_mul_thresholdKL` and `thresholdKL_le` (`G^d`, the set being
    nonempty by the pair `(δ_{x_max}, δ_{x_max})`); `threshold_tv` with Mathlib's
    `IsCompact.isGreatest_sSup` on `{0 ≤ w ≤ q', ∑ w ≤ L_a}` (`α`); `isCompact_altPairs` with
    `Incognita.P002.continuousOn_vecKL_of_nonneg` (`Φ_s`, the set being nonempty by `(ν_{i⋆}, ν_{i⋆})`).

## Back-translations

Each frozen statement read from the Lean alone (definitions unfolded), then compared with the
paper's node. Common hypotheses (`H`): a finite type `α` of arms with at least two elements; a
finite set `S ⊆ [0,1]` of reals with at least two points; `L : α → ℝ` positive. For the
statements of Section 4–5 of the paper also a nonempty set `𝓕` of functions `S → [0,1]`, and
`d = d_𝓕`.

- **`upper_bound_klucb`** (thm:main (i)). Under `H`, for kernels `ν, ν'` whose laws are
  probability measures carried by `S`, if some arm `i` has the largest mean and
  `d(ν_i, ν'_i) < L_i`, then for every sequence of deterministic source sizes `N'` and every arm
  `a` whose mean is below the largest, the `limsup` in `[0,∞]` of the expected number of pulls of
  `a` by `klucbLawTransfer 𝓕 L` in the game with sizes `N'(T)` divided by `log T` is at most
  `1 / K_S(ν_a, μ⋆)` (`0` if `K_S = ∞`). Differences: none of substance (decisions 2, 6, 7, 9).
- **`upper_bound_transfer`** (thm:main (ii)). Same hypotheses, plus `N'_a(T)/log T → c`; then the
  same `limsup` is at most `D_a(c)` (`armConstant 𝓕 L ν ν' a c`). Differences: `c ∈ [0,∞)` is
  implied by the limit of nonnegative reals.
- **`lower_bound`** (prop:lower). Under `H`, for every `N'`, every learner `π ∈ Cons(N')`, every
  `(ν, ν') ∈ Θ` and every suboptimal arm `a` with `c̄ = limsup N'_a(T)/log T < ∞` (in `[0,∞]`),
  `D_a(c̄) ≤ liminf E_π[N_a(T)] / log T`. Differences: none of substance; the setting hypotheses
  (`K ≥ 2`, `L > 0`, `S`, `𝓕`) are those of def:model, def:laws, def:ipm.
- **`optimal_isLawConsistent`** (cor:optimal, claim 1). Under `H`, if `(ν, ν') ∈ Θ` and the
  suboptimal arms have rates `c_k`, then `klucbLawTransfer 𝓕 L ∈ Cons(N'')` for every `N''`.
  Differences: none (decision 14).
- **`optimal_tendsto_pulls`** (claim 2). Same hypotheses; for a suboptimal arm `a`,
  `E[N_a(T)] / log T → D_a(c_a)` in `[0,∞]` for `klucbLawTransfer`. Differences: none.
- **`optimal_tendsto_regret`** (claim 3). Same hypotheses; `(∑_k Δ_k E[N_k(T)]) / log T`
  tends to `∑_{a : μ_a < μ⋆} Δ_a D_a(c_a)` in `[0,∞]`, with `Δ_k = μ⋆ - μ_k` (LML's
  `Bandits.gap`). Differences: none.
- **`optimal_regret_lower`** (claim 4). Same hypotheses; for every `π ∈ Cons(N')`,
  `𝓡 ≤ liminf R_T^π / log T`. Differences: none.

For the statements of Section 6 of the paper, `H` also includes: `ν, ν'` kernels carried by `S`,
an arm `a` with `μ_a < μ⋆ < x_max`; `K_0 = K_S(ν_a, μ⋆)`, `K'_0 = K_S(ν'_a, μ⋆ - L_a)`. "`D^𝓕`"
below is `armConstant 𝓕 L ν ν' a`, a function of `c`.

- **`order_mean`** (prop:order (a)). If `m(ν'_a) ≤ μ⋆ + L_a`, then for every `c ≥ 0`,
  `D^mean(c) = (1 - c K'_0)_+ / K_0` (in `[0,∞]`). Differences: written in `ℝ≥0∞`; equal to the
  paper's real identity since `K_0 ∈ (0,∞)` and `K'_0 < ∞` (lem:projection).
- **`order_le_mean`** (prop:order (b)). For every `𝓕` with the mean property, `D^𝓕(c) ≤ D^mean(c)`
  for every `c ≥ 0`. Differences: none.
- **`order_chain`** (prop:order (c)). For every `c ≥ 0`,
  `D^TV(c) ≤ D^KS(c) ≤ D^W₁(c) ≤ D^mean(c)`. Differences: none.
- **`criteria_gain_over_mean`** (prop:criteria (a)). For `𝓕` with the mean property,
  `m(ν'_a) ≤ μ⋆ + L_a`, `c > 0` and `c K'_0 < 1`: for every KL projection `Q` of `ν_a` at level
  `μ⋆` and `Q'` of `ν'_a` at level `μ⋆ - L_a`, `D^𝓕(c) < D^mean(c) ↔ L_a < d(Q, Q')`.
  Differences: decision 10.
- **`criteria_source_helps`** (prop:criteria (b), first sentence). For every `𝓕` and `c > 0`, for
  every KL projection `Q` of `ν_a` at level `μ⋆`, `D^𝓕(c) < 1/K_0 ↔ L_a < d(Q, ν'_a)`.
  Differences: decision 10; the comparison is in `ℝ≥0∞`.
- **`criteria_source_helps_mean`** (prop:criteria (b), second sentence). For `c > 0`,
  `D^mean(c) < 1/K_0 ↔ L_a < |m(ν'_a) - μ⋆|`, and, when `m(ν'_a) ≤ μ⋆ + L_a`,
  `D^mean(c) < 1/K_0 ↔ m(ν'_a) < μ⋆ - L_a`. Differences: none.
- **`threshold_iff`** (prop:threshold (a)). For every `𝓕` and `c ≥ 0`, `D^𝓕(c) = 0` iff
  `1 ≤ c G^𝓕`, `G^𝓕 = inf {KL(ν'_a, q') : q' ∈ 𝒫_S, μ⋆ ≤ m(q') + ω(q')}`,
  `ω(q') = sup {m(q) - m(q') : q ∈ 𝒫_S, d(q, q') ≤ L_a}`. Differences: sup/inf for the paper's
  max/min (attained, by the paper).
- **`threshold_mean_w1`** (prop:threshold (b)). For the mean gap and for `W₁`, for every
  `q' ∈ 𝒫_S`, `ω(q') = min(L_a, x_max - m(q'))`, and `G = K'_0`. Differences: none.
- **`threshold_tv`** (prop:threshold (c)). For every `q' ∈ 𝒫_S`, `ω_TV(q')` is the supremum of
  `∑_y w(y)(x_max - y)` over `0 ≤ w ≤ q'` with `∑_y w(y) ≤ L_a`. Differences: sup for max.
- **`threshold_attained`** (prop:threshold, the definitions of `ω_d` and `G^d`). For every `𝓕`: for
  every `q' ∈ 𝒫_S`, `ω(q')` (`reachGain`) is one of the numbers `m(q) - m(q')`, `q ∈ 𝒫_S`,
  `d(q, q') ≤ L_a`, and is at least each of them; and `G^𝓕` (`thresholdKL`) is one of the values
  `KL(ν'_a, q') ∈ [0,∞]`, `q' ∈ 𝒫_S`, `μ⋆ ≤ m(q') + ω(q')`, and is at most each of them. Differences:
  none (with `threshold_iff`, the `max` and `min` of the paper).
- **`threshold_tv_attained`** (prop:threshold (c), the maximum). For every `q' ∈ 𝒫_S`, `ω_TV(q')` is
  one of the sums `∑_y w(y)(x_max - y)`, `0 ≤ w ≤ q'`, `∑_y w(y) ≤ L_a`, and is at least each of
  them. Differences: none (the paper's `α` is `w`); it implies `threshold_tv`.
- **`bernoulli_no_gain`** (prop:bernoulli). If `m(ν'_a) ≤ μ⋆ + L_a`, `{0, 1} ⊆ S`, `ν_a` and
  `ν'_a` are carried by `{0, 1}`, then for every `𝓕` with the mean property and every `c ≥ 0`,
  `D^𝓕(c) = D^mean(c)`. Differences: none.
- **`w1_no_gain`** (prop:w1). If `ν'_a = ν_a`, then `D^W₁(c) = D^mean(c)` for every `c ≥ 0`.
  Differences: none.
- **`tv_projections`** (prop:tv (a)). If `K'_0 > 0`, then for all projections `Q`, `Q'` (as
  above), `L_a / (x_max - x_min) ≤ TV(Q, Q')`, and equality forces `Q(y) = Q'(y)` for every `y`
  other than `x_min`, `x_max`. Differences: decision 10; `TV` is `ipm (tvClass S)` (equal to the
  `TV` of def:laws by lem:ipm (c)).
- **`tv_strict_gain`** (prop:tv (b)). If `K'_0 > 0`, then for all projections `Q`, `Q'`: if
  `x_max - x_min < 1` or `Q(y) ≠ Q'(y)` for some `y` of `S` strictly between `x_min` and `x_max`,
  then `D^TV(c) < D^mean(c)` for every `c > 0` with `c K'_0 < 1`. Differences: decision 10;
  `c < 1/K'_0` written `c K'_0 < 1` in `ℝ≥0∞`. The witness
  (`Incognita.P002.tv_strict_gain_satisfiable`) satisfies the premises of the conclusion too:
  `S = {0, 1/4, 1/2}` (`x_max - x_min = 1/2 < 1`), `ν_a = ν'_a = δ_0`, `μ⋆ = 1/4`, `L ≡ 1/8`, the
  projections `½ δ_0 + ½ δ_{1/2}` and `¾ δ_0 + ¼ δ_{1/2}`, `K'_0 = log (4/3)` and `c = 1`.
- **`tv_strict_gain_self`** (prop:tv (c)). If `K'_0 > 0`, `ν'_a = ν_a`, and there are two distinct
  reals `y, z` strictly between `x_min` and `x_max` with `ν_a {y} > 0` and `ν_a {z} > 0`, then
  `D^TV(c) < D^mean(c)` for every `c > 0` with `c K'_0 < 1`. Differences: "`ν_a` charges two points
  of `(x_min, x_max)`" made explicit; `c < 1/K'_0` written `c K'_0 < 1` in `ℝ≥0∞`. The witness
  (`Incognita.P002.tv_strict_gain_self_satisfiable`) uses `ν_a = (δ_{1/8} + δ_{1/4})/2` on
  `S = {0, 1/8, 1/4, 1/2, 1}`, `μ⋆ = 1/2`, `L ≡ 1/8`, and the bound
  `K_S(r, ℓ) ≥ (ℓ - b)/(1 - b)` for a law carried by `(-∞, b]`, `b < ℓ`
  (`Incognita.TransferBandits.vecKs_pos_of_support_le`, from `KL(r, q) ≥ 1 - q(supp r)`).

### Lemmas of the appendices

Common hypotheses (`H₀`): a finite set `S ⊆ [0,1]` of reals with at least two points; for the
statements with `d`, a nonempty set `𝓕` of functions `S → [0,1]`, `d = d_𝓕`. Laws are vectors of
`probVecs S`. In the lemmas on `J_a` (lem:J, lem:J-zero, lem:weak-duality) the arm enters only
through `r = ν_a`, `r' = ν'_a ∈ 𝒫_S` and `l = L_a > 0`, which are arbitrary: the statements are for
every such triple (equivalent to the paper's, where `ν, ν'` and `L` are arbitrary).

- **`ipm_pseudometric`** (lem:ipm (a)). Under `H₀`, for `q, q', r ∈ 𝒫_S`: `d(q, q') = d(q', q)`,
  `d(q, q) = 0`, `d(q, r) ≤ d(q, q') + d(q', r)`. Differences: none.
- **`ipm_convex`** (lem:ipm (b)). For `q, q', r, r' ∈ 𝒫_S`, `τ ∈ [0,1]`:
  `d((1-τ)q + τr, (1-τ)q' + τr') ≤ (1-τ)d(q, q') + τ d(r, r')`,
  `d((1-τ)q + τr, (1-τ)q' + τr) = (1-τ) d(q, q')` and `d((1-τ)q + τr, q) = τ d(r, q)`.
  Differences: "jointly convex" written out.
- **`ipm_tv`** (lem:ipm (c)). For `q, q' ∈ 𝒫_S`, with `TV(q, q') = ∑_y (q(y) - q'(y))_+`:
  `d_{tvClass}(q, q') = TV(q, q')`, `TV(q, q')` is the greatest of the sums
  `∑_y f(y)(q(y) - q'(y))`, `f : S → [0,1]`, `d(q, q') ≤ TV(q, q') ≤ 1` and
  `|m(q) - m(q')| ≤ TV(q, q')`. Differences: the first conjunct is the remark after def:ipm (the two
  `TV`s agree), which the maximum form gives at once.
- **`ipm_continuous`** (lem:ipm (d)). `|d(q, q') - d(r, r')| ≤ TV(q, r) + TV(q', r')` on `𝒫_S`, and
  `(q, q') ↦ d(q, q')` is continuous on `𝒫_S²`. Differences: none.
- **`ipm_order_abel`** (lem:ipm-order, identity). For an increasing bijection
  `e : {0, …, M} → S`, every `f : S → ℝ` and `q, q' ∈ 𝒫_S`,
  `∑_y f(y)(q(y) - q'(y)) = ∑_{i<M} (f(e_i) - f(e_{i+1}))(F_q(e_i) - F_{q'}(e_i))`. Differences:
  0-based indices (the paper's `y_1, …, y_M` are `e_0, …, e_M`, so the paper's `M` is `M + 1`).
- **`ipm_order`** (lem:ipm-order, order). On `𝒫_S²`, `|m(q) - m(q')| ≤ W₁ ≤ KS ≤ TV`, and the four
  classes have the mean property. Differences: none.
- **`lsc_vecKL`** (lem:lsc (a)). `(r, q) ↦ KL(r, q)` is lower semicontinuous on `𝒫_S²` (values in
  `[0,∞]`), and `(β, r, q) ↦ β KL(r, q)` on `[0,∞) × 𝒫_S²`. Differences: none (`0 · ∞ = 0`).
- **`lsc_inf`** (lem:lsc (b)). For metric spaces `𝒳`, `𝒵` with `𝒵` compact and nonempty and
  `h : 𝒳 × 𝒵 → EReal` lower semicontinuous and never `-∞`: for every `ϑ` some `z` attains
  `inf_z h(ϑ, z)`, and `ϑ ↦ inf_z h(ϑ, z)` is lower semicontinuous. Differences: none with version 3
  of the paper (2026-12-07), which assumes `𝒵` nonempty; against versions 1 and 2, the hypothesis
  `𝒵` nonempty was added (E1: false for `𝒵 = ∅`).
- **`projection`** (lem:projection, `m(ρ) < ℓ < x_max`). There are `λ ∈ (0, 1/(x_max - ℓ)]` and
  `Q ∈ 𝒫_S` with `Q(y) = ρ(y)/(1 - λ(y - ℓ))` on `supp ρ`, `Q = 0` off `supp ρ ∪ {x_max}`,
  `Q(x_max) > 0 = ρ(x_max)` only if `λ = 1/(x_max - ℓ)`, `m(Q) = ℓ`; `Q` is a KL projection and every
  KL projection equals `Q`; `K_S(ρ, ℓ) = KL(ρ, Q) ∈ (0, ∞)`. Differences: none.
- **`projection_of_le`** (lem:projection, `ℓ ≤ m(ρ)`). `ρ` is the unique KL projection, and
  `K_S(ρ, ℓ) = 0`. Differences: none.
- **`lr_order`** (lem:lr). If `P(y')Q(y) ≤ P(y)Q(y')` for `y < y'`, then `F_Q(s) ≤ F_P(s)` for every
  real `s`, and `m(P) ≤ m(Q)`. Differences: none.
- **`programme_attained`** (lem:J (a), (b)). For `m(r) < μ < x_max` and `c ≥ 0`: `Γ_a(μ)` is compact
  and nonempty, and for every `x ≥ 0` some pair of `Γ_a(μ)` attains `J_a(x, c; μ)`, which is
  finite. Differences: the arm through `r, r', l` (above).
- **`programme_concave`** (lem:J (c)). Same hypotheses: `x ↦ J_a(x, c; μ)` is nondecreasing on
  `[0,∞)`, its real value is concave and continuous on `(0,∞)`, and
  `J_a(x', c; μ) ≥ J_a(x, c; μ) + (x' - x) K_S(r, μ)` for `x' ≥ x ≥ 0`. Differences: concavity
  and continuity of `toReal` (finite by (b)).
- **`programme_tendsto_zero`** (lem:J-zero). Same hypotheses: `J_a(x, c; μ) → J_a(0, c; μ)` as
  `x → 0⁺`, in `[0,∞]`. Differences: none.
- **`exploration_rate`** (lem:delta). `∑_{t=1}^{T-1} e^{-δ_t} ≤ 1 + log log T` for `T ≥ 3`, and for
  `z ≥ 0` the set `{t ≥ 1 : δ_t ≤ z}` is finite with at most `e^z` elements. Differences: none.
- **`kl_lower`** (lem:kl-lower). For `p, p̃ ∈ [0,1]`, `kl(p, p̃) ≥ p log(1/p̃) - log 2`, the
  right-hand side being `∞` when `p̃ = 0 < p`. Differences: the conventions made explicit.
- **`criterion_point`** (lem:criterion-point). Under the `H` of Section 6, `c ≥ 0`, `x₀ > 0` and
  `J^d(x₀, c) ≥ 1`: `D^d(c) < x₀ ↔ J^d(x₀, c) > 1`. Differences: none.
- **`weak_duality`** (lem:weak-duality). For `x, c > 0`, `μ`, `λ, σ ≥ 0`, `g` in the convex hull of
  `𝓕 ∪ {1 - f : f ∈ 𝓕}`, and `ζ, ζ'` with `φ = (σg - λ id)/x + ζ > 0`, `φ' = ζ' - σg/c > 0` on
  `S`: `J_a(x, c; μ) ≥ x(∑_y r(y) log φ(y) + 1 - ζ) + c(∑_y r'(y) log φ'(y) + 1 - ζ') + λμ - σl`.
  Differences: the real bound compared through `ENNReal.ofReal` (equivalent, `J ≥ 0`).
- **`constant_sup`** (lem:D (a), (b)). Under the `H` of Section 6 with `c ≥ 0`: `D_a(c) ≤ 1/𝒦₀`
  and `1/𝒦₀ < ∞` (inverse in `[0,∞]`); `D_a(c)` equals the supremum, in `[0,∞]`, of
  `R(q, q') = (1 - c KL(ν'_a, q'))_+ / KL(ν_a, q)` over `Γ_a(μ⋆)`, and also over the pairs of
  `𝒫_S²` with `m(q) > μ⋆`, `d(q, q') < L_a` and both divergences finite; and for every `γ > 0`,
  `J_a(D_a(c) + γ, c) ≥ 1 + γ 𝒦₀`. Differences: `R` in `[0,∞]` (truncated subtraction, `x/∞ = 0`
  is the paper's `R := 0` when `KL(ν_a, q) = ∞`), compared with the real `D_a(c)` through
  `ofReal`; `μ_a < μ⋆` is a hypothesis, as in the statement of version 4 of the paper (up to
  version 3 it was the standing assumption of the appendix).
- **`constant_degenerate`** (lem:D, last sentence). Same, with `μ⋆ = x_max` instead of
  `μ⋆ < x_max`: `D_a(c) = 0`, `J_a(x, c) = ∞` for every `x > 0`, and no pair has `m(q) > μ⋆`,
  `d(q, q') < L_a` and finite divergences. Differences: "the second supremum is over the empty
  set" as the emptiness of that set.
- **`index_attained`** (lem:index). Under the setting of def:algo, for every `t ≥ K`, every source
  data and history `x` of `t` rounds and every arm `k`, the set of pairs `(q, q') ∈ 𝒫_S²` with
  `d(q, q') ≤ L_k` and `N_k KL(ν̂_k, q) + N'_k KL(ν̂'_k, q') ≤ δ_t`, the counts and empirical
  vectors read from `x` by the algorithm, is compact, and if nonempty some pair of it has the
  largest `m(q)`. Differences: none (the set is the one of `lawIndex`).
- **`types`** (lem:types). For `S`, a law `P` carried by `S` with vector `q`, i.i.d. draws of law
  `P` and `n ≥ 1`: (a) almost surely `q̂_n` is a probability vector with `n q̂_n(y) ∈ ℕ`, and the
  set `𝒯_n` of such vectors is finite with at most `(n + 1)^|S|` elements; (b) for `r ∈ 𝒯_n`,
  `P(q̂_n = r) ≤ e^{-n KL(r, q)}`; (c) for `θ > 0`, `κ_q(θ) > 0` and
  `P(TV(q̂_n, q) ≥ θ) ≤ (n + 1)^|S| e^{-n κ_q(θ)}`. Differences: decisions 15 and 18 ((a) almost
  surely).
- **`deviation`** (lem:deviation). For `𝓕`, `P`, the draws, `ε, ϱ ∈ (0, 1]`: for every
  `r ∈ 𝒫_S` the infimum `H_ϱ(r)` of `KL(r, q)` over `{q ∈ 𝒫_S : m(q) ≥ m(p) - ε, d(q, p) ≤ ϱ}` is
  attained; and for `n ≥ 1`, `u ≥ 0`,
  `P(n H_ϱ(p̂_n) > u) ≤ (n + 1)^|S| e^{-u} e^{-n θ κ_p(θ)}`, `θ = min (ε, ϱ)`. Differences: the
  paper's "(a minimum)" is the first conjunct; decisions 15 and 18.
- **`source_moment`** (lem:source). For `𝓕`, `P` (vector `p'`), the draws, `η ∈ (0, 1]` and
  `n ≥ 0`, with `q̄'` as in the paper (`p'` if `n = 0`; `p̂'` if `d(p̂', p') ≤ η/2`; otherwise
  `(1 - η/2) p' + (η/2) p̂'`): almost surely `d(q̄', p') ≤ η/2`, `E exp(n KL(p̂', q̄')) ≤ C₁`, and
  `C₁ = 1 + sup_{m ≥ 0} (m + 1)^|S| e^{-m (η/2) κ_{p'}(η/2)} < ∞`. Differences: decisions 15, 18.
- **`decomposition`** (lem:decomposition). Under the setting of def:proof-notation, for an admissible
  `ε` and `T ≥ K`, almost surely under the law of the game at horizon `T`,
  `N_a(T) ≤ 1 + A_T + B_T` with `A_T = #{t ∈ [K, T) : U_{i⋆}(t) < μ⋆ - ε}` and
  `B_T = #{t ∈ [K, T) : A_{t+1} = a, U_a(t) ≥ μ⋆ - ε}`. Differences: decision 16 (almost surely).
- **`optimal_arm`** (lem:optimal-arm). Same setting and `ε`: with `η`, `θ`, `C₁` (lem:source at
  `p' = ν'_{i⋆}`) and `C₂ = ∑_{s ≥ 1} (s + 1)^|S| e^{-s θ κ_{ν_{i⋆}}(θ)}`: `C₂ < ∞`, and for every
  `N'` and `T ≥ 3`, `E A_T ≤ C₁ (1 + C₂ (1 + log log T))`. Differences: decisions 16, 18; `N'`
  quantified in the conclusion ("every sequence of source sizes").
- **`sub_reduction`** (lem:sub-reduction). Same setting and `ε`; for every `T`, every source data
  `s` of sizes `N'(T)` and the section `alg` of the learner at `s`, almost surely on the stacks,
  `B_T ≤ #{m ∈ [1, T] : Φ_m ≤ δ_T} ≤ #{m ∈ [1, T] : m K_S(ν̂_{a,m}, μ⋆ - ε) ≤ δ_T}`, with
  `Φ_m = inf_{Γ_a(μ⋆ - ε)} [m KL(ν̂_{a,m}, q) + N'_a KL(ν̂'_a, q')]` and `ν̂_{a,m}` the empirical
  law of the first `m` values of the stack of `a`. Differences: decision 17; `Φ_m` an infimum (the
  paper's minimum: attained, `sub_reduction_attained`).
- **`sub_reduction_attained`** (lem:sub-reduction, the definition of `Φ_s`). Same setting and `ε`;
  for every `T`, every source data `s` of sizes `N'(T)`, every point `ω` of the stack model and every
  `m ≥ 1`, some pair `(q, q') ∈ Γ_a(μ⋆ - ε)` has
  `m KL(ν̂_{a,m}, q) + N'_a KL(ν̂'_a, q')` equal to the infimum of this objective over
  `Γ_a(μ⋆ - ε)`, the `Φ_m` of `sub_reduction`. Differences: decision 17, without the learner (`Φ_m`
  reads no action); for every `ω`, not only almost surely.
- **`sub_kl`** (lem:sub-kl). Same setting and `ε`: `𝒦_ε = K_S(ν_a, μ⋆ - ε) ∈ (0, ∞)`, and for every
  real `ξ ∈ (0, 𝒦_ε)` there is `ϱ > 0` with `C₃ = ∑_{s ≥ 1} (s + 1)^|S| e^{-s κ_{ν_a}(ϱ)} < ∞` and,
  for `T ≥ 3`, `E B^0_T ≤ δ_T / (𝒦_ε - ξ) + C₃`, `E` over the stacks. Differences: decisions 17
  and 18.
- **`sub_constant`** (lem:sub-constant). Same setting, with `μ⋆ < x_max`, `c > 0` and
  `N'_a(T)/log T → c`, and `γ > 0`: there is `ϱ₀ > 0` such that for every admissible `ε < ϱ₀`,
  `limsup_T E B_T / log T ≤ D_a(c) + γ` in `[0,∞]`. Differences: "`E B_T ≤ (D + γ) log T +
  o(log T)`" as this `limsup` (equivalent, `E B_T ≤ T`); decision 16.

## Open problems

None open. Resolved:

- lem:lsc (b) was false when `𝒵` is empty (E1 of `errata.md`); version 3 of the paper (2026-12-07)
  assumes `𝒵` nonempty, as the frozen `lsc_inf` already did, so no frozen statement changes.
- E2 and E3 of `errata.md` (a count in the text on tab:simulation; a sentence of sec:mean-drift and
  two side remarks in the proofs of lem:J and lem:deviation): version 4 of the paper (2026-12-28)
  corrects them. Compared node by node with version 3, the only change in the text of a result is
  that lem:D writes its hypothesis `μ_a < μ⋆`, which `constant_sup` and `constant_degenerate` already
  have (`ha`); so no frozen statement changes.

Not a problem of the paper, but recorded here:

- The catalogue entries of `altPairs`, `bestMean`, `lawVec`, `vecMean`, `IsTestClass`,
  `meanClass`, `explorationRate`, `empVec`, `lawStat`, `statIndex` and `lawPolicyMeasure` are not
  written: they are auxiliary objects whose checks are those of the entries that use them.
