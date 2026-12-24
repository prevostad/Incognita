# Blueprint of P009-regret-beyond-log

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The definitions of the model and of the classes are in
`Incognita/StochasticBandits/ExpFamilyClasses.lean`, the index learners of Section 3 in
`Incognita/StochasticBandits/SecondOrderIndices.lean`. The frozen statements of `thm:main`, `thm:ma3`
and of Section 5 (`prop:fixed`, `thm:sc`, `thm:price`, with `prop:sc-empty` and `lem:continuity`)
and the tools of the known-horizon upper bounds (Appendix `sec:pf-hk`: `lem:glr-index`, `lem:mills`,
`lem:sum-failures`, `lem:blocks-kl`, `lem:normal-kl`, `lem:2a-gauss-mixture`, `lem:2a-sums`), the
lemmas on the likelihood ratio of Appendix `sec:pf-mixture` (`lem:mixture`, `lem:maximal`,
`cor:maximal`, `lem:robbins`), the crossing bounds of Section `sec:pf-anytime` (`lem:crossing`,
`lem:3-pstar`), the anytime upper bounds of the same appendix (`thm:anytime-upper`,
`lem:decomposition`, `prop:ucba`, `lem:monotone`, `lem:decomp-raised`, `lem:raised-crossing`,
`lem:normal-raised`, `lem:normal-raised-kl`, `lem:raised-crossing-kl`) and the Gaussian tools of `MA-3` (`lem:2b-gauss`, `lem:blocks`, `lem:ma3-blocks`) are in
`Statements/P009/`, their witnesses in `Incognita/P009/Witnesses.lean`; so are the known-horizon
theorem `thm:hk-upper`, the lemmas of the proof of `thm:ma3` (`lem:ma3-normal`, `lem:ma3-tail`,
`lem:2b-decomp`), `lem:mixture-set`, and the remainders of Section `sec:pf-sc-upper`
(`lem:3-unif`, `lem:3-pointwise`). The frozen statements on the stacks of rewards (`lem:stack-U`,
`lem:stopping`, `lem:reduction`), of the lower bounds on a segment (`thm:lower`, `lem:explosion`,
`lem:ghosts`) and of the two terms of `UCB-P` (`lem:2b-pn`, `lem:2b-pf`) are in the same folder,
with their witnesses in `Incognita/P009/WitnessesLower.lean`.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:family | definition | Incognita.StochasticBandits.IsParameterSet | the family is LMLExplore's `Measure.expFamily 𝔪 id`; `ψ` is `cgf id 𝔪`, `Θ` is `interior (integrableExpSet id 𝔪)`, `I(θ, λ)` is Mathlib's `klDiv` (decision 1) |
| def:model | definition | Incognita.StochasticBandits.expFamilyBandit, Incognita.StochasticBandits.expFamilyKinf, Incognita.StochasticBandits.expFamilyClass | learners, runs, counts and regret reused from P007 / LML (decisions 2–4) |
| def:values | definition | Incognita.StochasticBandits.uniformClass, Incognita.StochasticBandits.uniformClassAnytime | decision 5 |
| def:sc | definition | Incognita.StochasticBandits.SatisfiesPointwiseBound, Incognita.StochasticBandits.SatisfiesPointwiseBoundAnytime; `𝒮_C(𝒜')` reused: Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily, Incognita.StochasticBandits.IsUniformlySuperFastConvergent on `expFamilyClass 𝔪 𝒜'` | reused from P007 (`def:ufc`), decision 6 |
| def:price | definition | Incognita.StochasticBandits.polyConstClass, Incognita.StochasticBandits.polyConstClassAnytime | decision 7 |
| alg:klucb | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.klIndex, Incognita.StochasticBandits.glrIndex and Incognita.StochasticBandits.constantLevel (`β = 3/2`) | decision 8; `eq:index-glr` is `glrIndex` |
| alg:ucb2l | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.gaussianIndex and Incognita.StochasticBandits.ucb2lLevel (Incognita.StochasticBandits.ucb2lHighLevel, Incognita.StochasticBandits.ucb2lDropCount, Incognita.StochasticBandits.ucb2lDrop, Incognita.StochasticBandits.ucb2lFun) | decisions 8, 9 |
| alg:ucba | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.gaussianIndex and Incognita.StochasticBandits.anytimeLevel | `eq:level` is `anytimeLevel` |
| alg:ucbr | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.gaussianIndex and Incognita.StochasticBandits.raisedLevel (`β = 1/2`) | `eq:raise` is `raisedLevel` |
| alg:klucbr | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.klIndex and Incognita.StochasticBandits.raisedLevel (`β = 1/2`) | |
| alg:ma3 | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.gaussianIndex and Incognita.StochasticBandits.ma3Level (Incognita.StochasticBandits.ma3Plateau) | `K = Fintype.card α` |
| alg:ucbc | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.gaussianIndex and Incognita.StochasticBandits.constantLevel | |
| alg:ucbp | definition | Incognita.StochasticBandits.IsIndexPolicy with Incognita.StochasticBandits.gaussianIndex and Incognita.StochasticBandits.ucbpLevel | |
| thm:main | frozen | Incognita.Statements.P009.klucb_upper, Incognita.Statements.P009.ucb2l_upper, Incognita.Statements.P009.lower_bound, Incognita.Statements.P009.uniformClass_nonempty, Incognita.Statements.P009.uniformClass_eq_empty (part (i)); Incognita.Statements.P009.ucb2l_upper_third, Incognita.Statements.P009.lower_bound_third (part (ii)); Incognita.Statements.P009.klucbR_upper_anytime, Incognita.Statements.P009.ucbR_upper_anytime, Incognita.Statements.P009.lower_bound_anytime, Incognita.Statements.P009.uniformClassAnytime_nonempty, Incognita.Statements.P009.uniformClassAnytime_eq_empty (part (iii)); Incognita.Statements.P009.lower_bound_anytime_third (part (iv)) | proofs: the same names under `Incognita.P009`; decisions 10–12 |
| thm:main | proved | Incognita.P009.klucb_upper, Incognita.P009.uniformClass_nonempty | the compact case and the non-emptiness of part (i), in `Incognita/P009/HkUpperKlucb.lean`: `hk_upper_klucb_const` at `κ = 0`, where the level is positive for every `T ≥ 3` (`half_le_log_sub_log_log`), divided by `𝒦_inf`; the witness of `𝒰_{-3/2}` is `KL-UCB_𝒜` for a compact `𝒜` and `UCB-2L` (`ucb2l_upper`) for the Gaussian family with `𝒜 = ℝ` |
| thm:main | proved | Incognita.P009.lower_bound (part (i), lower bound), Incognita.P009.uniformClass_eq_empty (part (i), `𝒰_c = ∅`), Incognita.P009.lower_bound_third (part (ii), lower bound) | in `Incognita/P009/LowerBound.lean`, from `thm:lower`(i) (`lower_segment`) on a segment of `𝒜` (`IsParameterSet.exists_segment`; `[-4, 1]` for the Gaussian family, with `lower_constant_gaussian`); `𝒦_a > 0` is `toReal_expFamilyKinf_pos` |
| thm:main | proved | Incognita.P009.ucb2l_upper (part (i), upper bound, `𝒜 = ℝ`), Incognita.P009.ucb2l_upper_third (part (ii), upper bound) | in `Incognita/P009/Ucb2l.lean`, from `thm:hk-upper`(ii) (`hk_upper_ucb2l`) divided by `𝒦_a > 0`; the sequence of part (ii) is that of `thm:hk-upper`(ii) plus the remainder of the expansion of `ℓ_h`, and the proof of part (i) gives `C₂ = 1` |
| thm:main | proved | Incognita.P009.ucbR_upper_anytime (part (iii), upper bound, `𝒜 = ℝ`) | in `Incognita/P009/AnytimeRaised.lean`, the case `ϑ = 1`, `κ = 0`, `ℓ_min = 1` of `thm:anytime-upper`(i) |
| thm:main | proved | Incognita.P009.klucbR_upper_anytime (part (iii), upper bound, compact `𝒜`), Incognita.P009.uniformClassAnytime_nonempty (part (iii), `𝒰^any_{-1/2} ≠ ∅`) | in `Incognita/P009/AnytimeRaisedKl.lean`, from `thm:anytime-upper`: the case `ϑ = 1`, `κ = 0`, `ℓ_min = 1` of (ii), divided by `𝒦_inf > 0`; the witnesses of the class are `KL-UCB-R_𝒜` for a compact `𝒜` and `UCB-R` (part (i)) for `𝒜 = ℝ` |
| thm:main | proved | Incognita.P009.lower_bound_anytime (part (iii), lower bound), Incognita.P009.uniformClassAnytime_eq_empty (part (iii), `𝒰^any_c = ∅`), Incognita.P009.lower_bound_anytime_third (part (iv)) | in `Incognita/P009/LowerAnytime.lean`, from `thm:lower`(ii) on a segment of `𝒜` and `thm:lower`(iii); a learner of `𝒰^any_c` is contradicted at a horizon `T ≥ T₀²`, whose rounds `t ≥ √T` are in the range of the class |
| thm:ma3 | frozen | Incognita.Statements.P009.ma3_minimax (part (i)), Incognita.Statements.P009.ma3_upper_third (part (ii)) | proofs: the same names under `Incognita.P009` |
| thm:ma3 | proved | Incognita.P009.ma3_upper_third (part (ii)) | in `Incognita/P009/Ma3Upper.lean`, the paper's proof: Step 1 is `ma3_cost_le` (`ma3_decomp` with the tails of `lem:ma3-tail`), Step 4 is `ma3_second_term_le`, the conditions on `T` are `eventually_ma3_conditions`, and the regimes are put together at a fixed horizon, with an error `δ`, in `ma3_cost_le_of_conditions`. Differences of route: the band and the tiny gaps (Steps 4 and 5) are treated together, by the second term of `Ψ` with the exit count at the largest of these gaps; `ε_T` is not explicit, it is the smallest admissible error (`exists_tendsto_zero_of_forall_eventually`) |
| thm:ma3 | proved | Incognita.P009.ma3_minimax (part (i)) | in `Incognita/P009/Ma3Minimax.lean`, with the structure of the paper's proof and other constants (their sum is below `50`, against `C_HK ≤ 51.051`), so that nothing is evaluated in floating point. Step 1 (`ma3_regret_le`) works along the runs (`ae_pullCount_le_one_add_sum_indicator`, extracted from `frozen_gaussian_decomposition_fall`) and splits the fall at `(2/3) Δ_a` instead of `Δ_a / 2`: `E D_+` has the factor `3/2` instead of `2`. Step 2 is `ma3_exit_cost_le`, with `Δ₀ = 8 √(K/T)` and `log (1 + u²) ≤ u`. Step 3 (`lintegral_ma3_fall_le`, in `Ma3Fall.lean`) replaces `lem:ma3-blocks` and the integral `D_G`: a block inequality that keeps the cross term, `P(∃ n ∈ [s², 4s²], S_n ≤ -xn - g√n) ≤ exp(-(s²x²/2 + xgs + (3/8)g²))` (`measure_exists_block_le`, Ville's inequality at the slope `x + g/(2s)`), blocks `[4^j, 4^{j+1}]`, and the sum `sum_half_pow_mul_min_le`; the plateau is not treated apart (no count `n_M`), it adds `e^{-(3/4) ℓ_T}` to the bound of a block. Step 4: `mul_exp_neg_ma3Plateau_le`. The case `T ≤ K` is not treated apart |
| prop:fixed | frozen | Incognita.Statements.P009.ucbC_pointwise (part (i)), Incognita.Statements.P009.ucbC_not_uniform (part (ii)), Incognita.Statements.P009.ucbC_price (part (iii)) | proofs: the same names under `Incognita.P009` |
| prop:fixed | proved | Incognita.P009.ucbC_not_uniform (part (ii)) | in `Incognita/P009/LowerAnytime.lean`: `uniformClass_eq_empty` for the Gaussian family and `𝒜 = ℝ` |
| prop:fixed | proved | Incognita.P009.ucbC_pointwise (part (i)) | in `Incognita/P009/UcbC.lean`: the three terms (`eq:2b-fixed-dec`) are `constant_level_cost`, from `frozen_gaussian_decomposition` with the split `1/2`; the partial and failure terms tend to `0` by `eventually_constantLevel_bounds` (`p*` by `pstar_bound_sharp`) and `L^β e^{-c√L} → 0` |
| prop:fixed | proved | Incognita.P009.ucbC_price (part (iii)) | in `Incognita/P009/UcbCPrice.lean`, the paper's proof: Step 1 along a run is `sub_one_le_pullCount_of_first_sample_le`, Steps 1 to 3 at a fixed horizon are `mul_cdf_mul_le_integral_pullCount_sub_one` (independence of the stacks, `p*` by `lem:crossing`(ii)), Mills' lower bound at `b + 1/b` is `gaussianPDFReal_div_le_cdf_neg_add_inv`, and the conditions on `T` are `eventually_ucbC_price_conditions` |
| thm:sc | frozen | Incognita.Statements.P009.sc_lower_null (part (i)), Incognita.Statements.P009.sc_lower_null_anytime (part (ii)), Incognita.Statements.P009.sc_upper_pointwise (part (iii)), Incognita.Statements.P009.ucbA_sc_upper_anytime (part (iv)) | proofs: the same names under `Incognita.P009`; decisions 13, 14 |
| thm:sc | proved | Incognita.P009.sc_lower_null (part (i)), Incognita.P009.sc_lower_null_anytime (part (ii)) | in `Incognita/P009/ScLower.lean`, the paper's proof. One reduction for the two parts (`sc_null_of_not_abandon`, Steps 1, 2, 5, 6), an anytime learner being a constant family of learners: the sets `ℋ_q` are `𝒪 ∩ Z_q` with `Z_q` closed (`exists_isClosed_pointwise`, from `lem:continuity`), null by Fubini's theorem (`volume_eq_zero_of_update`), hence nowhere dense. Step 2 is `exists_segment_of_volume_ne_zero`, around a point of the section where it has positive measure. Steps 3 and 7b are one lemma (`eventually_sc_abandon`), for every round `t ∈ [√T, T]`, with the target `m + u₀ / log T` instead of `m + u₀ / ℓ̄_T`; `Γ₂` is absorbed in an arbitrarily small power of `log T` instead of `(log log T)⁴`. The blocks of Step 7 are those of `thm:lower`(ii) (`exists_blocks_event`), in `[√T, T]` |
| thm:sc | proved | Incognita.P009.sc_upper_pointwise (part (iii)), Incognita.P009.ucbA_sc_upper_anytime (part (iv)) | part (iii) in `Incognita/P009/UcbC.lean`: Step 1 is `eventually_ucbC_class_bound`, from `constant_level_remainder` with `κ = log ((C - 2) / 80)`, so that `4 T Ψ₂(-b) ≤ 20 e^κ L` is enough; the gluing uses LMLExplore's `indexAlgorithm` as `UCB-C`. Part (iv) in `Incognita/P009/UcbAClass.lean`, from `ucba_pointwise_remainder` (Step 2: `summable_pointwise_failure`, the first series by Bertrand's series with exponent 2 instead of an integral, `eventually_pointwise_remainder_le`) and `ucba_upper` (Step 3: `exists_gamma_le_mul_log`, the second entry of the minimum); the level is non-decreasing by `monotone_anytimeLevel_three_halves`, without derivative |
| thm:price | frozen | Incognita.Statements.P009.polyConstClass_eq_empty (part (i)), Incognita.Statements.P009.polyConstClassAnytime_eq_empty (part (ii)), Incognita.Statements.P009.ucbP_price_upper (part (iii)) | proofs: the same names under `Incognita.P009`; decision 15 |
| thm:price | proved | Incognita.P009.polyConstClass_eq_empty (part (i)), Incognita.P009.polyConstClassAnytime_eq_empty (part (ii)) | in `Incognita/P009/PriceLower.lean`, on the segment `[-4, 1]` of the Gaussian family. The two stages are shared by the parts: stage 1 (`eventually_price_stage_one`) uses `lem:mixture`(ii) through `stage_one_prob` instead of `lem:mixture`(i), so there is no factor `Γ₂`; stage 2 (`eventually_price_stage_two`) takes any event that costs the arm `2` at least `A L^{q + 2}` rounds, `q > p`: the abandon at the horizon for (i) (`q = -c - 3/2`), the union over the dyadic blocks of `[√T, T]` for (ii) (`q = -c - 1/2`; `exists_blocks_event` in `LowerBlocks.lean`), and applies `lem:explosion` with the budget `log T - M log log T`, `M ≥ 2p + 8`. The conditions on `T` are in `PriceThresholds.lean` |
| thm:price | proved | Incognita.P009.ucbP_price_upper (part (iii)) | in `Incognita/P009/UcbPPrice.lean`, from `frozen_gaussian_decomposition` with the split `1/2` instead of `lem:reduction`: the cost at a fixed horizon is `ucbp_cost_le` (normal, partial and failure terms), the conditions on `T` are `eventually_ucbp_conditions` and, for the partial term, `eventually_constantLevel_bounds` of `UcbC.lean` at `β = 3/2 + p` (`lem:2b-gauss`(c)). The decomposition needs no condition `T ≥ K`, so the paper's case `T < K` is not treated apart |
| lem:stack-U | frozen | Incognita.Statements.P009.stacks_indep_randomization | proof: the same name under `Incognita.P009`; decision 33 |
| lem:stack-U | proved | Incognita.P009.stacks_indep_randomization | in `Incognita/P009/RandomizedStacks.lean`. (i): a run with a randomization is the run of an LML algorithm whose policy is the conditional law of the action given the history (`exists_isAlgEnvSeq_of_randomized`), so LML's `hasLaw_rewardByCount_infinitePi` gives the law of the stacks; the independence of `U` is obtained by conditioning on the events `{U ∈ B}` of positive probability instead of `U = u` (`indepFun_randomization_rewardByCount`, with `ProbabilityTheory.HasCondDistrib.cond_preimage`), without a disintegration. (ii): the deterministic run on `(u, y)` (`exists_stack_run`, `history_stack_run_eq`). The non-degeneracy of `𝔪` and `θ_k ∈ Θ` are not used |
| lem:stopping | frozen | Incognita.Statements.P009.counts_stopping_time | proof: the same name under `Incognita.P009`; decisions 33, 34 |
| lem:stopping | proved | Incognita.P009.counts_stopping_time | in `Incognita/P009/RandomizedStacks.lean`, the paper's proof: on `{N_k(T) ≤ n}` the run is the deterministic run on `U`, the other stacks and the first `n` samples of `k` completed by zeros (`history_stack_run_eq`); the joint law from `indepFun_randomization_rewardByCount` and `hasLaw_rewardByCount_subtype`. The non-degeneracy of `𝔪` and `θ_k ∈ Θ` are not used |
| lem:mixture | frozen | Incognita.Statements.P009.mixture_lower (i), Incognita.Statements.P009.mixture_lower_localized (ii), Incognita.Statements.P009.mixture_constants_gaussian (last sentence) | proofs: the same names under `Incognita.P009`; decisions 1, 19, 20, 23 |
| lem:mixture | proved | Incognita.P009.mixture_lower (i) | in `Incognita/P009/MixtureLower.lean`: the case `S = [u₀, u₁]` of `mixture_lower_set`, with `∫_{u₀}^{u₁} du/u = log (u₁/u₀)` |
| lem:mixture | proved | Incognita.P009.mixture_lower_localized (ii) | in `Incognita/P009/MixtureLocalized.lean`, the paper's proof, on the steps shared with (i) (`mixture_pointwise`, `mixture_transfer`). The cost carries the event: `δ|s̃| + 1{𝒢 ≥ ℓ̄/2} (𝒢 - ½ log 𝒢 + ½ log (ℓ̄/(18r)))`, so that (`eq:1a-M1`) is one expectation without `P(B)` (`lintegral_stopped_localized_cost_le`). Step 3b is `glrWindow_bracket`, with the first-order conditions of `deriv_eq_of_isMax_window` (`MixtureLaplace.lean`); Step 3c is `exists_stopped_cost_bound` (Wald, `MixtureStopping.lean`), `lintegral_iSup_sum_llr_le_one` (Ville) and `robbins_expected_excess`; Step 3d is `measure_exists_le_glrWindow_le` (`glr_window_maximal` on the dyadic blocks) and `lintegral_ofReal_sub_le_of_tail`; the constants of Step 6' are `mixture_localized_constant_le`. `ϑ ∈ Θ` is not used (implied by `W ⊆ Θ`) |
| lem:mixture | proved | Incognita.P009.mixture_constants_gaussian (last sentence) | in `Incognita/P009/MixtureConstants.lean`: `c_E(1) = 3 e^{-8.5} / (9.6 √(2π))` and `c'_E(1) = 0.0526 e^{-15.18} / 3^{1.1}`, with `e^{8.5} ≤ 4915` (from `e^{17}` and Mathlib's `e < 2.7182818286`), `√(2π) ≤ 2.5067` (`π < 3.1416`), `e^{15.18} ≤ 3914000` (`e^{0.18}` by the Taylor bound `Real.exp_bound'`) and `3^{1.1} ≤ 3.3486` (its tenth power); the margins are 1.5 % and 0.3 % |
| lem:mixture | tool | Incognita.P009.mixture_lower_count | in `Incognita/P009/MixtureBandit.lean`: `lem:mixture`(i) with `ε = 1` for the count of an arm of a learner. The one space with a measure for each parameter is LML's array model (`Bandits.ArrayModel`): the samples are the row of the arm, the randomization is the learner's uniform variables with the other rows (`array_setting`), and `lem:stopping` is read there (`measurableSet_pullCount_le_array`, from LML's `hist_congr`). The same lemmas (`array_setting`, `array_cost_le`, `le_measureReal_of_array`) reduce `lem:mixture`(ii) to counts, for `thm:lower`(i) and (iii) |
| lem:maximal | frozen | Incognita.Statements.P009.glr_window_maximal | proof: the same name under `Incognita.P009`; decision 22 |
| lem:maximal | proved | Incognita.P009.glr_window_maximal | in `Incognita/P009/WindowMaximal.lean`, the paper's proof: the alternatives `λ₊ ∈ [λ, w₊]` and `λ₋ ∈ [w₋, λ]` of Step 2 are `exists_alternative_right` and `exists_alternative_left` (for any function with tangent lines; the left case is the right case for `t ↦ ψ(-t)`, the paper's reflection of the family done on `ψ` only), from the pointwise hypothesis `c ≤ f_x(t; λ)` at a point `t` where the maximum over the compact window is attained, `c = y/(2N)`; Ville's inequality for each likelihood ratio is `Incognita.measure_exists_le_prod_le_of_iIndepFun`, then a union bound; the non-degeneracy of `𝔪` is not used |
| cor:maximal | frozen | Incognita.Statements.P009.glr_window_expected_max | proof: the same name under `Incognita.P009`; decisions 20, 22 |
| cor:maximal | proved | Incognita.P009.glr_window_expected_max | in `Incognita/P009/WindowMaximal.lean`, the paper's proof: the blocks `[2^j, 2^{j+1})`, `j < J(n̄)`, cover `[1, n̄]` (`Nat.log 2`); pointwise, `ofReal (max_n 𝒢_n) ≤ ofReal y₀ + ∑_j ofReal (Y_j)` with `Y_j` the maximum over the block of `(𝒢_n - y₀)_+`; `E Y_j = ∫_0^∞ P(Y_j > s) ds ≤ 4 e^{-y₀/2}` by Mathlib's layer cake formula `lintegral_eq_lintegral_meas_lt` and `glr_window_maximal`; `𝒢_n` is measurable as a function of `x̄_n` (`measurable_iSup_glrWindow`: a supremum of continuous functions, bounded above, is lower semicontinuous) |
| lem:robbins | frozen | Incognita.Statements.P009.robbins_mixture (i), Incognita.Statements.P009.robbins_expected_excess (ii) | proofs: the same names under `Incognita.P009`; decisions 19, 20, 22 |
| lem:robbins | proved | Incognita.P009.robbins_mixture (i) | in `Incognita/P009/RobbinsMixture.lean`, the paper's proof: the martingale property is checked step by step (as in `gauss_mixture_martingale`) instead of mixing the martingales `dP_η/dP_λ`: `M_n = F_n(S_n)` and `∫ F_{n+1}(s + x) dP_λ(x) = F_n(s)` by Fubini's theorem (`integral_intervalIntegral_mixture`) and `∫ e^{(η - λ) x} dP_λ = e^{ψ(η) - ψ(λ)}` (`integral_exp_mul_expFamily`, from LMLExplore's `mgf_expFamily`); `E M_n = E M_1 = ∫_{W⁻} φ_{σ₁}(η - λ) dη ≤ 1`; integrability from `F_n(s) ≤ C (e^{(w₋ - λ) s} + e^{(w₊ - λ) s})`. (`eq:robbins-K1`) is `mixture_lower_of_isMaxOn`: Taylor's formula with the bounds on `ψ''` (`sub_sub_deriv_mul_le`), the Gaussian integral as a completion of the square (`exp_mul_gaussianPDFReal_eq`) and the mass `p₁` kept by the window (`measureReal_Icc_le_intervalIntegral_gaussianPDFReal`, through the law of `m ± s Z`); the non-degeneracy of `𝔪` is not used |
| lem:robbins | proved | Incognita.P009.robbins_expected_excess (ii) | in `Incognita/P009/RobbinsExcess.lean`, the paper's proof with `n₁ = n₀/2` in `robbins_mixture`, for a measurable modification of the samples (`Incognita.P000.exists_measurable_hasLaw`; `robbins_expected_excess_of_measurable`): Step 3 for one count is `excess_le_of_mixture`, where the monotonicity of `g(s) = log (1 + 2rs)/(2s - 1)` is replaced by Bernoulli's inequality `1 + 2rs ≤ (1 + 2r)^{2s - 1}` (so `r ≥ 1` is not used); `log (1/p₁) ≤ 1.076` is rounded up to `1.08`, which the constant `6.16` still allows, from `P(0 ≤ Z ≤ 1) ≥ 0.34` (`measureReal_gaussian_Icc_zero_one_ge`: the Taylor bound of `e^{-u}` at order 3 integrated on `[0, 1]`, `π < 3.15`) and `e^{-1.08} ≤ 0.34`; `E Q ≤ 1` and `E V_± ≤ 1` by the layer cake formula with an exponential tail (`MeasureTheory.lintegral_le_one_of_measure_lt_le_exp`) and Ville's inequality, for the mixture martingale (LMLExplore's `Supermartingale.measure_exists_le_le`) and for the likelihood ratio of `w_±` (`lintegral_iSup_sum_llr_le_one`) |
| thm:lower | frozen | Incognita.Statements.P009.lower_segment (part (i), the bound), Incognita.Statements.P009.lower_constant_gaussian (part (i), last sentence), Incognita.Statements.P009.lower_segment_anytime (part (ii)), Incognita.Statements.P009.lower_segment_anytime_third (part (iii)) | proofs: the same names under `Incognita.P009`; decisions 12, 35 |
| thm:lower | proved | Incognita.P009.lower_segment (part (i), the bound) | in `Incognita/P009/LowerSegment.lean`, the paper's proof. The parts that do not depend on the budget of the class, for (ii) and (iii) too, are in `LowerStages.lean`: `lem:mixture`(ii) for a count (`mixture_lower_localized_count`), (F1) (`klDiv_mul_count_le`, `arm_one_cost_le`, `arm_two_cost_le`), the cost of the ghosts for every `K ≥ 2` (`ghosts_cost_le`), stage 1 (`stage_one_prob`) and stage 2 (`stage_two_le`). The conditions on `T` are in `LowerThresholds.lean`: (C0), (C1), (E2) with `√T` (`eventually_stage_conditions`), (E3) (`eventually_explosion_gt`), (E1) (`eventually_budget_conditions`). `D₀ ≥ 0` is not needed: the constant `8 / c₁` is kept in (E3). When `v₋ ≤ 0` or `v₊ < v₋` there is no segment and `L_E = 0` |
| thm:lower | proved | Incognita.P009.lower_constant_gaussian (part (i), last sentence) | in `Incognita/P009/LowerConstant.lean`: from `c'_E(1) ≥ 4.0·10⁻⁹` (`mixture_constants_gaussian`), `8 / c₁ ≤ e^{31}` reduces to `512 √2 ≤ 4.0·10⁻⁹ e^{26}` (`√2 ≤ 1.4143`, `e > 2.718`) |
| thm:lower | proved | Incognita.P009.lower_segment_anytime (part (ii)), Incognita.P009.lower_segment_anytime_third (part (iii)) | in `Incognita/P009/LowerAnytime.lean`. One proof for the two parts, that of (iii) written for every family (`exists_anytime_threshold`, from `not_class_bound_anytime` in `LowerBlocks.lean`): (ii) follows because, for `c < -1/2`, `log t + c log log t + C` is below the third-order bound on `[√T, T]` for `T` large, so `lem:mixture`(i) and `Γ₂` are not needed. (`eq:1a-blocks`) is `sum_blocks_le` (a telescoping sum of the rounds not given to the arm `1`); (X2) also follows from it (`mul_prob_iUnion_blocks_le`), without `∑ 1/t_k`. The number of blocks times the smallest `log t_k` replaces `∑ log t_k`, and the slack `10 log log T` replaces `5 log log T`: the constant is still at most `32` (`anytime_constant_gaussian`). The stage lemmas of `LowerStages.lean` have a form `…_of_close`, with the class bound on the instances with `|θ₁ - θ₂| ≤ w₀` only, for (iii) |
| lem:explosion | frozen | Incognita.Statements.P009.explosion | proof: the same name under `Incognita.P009`; decisions 23, 35, 36 |
| lem:explosion | proved | Incognita.P009.explosion | in `Incognita/P009/Explosion.lean`, the paper's proof: `ℓ_r` is attained (`le_and_two_mul_sqrt_le_of_sInf_le`), Step 1 is `integral_truncated_count_le`, Step 2 is `mixture_lower_count` (`lem:mixture`(i) for the truncated count `N_k(T) ∧ M` of an arm under `trajMeasure`, `Incognita/P009/MixtureBandit.lean`), the arithmetic of Step 3 is `explosion_arith`; `λ̃ ≥ 0` (Step 1 of the paper) is not needed |
| lem:ghosts | frozen | Incognita.Statements.P009.ghosts | proof: the same name under `Incognita.P009`; decisions 33, 35, 36 |
| lem:ghosts | proved | Incognita.P009.ghosts | in `Incognita/P009/Ghosts.lean`, the paper's proof: `𝒦_j = I(θ_j, θ⋆)` is `expFamilyKinf_eq_klDiv` (LMLExplore's `dInf_image_expFamily`), (`eq:quad`) is `sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc` (from `sub_sub_deriv_mul_le`, with `v₋ > 0`), the arithmetic of (iii) is `ghost_budget_le`, and the law of the stacks of the ghosts is `hasLaw_rewardByCount_subtype` (`RandomizedStacks.lean`); `t ≤ T` is not used |
| thm:hk-upper | frozen | Incognita.Statements.P009.hk_upper_klucb (part (i), the explicit bound), Incognita.Statements.P009.hk_upper_klucb_const (part (i), "Hence": the constant `C₂`), Incognita.Statements.P009.hk_klucb_uniformClass (part (i), the class `𝒰_{-3/2}`), Incognita.Statements.P009.hk_upper_ucb2l (part (ii)) | proofs: the same names under `Incognita.P009`; decisions 19, 27, 29 |
| thm:hk-upper | proved | Incognita.P009.hk_upper_klucb, Incognita.P009.hk_upper_klucb_const, Incognita.P009.hk_klucb_uniformClass | part (i), in `Incognita/P009/HkUpperKlucb.lean`, the paper's proof: `forall_glrIndex_le_of_klIndex_le` reads the index along a run, `frozen_index_reduction` gives the frozen problem, `lintegral_passage_split` is the splitting of Step 1 at the midpoint `w` and at `θ⋆`, the three terms are `normal_kl_passage`, `blocks_kl_horizon` and `sum_failures`; `eventually_constantLevel` is Step 4 |
| thm:hk-upper | proved | Incognita.P009.hk_upper_ucb2l (part (ii)) | in `Incognita/P009/Ucb2l.lean`, the paper's proof: Step 1 is `frozen_gaussian_decomposition` (`FrozenDecomposition.lean`, from `lem:reduction` and `lem:crossing`), Step 4 is `measureReal_large_crossing_zero_le` and `measureReal_large_crossing_le` (`TwoLevelCrossing.lean`, the Gaussian mixture on dyadic blocks), Steps 2, 3 and the assembly at a fixed horizon are `two_level_cost` (`TwoLevelCost.lean`), and Steps 0 and 5 are `ucb2lHighLevel_mem`, `tendsto_ucb2lHighLevel_sub`, `ucb2l_cost_le` and `tendsto_ucb2l_error`. Differences of route: `ℓ_h` is located in `[log T / 2, log T]` by the intermediate value theorem; the small gaps use `1 ≤ Φ̄(√n Δ - b_l) + Φ̄(b_l / 2)` for `n ≤ n₁`; the failures at counts `≤ n₁` use one bound with the factor `(1 + y + y²/2) e^{-y}`, `y = b_h (1 - η) Δ`, for every gap; the error terms are explicit functions of `log T` |
| lem:reduction | frozen | Incognita.Statements.P009.frozen_index_reduction | proof: the same name under `Incognita.P009`; decisions 20, 37 |
| lem:reduction | proved | Incognita.P009.frozen_index_reduction | in `Incognita/P009/FrozenReduction.lean`, the paper's proof: Step 1 on one run is `pullCount_le_of_frozenIndex_lt` (the last pull of `a`, with P007's `exists_action_eq_and_pullCount_eq`), Step 3 is LML's independence of the stacks of `a` and `⋆` and the measurability of `(τ_a, G_a)` in the sequence of the indices (`measurable_passage_returns`). The non-degeneracy of `𝔪`, `θ_k ∈ Θ`, `T ≥ K` and the optimality of `⋆` are not used |
| lem:glr-index | frozen | Incognita.Statements.P009.glr_index_event (i), Incognita.Statements.P009.glr_index_compare (ii), Incognita.Statements.P009.glr_index_halfLine (iii) | proofs: the same names under `Incognita.P009`, from the lemmas of `Incognita/P009/GlrIndex.lean` below; decisions 17, 18 |
| lem:glr-index | proved | Incognita.P009.glrIndex_lt_iff | (i), in `Incognita/P009/GlrIndex.lean`: (`eq:2a-event`) for `ℓ ≥ 0`, any `n`; with `Incognita.P009.glrSup_mono` (monotonicity of `R(x; ·)` by the convexity of `ψ`, LMLExplore's `convexOn_cgf`), `glrSup_left` (`R(x; a₁) = 0`), `glrIndex_mem_Icc` (`U ∈ 𝒜`, so `{U < a₁} = ∅`), `glrIndex_mono_level` (`ℓ ↦ U` non-decreasing). The continuity of `R(x; ·)` is not proved: the proof of (`eq:2a-event`) uses only its lower semicontinuity at `w`, from the continuity of `ψ` at `w` for a fixed `t < w` |
| lem:glr-index | proved | Incognita.P009.glrSup_deriv_cgf_eq_klDiv | (ii), in `Incognita/P009/GlrIndex.lean`: `R(ψ'(t); λ) = KL(P_t, P_λ)` (Bregman form `glrSup_deriv_cgf`); `le_glrSup`, `antitone_glrSup`, `glrSup_of_le_deriv` are the other three claims |
| lem:glr-index | proved | Incognita.P009.exists_glr_halfLine | (iii), in `Incognita/P009/GlrIndex.lean`: `λ*` and `z` are existential (no new definition); the event by `lt_glrSup_iff_of_isMax`, for any maximiser of `s_n`; the maximiser comes from tangent lines of `ψ` (and, in the Gaussian zone, the intermediate value theorem for `t ↦ I(t, w)`) instead of the paper's computation of `s_n'`; the uniqueness of the maximiser is not stated |
| lem:glr-index | proved | Incognita.P009.glr_index_event (i), Incognita.P009.glr_index_compare (ii), Incognita.P009.glr_index_halfLine (iii) | the frozen statements, in `Incognita/P009/GlrIndexProofs.lean`, from the lemmas above; (i) adds the continuity of `R(x; ·)` on `𝒜` (`continuousOn_glrSup`: after clamping to `𝒜`, a supremum over the compact `𝒜` of a jointly continuous function, Mathlib's `IsCompact.continuous_sSup`) and `n R(x; U) ≤ ℓ` (from `glrIndex_lt_iff` at `w = U`); (iii) adds the uniqueness of the maximiser by the strict tangent line of `ψ` (`cgf_add_deriv_cgf_mul_sub_lt_cgf`, from LMLExplore's `strictMonoOn_deriv_cgf`) |
| lem:mills | frozen | Incognita.Statements.P009.mills_identity (a), Incognita.Statements.P009.mills_bound (b), Incognita.Statements.P009.mills_gaussian_zone (c), Incognita.Statements.P009.mills_restricted_zone (d); the last sentence ("for `w = a₁` the event is empty") is part of Incognita.Statements.P009.glr_index_event | proofs: the same names under `Incognita.P009`; decisions 17–19 |
| lem:mills | proved | Incognita.P009.mills_identity (a), Incognita.P009.mills_restricted_zone (d) | in `Incognita/P009/Mills.lean`: the change of measure `P_θ(S_n ∈ B) = E_{λ}[1{S'_n ∈ B} e^{(θ - λ) S'_n - n (ψ(θ) - ψ(λ))}]` is `measureReal_sum_mem_eq_integral` (the law of the sample is the product `P_θ^{⊗n}`, Mathlib's `iIndepFun.hasLaw_pi`; densities by LMLExplore's `withDensity_expFamily` and Tau Ceti's `pi_withDensity`), applied to the event `{U^ℓ_n < w} = {S_n < n z}` of `lem:glr-index`; `D_n ≥ 0` from `z < ψ'(w)` (tangent line of `ψ` at `w`); in (d), `λ* = a₁` by the uniqueness of the maximiser (`glr_index_halfLine`) and `(ψ'(w) - z) d = I(w, a₁) + ℓ/n` |
| lem:mills | proved | Incognita.P009.mills_bound (b), Incognita.P009.mills_gaussian_zone (c) | in `Incognita/P009/MillsBound.lean`. (b) is `integral_exp_undershoot_le` at the law `P_{λ*}`, with `γ ≤ a₂ - a₁`; the supremum `ρ̄` is finite by `bddAbove_third_moment` and positive by `sq_norm_charFun_le`; `ℓ > 0` and the maximality of `λ*` are not used. Difference of route: the paper's proof uses the Berry–Esseen inequality with Shevtsova's constant, which is in none of the dependencies; the Lean proof does not use it (next two rows) and gives the paper's constant `C_J`. (c) is the paper's proof: `ℓ/n = I(λ*, w) ≤ v₊ (w - λ*)² / 2` and `z = ψ'(λ*)` (`glr_index_halfLine`), and `ψ'(w) - ψ'(λ*) ≥ v₋ (w - λ*)` from the sum of the two divergences |
| lem:mills | proved | Incognita.P009.integral_exp_undershoot_le | the Laplace transform of the undershoot, for any i.i.d. sum with a third moment, in `Incognita/P009/Undershoot.lean`: `E[e^{-γ (b - S_n)} 1{S_n < b}] ≤ e/(e-1) (1/(γ √(2π v n)) + 2 · 0.4748 ρ / (v^{3/2} √n))`. The exponential is bounded by translates of the Fejér kernel (next row), the mean of each by `(2/τ) ∫_0^τ (1 - t/τ) |φ(t)|^n dt` (`integral_sinc_sq_le`), `τ = 2.4 v / ρ`, with `|φ(t)|² ≤ 1 - v t² + (2/5) ρ |t|³` (`sq_norm_charFun_le`, by symmetrisation) and `∫_0^S (1 - s/S) e^{-(s²/2)(1 - 0.96 s/S)} ds ≤ 3/2` (`integral_triangle_mul_exp_le`). The constants obtained are `3.6/(1.82 π) = 0.6297 ≤ 0.6311` and `1.5 ≤ 1.5022` |
| lem:mills | proved | Incognita.P009.exp_mul_le_tsum_sinc_sq | the majorant, in `Incognita/P009/FejerMajorant.lean`: for `y ≤ 0`, `e^{g y} ≤ 1.2 ∑_{m ≥ 0} e^{-g h m} sinc² (τ (y + m h)/2)`, `h = 1.82 π/τ`; the two translates around `y` are enough (`rpow_le_sinc_sq_add`, by the weighted inequality of the means and Taylor polynomials); `cos_le_one_sub_add_cube` is `cos x ≤ 1 - x²/2 + |x|³/10` |
| lem:sum-failures | frozen | Incognita.Statements.P009.sum_failures | proof: the same name under `Incognita.P009`; decisions 17, 19, 20 |
| lem:sum-failures | proved | Incognita.P009.sum_failures | in `Incognita/P009/SumFailures.lean`, the paper's proof: the bound of one term is `prob_failure_le` (`mills_identity` with `mills_gaussian_zone` in the Gaussian zone, with `mills_bound` and `mills_restricted_zone` in the restricted zone), the two sums are `∑_{n ≥ 1} e^{-α √n} ≤ 2/α²` (from `tsum_exp_neg_mul_sqrt_le`) and `∑_{n ≤ N} n^{-1/2} ≤ 2 √N`, and the constant is `failure_constants_le` |
| lem:blocks-kl | frozen | Incognita.Statements.P009.blocks_kl_window (i), Incognita.Statements.P009.blocks_kl_horizon (ii) | proofs: the same names under `Incognita.P009`; decisions 17, 20 |
| lem:blocks-kl | proved | Incognita.P009.blocks_kl_window (i) | in `Incognita/P009/BlocksKl.lean`, the paper's proof: the alternative `λ₋` is `exists_le_glrTerm_of_lt_glrSup` (intermediate value theorem for the Bregman form `I(t, λ) = R(ψ'(t); λ)`, `glrSup_deriv_cgf`, instead of the divergence `t ↦ I(t, λ)`), and Ville's inequality for the likelihood ratio `∏_{i<n} dP_{λ₋}/dP_λ(X_i)` is `Incognita.measure_exists_le_prod_le_of_iIndepFun` (LMLExplore's `measure_exists_le_seqBlockProd_le` along independent variables), with LMLExplore's density `withDensity_expFamily`; `a₁ < a₂` and the non-degeneracy of `𝔪` are not used |
| lem:blocks-kl | proved | Incognita.P009.blocks_kl_horizon (ii) | in `Incognita/P009/BlocksKl.lean`, the paper's proof: empty event at `λ = a₁` (`glrIndex_mem_Icc`), `{U^ℓ_n < λ} = {ℓ < n R(x̄_n; λ)}` otherwise (`glrIndex_lt_iff`), and the union bound over the blocks `[(1 + 1/ℓ)^i, (1 + 1/ℓ)^{i+1})` with (i) on each |
| lem:normal-kl | frozen | Incognita.Statements.P009.normal_kl_passage (a), Incognita.Statements.P009.normal_kl_returns (b) | proofs: the same names under `Incognita.P009`; decisions 17, 19, 20 |
| lem:normal-kl | proved | Incognita.P009.normal_kl_passage (a), Incognita.P009.normal_kl_returns (b) | in `Incognita/P009/NormalKl.lean`. Steps 1–3 are the paper's: `glrIndex_lt_of_lt_llr`, the moments of the log-likelihood ratio (`llr_step_moments`), Chernoff's bound (`integral_exp_llr_step_le`), Lorden's inequality (next row); `llr_walk_passage_visits` gathers them. Difference of route in (b): instead of the strong Markov property at the passage `σ` above `ℓ`, the visits of `(-∞, ℓ]` by the walk are compared with `σ` by induction on the horizon (`Incognita.sum_measureReal_walk_le_le`), with the same constant `6 r` |
| cite:Lor70-thm1 | proved | Incognita.mul_sum_measureReal_walk_le_le | Lorden's inequality, not in the dependencies, in `Incognita/ForMathlib/Probability/Process/Lorden.lean`, in the form `I E[σ(b) ∧ n] ≤ b + E[(ξ⁺)²]/I` that Wald's identity gives it. No stopping time: `V_n(b) = E[σ(b) ∧ n]` is defined by the renewal equation of the first step (`measureReal_infinitePi_eq_integral`); by induction on `n`, `V_n` is subadditive and the overshoot `ρ_n` satisfies `I V_n(b) ≤ b + ρ_n(b)` and `∫_0^b ρ_n + ρ_n(b)²/2 ≤ E[(ξ⁺)²] V_n(b)/2`; the three inequalities give the bound |
| lem:2a-gauss-mixture | frozen | Incognita.Statements.P009.gauss_mixture_martingale | proof: the same name under `Incognita.P009`; decision 17 |
| lem:2a-gauss-mixture | proved | Incognita.P009.gauss_mixture_martingale | in `Incognita/P009/GaussMixture.lean`: the martingale property is checked step by step instead of by the mixture over `η ∼ 𝒩(0, 1/ϱ)` and Fubini: given the walk up to `n`, `ξ_n` is independent of law `𝒩(0, 1)` (Tau Ceti's `condExp_comp_prodMk_ae_eq_integral_of_indep`, with Mathlib's `indep_iSup_of_disjoint`), and `integral_mixture_step` is the Gaussian integral `∫ √(ϱ/(s+1)) e^{(b+x)²/(2(s+1))} d𝒩(0,1)(x) = √(ϱ/s) e^{b²/(2s)}` (P001's `lintegral_ofReal_exp_quadratic`); integrability from the law `𝒩(0, n)` of `B_n` (`hasLaw_sum_gaussian`); the tail is LMLExplore's Ville inequality `Supermartingale.measure_exists_le_le`; `y ≥ 0` is not used |
| lem:2a-sums | frozen | Incognita.Statements.P009.sum_exp_neg_sqrt (a), Incognita.Statements.P009.sum_rpow_exp_neg_sqrt (b), Incognita.Statements.P009.sum_unimodal_le_integral (c) | proofs: the same names under `Incognita.P009`; decision 20 |
| lem:2a-sums | proved | Incognita.P009.sum_exp_neg_sqrt (a), Incognita.P009.sum_rpow_exp_neg_sqrt (b) | in `Incognita/P009/ElementarySums.lean`: (a) is `lem:2b-gauss`(b), `tsum_exp_neg_mul_sqrt_le`; (b) compares the term `n` with `∫_{n-1}^n (1 + x^ζ) e^{-c √x} dx` (`sum_range_rpow_exp_neg_sqrt_le`), as the paper, and evaluates the two integrals by Mathlib's `integral_rpow_mul_exp_neg_mul_rpow` (`integral_rpow_mul_exp_neg_mul_sqrt`) instead of the substitution `x = u²` |
| lem:2a-sums | refuted | Incognita.P009.sum_unimodal_le_integral_false | (c): the frozen statement `sum_unimodal_le_integral` is false as written: its right-hand side parses as `∫_0^∞ (φ + 2 h sup φ)`, which is `0` when `sup φ > 0` (statement correction `SC1`); the paper's statement, with the frozen hypotheses, is proved as `Incognita.P009.sum_unimodal_le_integral_v2` (`Incognita/P009/UnimodalSums.lean`) |
| lem:2a-sums (SC1) | frozen | Incognita.Statements.P009.sum_unimodal_le_integral_v2 (c) | correction SC1: the integral in parentheses, `(∫_0^∞ φ) + 2 h sup φ`; supersedes `sum_unimodal_le_integral`; witness `Incognita.P009.sum_unimodal_le_integral_v2_satisfiable`; proof: `Incognita.P009.sum_unimodal_le_integral_v2`; decision 20 |
| lem:2a-sums (SC1) | proved | Incognita.P009.sum_unimodal_le_integral_v2 (c) | in `Incognita/P009/UnimodalSums.lean` (the draft of `Exploration/P009/UnimodalSums.lean`, moved), the paper's proof: with `J` the first index with `x_J ≥ x*`, the terms before `J - 1` against `∫_{x_j}^{x_{j+1}} φ` (`mul_sum_range_le_integral_of_monotoneOn`), those after `J` against `∫_{x_{j-1}}^{x_j} φ` (`mul_sum_range_le_integral_of_antitoneOn`), the two terms `J - 1`, `J` by `sup φ`; summability from the bounded partial sums |
| thm:anytime-upper | frozen | Incognita.Statements.P009.anytime_upper_ucbR (part (i)), Incognita.Statements.P009.anytime_upper_klucbR (part (ii)) | proofs: the same names under `Incognita.P009`; decisions 24, 27 |
| thm:anytime-upper | proved | Incognita.P009.anytime_upper_ucbR (part (i)) | in `Incognita/P009/AnytimeRaised.lean`, from `decomp_raised`, `normal_raised` and `raised_crossing`; `κ ≥ 0` and `ℓ_min ≤ 2` are not used. The anytime failure of a count is `lintegral_raised_anytime_failure_le` (margin at least `Δ/4`, `Z > v/2`, or neither, `v = √s Δ`). In the third region the margin fails only if `v < 4 B(ℓ(s), s)`, so `p*(b_s, s)` is at most `64 ℓ(s) p*(b_s, s) / v²`, summable over `s` by `summable_pstar_anytimeLevel`: the paper's three cases and its threshold `σ_T` are not needed. The first region is `exists_sum_raised_crossing_le` (`RaisedSum.lean`): the sum `∑ x_s^ϑ / ((1 + x_s^ϑ)² s log s)`, `x_s = Δ log s`, telescopes (`sum_rpow_div_log_le`). The final failure is `sum_lintegral_final_failure_le_of_le` (`ConstantLevel.lean`, a boundary that depends on the count; the constant boundary of `prop:ucba` is a case) and `eventually_final_failure_le` (`AnytimeUpper.lean`, `β ≤ 1`, shared with `prop:ucba`(ii)) |
| thm:anytime-upper | proved | Incognita.P009.anytime_upper_klucbR (part (ii)) | in `Incognita/P009/AnytimeRaisedKl.lean`, the paper's proof. Step 1 is `klucbR_decomposition` (`DyadicDecomposition.lean`), where the minimum `m_j` is replaced by the two events `{m_j < θ⋆}` and `{m_j < w_m}` that Step 3 uses, and the rounds before `2^{j₁}` are counted together; Step 2 is `normal_raised_kl`; Steps 3 and 4 are `exists_sum_block_cost_le`, with the real analysis in `RaisedLevelSum.lean`. Differences of route, for convenience: the first probability (Step 3a) is bounded by `lem:blocks-kl`(ii) (`blocks_kl_horizon`) instead of `lem:maximal`; the bracket of `lem:raised-crossing-kl` is at most a constant times `ℓ^{-ϑ} + ℓ^{-1/2} + x^ϑ / (1 + x^ϑ)²` (`raised_kl_bracket_le`), and the sum of the last term over the blocks telescopes (`sum_rpow_div_level_le`) instead of using `lem:2a-sums`(c) |
| lem:decomposition | frozen | Incognita.Statements.P009.decomposition (the bound), Incognita.Statements.P009.decomposition_margins ("Moreover") | proofs: the same names under `Incognita.P009`; decisions 24, 25 |
| lem:decomposition | proved | Incognita.P009.decomposition_margins ("Moreover") | in `Incognita/P009/DecompositionMargins.lean`: (1) divides `z + G(T, s) < √s Δ` by `√s`; (2) writes `D_t(n, s) = b_t (√(n / s) - 1)`, with the sign of `√(n / s) - 1` and the monotonicity of `b_t` (the positivity of the level is not used) |
| lem:decomposition | proved | Incognita.P009.decomposition (the bound) | in `Incognita/P009/Decomposition.lean`, on the stacks of rewards (LML): counting as in `Incognita.P006.pullCount_le_add_sum_indicator_of_forall`; a pull of `a` at the count `s` gives a crossing of the walk of a best arm (`exists_walk_le_of_action_eq`), which is independent of the stack of `a`; the general facts on index policies (the pulled arm has the largest index almost surely) are in `Incognita/StochasticBandits/IndexPolicyRun.lean`. The positivity of the level and `T ≥ 2` are not used |
| lem:crossing | frozen | Incognita.Statements.P009.crossing_drift (i), Incognita.Statements.P009.crossing_sqrt (ii), Incognita.Statements.P009.psi2_neg_le (iii), Incognita.Statements.P009.sum_normal_tail (iv) | proofs: the same names under `Incognita.P009`, from the lemmas of `Incognita/P009/Crossing.lean` and `CrossingTail.lean` below; decision 21 |
| lem:crossing | proved | Incognita.P009.measureReal_exists_crossing_le | (i), in `Incognita/P009/Crossing.lean`: the walk is `S_n = ∑_{i < n} X_i` with `X_i` independent of law `𝒩(0, 1)`; for every `n ≥ 1` (no bound `m`, as the paper notes) and every `b` (the paper's `b > 0` is not used); the middle term `∑_{n ≥ 1} Φ̄(b + γ √n)` is `measureReal_exists_crossing_le_tsum`. The sum-integral comparison is replaced by a pointwise count, `#{n ≥ 1 : c √n < Y} ≤ Y₊² / c²` (`tsum_measure_mul_sqrt_lt_le` in `Incognita/P009/CrossingTail.lean`) |
| lem:crossing | proved | Incognita.P009.measureReal_exists_le_neg_mul_sqrt_le_iInf | (ii), for `b ≥ 0`, with `p*(b, m)` written as the infimum over `η ∈ (0, ∞)`; the bound at a fixed `η` is `measureReal_exists_le_neg_mul_sqrt_le`, Lévy's inequality `measureReal_exists_le_le_two_mul` (first crossing time, symmetry of `S_N - S_n`). These two lemmas also assume the steps measurable (`Measurable (X i)`), which the paper's random walk is |
| lem:crossing | proved | Incognita.P009.integral_max_sub_sq_le | (iii), `Ψ₂(-b) = ∫ max (z - b) 0 ^ 2 ∂𝒩(0, 1)`, in `Incognita/P009/CrossingTail.lean`: the paper's closed form of `Ψ₂(-b)` and Mills' bound are merged into one comparison with the derivative of `-φ(z) ((1 + b²)(1/z - 1/z³ + 3/z⁵) + z - 2b)` (`hasDerivAt_millsAntideriv`) |
| lem:crossing | proved | Incognita.P009.tsum_cdf_sub_mul_sqrt_le_sq_add_one | (iv), `Φ̄(√s Δ - b)` written `cdf (gaussianReal 0 1) (b - Δ √s)`, for every `b`; with the summability of the series |
| lem:crossing | proved | Incognita.P009.crossing_drift (i), Incognita.P009.crossing_sqrt (ii), Incognita.P009.psi2_neg_le (iii), Incognita.P009.sum_normal_tail (iv) | the frozen statements, in `Incognita/P009/CrossingProofs.lean`, from the lemmas above; the probabilities in `ℝ≥0∞` are `ENNReal.ofReal` of the `P.real` of the lemmas; in (i) the event with `n ≤ m` is contained in the event for every `n ≥ 1`; the hypotheses `b > 0` of (i) and (iv) and `m ≥ 1` of (i) and (ii) are not used |
| lem:3-pstar | frozen | Incognita.Statements.P009.pstar_bound | proof: the same name under `Incognita.P009`, from `Incognita.P009.pstar_le` below; decision 21 |
| lem:3-pstar | proved | Incognita.P009.pstar_le | in `Incognita/P009/Crossing.lean`: `√e` is `exp (1 / 2)`; the entry `1` is the value at `η = m` (one block) instead of the limit `η → ∞`; the tail factor is `cdf_neg_div_sqrt_le` |
| lem:3-pstar | proved | Incognita.P009.pstar_bound | the frozen statement, in `Incognita/P009/CrossingProofs.lean`: `pstar_le` |
| prop:ucba | frozen | Incognita.Statements.P009.ucba_upper (part (i)), Incognita.Statements.P009.ucba_upper_anytime (part (ii)) | proofs: the same names under `Incognita.P009`; decisions 24, 26, 27 |
| prop:ucba | proved | Incognita.P009.ucba_upper (part (i)) | in `Incognita/P009/RoundLevel.lean`, from `decomposition` and `decomposition_margins`; Steps 1 and 4 are `sum_cdf_normal_le` and `sum_lintegral_final_failure_le` (`ConstantLevel.lean`), Step 2 is `lintegral_anytime_failure_le_drift`, Step 3 `lintegral_anytime_failure_le_pstar`: the paper's two cases and its numerical bound `sup x² Φ̄(x) < 0.1663` are replaced by one split, `√s g_s ≥ v/4` or `Z + b_T > 3v/4` (`v = √s Δ`), and `1{Z + b_T > 3v/4} ≤ (16/9) (Z + b_T)₊² / v²`, whose mean is at most `(16/9) (b_T² + 1) / v²` |
| prop:ucba | proved | Incognita.P009.ucba_upper_anytime (part (ii)) | in `Incognita/P009/AnytimeUpper.lean`: `Γ̄ < ∞` is `bddAbove_gamma`; each term of the sum in `Γ(T)` is at most a term that does not depend on `T` (`anytime_term_le`), since `2 b_T² ≤ 8 b_s²` when `b_s > b_T / 2`, so the threshold `σ_T` of Step 6b is not needed; `∑ Ψ₂(-b_s)` by Bertrand's series `∑ 1 / (n (log n)^p)`, `p = 3/2 - β > 1` (`Real.summable_inv_mul_log_rpow`, `Incognita/ForMathlib/Analysis/PSeries.lean`) |
| lem:monotone | frozen | Incognita.Statements.P009.raised_boundary_monotone | proof: the same name under `Incognita.P009`, from the two theorems of the next row (`n`, `s` cast to `ℝ`); decision 24 |
| lem:monotone | proved | Incognita.P009.raised_boundary_monotone, Incognita.P009.antitoneOn_raisedBoundary_sub, Incognita.P009.monotoneOn_raisedBoundary_sub | in `Incognita/P009/RaisedBoundary.lean`: `B(ℓ, m)` is `√(2 (ℓ + ϑ log₊(ℓ / m)))`, `n`, `s` positive reals, `ϑ > 0` (`ϑ ≤ 1` not used); without derivatives, by `√x' - √x = (x' - x) / (√x' + √x)` (`sqrt_mul_raisedBoundary_sub_le`) and the paper's two facts, `d_{m'} ≤ d_m` (`posLog_div_sub_posLog_div_le`) and Step 2 (`mul_add_posLog_div_le`, by `log x ≤ x - 1`) |
| lem:decomp-raised | frozen | Incognita.Statements.P009.decomp_raised | proof: the same name under `Incognita.P009`, from the theorems of the next row and `decomposition`; decisions 24, 25 |
| lem:decomp-raised | proved | Incognita.P009.raisedBoundary_sub_le_of_le, Incognita.P009.raisedBoundary_sub_le_of_lt, Incognita.P009.sqrt_two_mul_raisedLevel_le | the hypotheses only, in `Incognita/P009/RaisedBoundary.lean`: (`eq:3-D`) and `G(s, s) ≤ G(T, s)` for `G(t, n) = √(2 raisedLevel β κ ℓ_min ϑ t n)`, `β ≤ 1`, `0 < ϑ ≤ ℓ_min`; the level is non-decreasing by `monotone_anytimeLevel` (`β ≤ 1`, by `log x ≤ x - 1` and `log 3 > 1`); the conclusion, that of `lem:decomposition`, is in the next row |
| lem:decomp-raised | proved | Incognita.P009.decomp_raised | in `Incognita/P009/Decomposition.lean`: `decomposition` and `decomposition_margins` with the hypotheses of the previous row; `ϑ ≤ 1` is not used |
| lem:raised-crossing | frozen | Incognita.Statements.P009.raised_crossing | proof: the same name under `Incognita.P009`; decisions 21, 24 |
| lem:raised-crossing | proved | Incognita.P009.raised_crossing | in `Incognita/P009/RaisedCrossing.lean`, with the paper's three ranges of the count. The sum over the blocks is `sum_range_exp_neg_mul_pow_le`: the exponential integral `E₁` is not used, only `e^{-qz} log q ≤ G(z) - G(qz)` for `G(z) = e^{-z} log (1 + 1/z)`, the function that bounds `E₁` in the paper |
| lem:normal-raised | frozen | Incognita.Statements.P009.normal_raised | proof: the same name under `Incognita.P009`; decisions 21, 24 |
| lem:normal-raised | proved | Incognita.P009.normal_raised_le_add_posLog, Incognita.P009.normal_raised_of_log_le | the case `log ℓ ≤ 4.7` only, in `Incognita/P009/NormalRaised.lean`: the bound `ℓ + log₊ ℓ + 1/2` that Step 3 of the paper's proof gives, here without the exact form and Chebyshev's covariance inequality, by `B(ℓ, s) ≤ √(2 (ℓ + log₊ ℓ))` (`s ≥ 1`, `ϑ ≤ 1`) and `lem:crossing`(iv) at that constant boundary (`tsum_cdf_sub_mul_sqrt_le_sq_add_one`); the case `log ℓ > 4.7` (Steps 4 to 6, the penalty of the integer part) is in the next row |
| lem:normal-raised | proved | Incognita.P009.normal_raised | the frozen statement, in `Incognita/P009/NormalRaised.lean`: `normal_raised_of_log_le` for `log ℓ ≤ 4.7`, and `normal_raised_of_le` for `ℓ ≥ 100` (Steps 4 to 6), from the exact form with the penalty, `normal_cost_add_penalty_le` (`NormalCost.lean`, shared with `lem:ma3-normal`(i)). The penalty of Step 5 is bounded without counting the pieces between the thresholds: for `δ ∈ [0, 1]`, either `k(z - δ) = k(z)` and `pen(z) ≥ δ (b - 3/2)`, or `k(z - δ) ≤ k(z) - 1` and `pen(z - δ) ≥ y - δ (1 + B_1)` (`le_penalty_add_penalty`), so `E[pen(Z)] ≥ 0.12 min {…}` (`le_integral_gaussianReal_of_le_add_sub`), with `δ = min {1, y / (2b)}`; the raise at the exit is split at `Z = -b/4` instead of `-b/2` |
| lem:normal-raised-kl | frozen | Incognita.Statements.P009.normal_raised_kl | proof: the same name under `Incognita.P009`; decisions 19, 20, 28 |
| lem:normal-raised-kl | proved | Incognita.P009.normal_raised_kl | in `Incognita/P009/NormalRaisedKl.lean`. Step 1 is the paper's (`glrIndex_lt_of_lt_llr`). Difference of route in Steps 2 and 3, for convenience: instead of following the walk `Y` from its first crossing (strong Markov property, Wald's identity, Lorden's inequality given the past), a count with `Y_n ≤ Λ(ℓ, n)` either has `Y_n ≤ ℓ + c_ζ`, which costs `ℓ + c_ζ + 6 r` by `lem:normal-kl` (`tsum_measure_llr_walk_le`), or has `Y_n > ℓ` and `n ≤ ℓ / (e I)`, which costs at most `0.82 r` by Chebyshev's inequality at each count (`measure_lt_llr_walk_le`, `sum_chebyshev_le`); same constant `6.82 r` |
| lem:raised-crossing-kl | frozen | Incognita.Statements.P009.raised_crossing_kl | proof: the same name under `Incognita.P009`; decisions 19, 28 |
| lem:raised-crossing-kl | proved | Incognita.P009.raised_crossing_kl | in `Incognita/P009/RaisedCrossingKl.lean`, from the events and sums of `Incognita/P009/RaisedEvents.lean`, with the paper's three ranges (restricted zone; Gaussian zone with `n ≤ 2ℓ`; Gaussian zone with `n > 2ℓ`, by dyadic blocks). Differences of route in Step 3, for convenience: the sum over the blocks telescopes (`sum_blocks_exp_le`) instead of the two numerical series, and the maximum at an end of `𝒜` uses the threshold `ℓ + x` instead of `ℓ + √2 x`; the constants obtained are smaller than `C_b` |
| lem:2b-gauss | frozen | Incognita.Statements.P009.gauss_tail_shift (a), Incognita.Statements.P009.gauss_tail_sums (b), Incognita.Statements.P009.pstar_bound_sharp (c) | proofs: the same names under `Incognita.P009`, from the lemmas of `Incognita/P009/GaussianTails.lean` below; the first claim of (b) is also `lem:2a-sums`(a) (`sum_exp_neg_sqrt`); decision 21 |
| lem:2b-gauss | proved | Incognita.P009.cdf_neg_add_le (a), Incognita.P009.tsum_exp_neg_mul_sqrt_le and Incognita.P009.mul_tsum_cdf_neg_add_mul_sqrt_le (b), Incognita.P009.pstar_le_two_mul_sqrt_two_mul_exp (c) | in `Incognita/P009/GaussianTails.lean`: `∑_{k ≥ 1}` is `∑' k : ℕ` at `k + 1`; in (b) `χ(bx)` is written out and `T ≥ 0` (the paper's `T ≥ 1` is not used); the sum is compared with `∫_1^{1+M}` by Mathlib's `AntitoneOn.sum_le_integral`; in (c) `√(2e)` is `√(2 * exp 1)`; `tsum_exp_neg_mul_sqrt_le` is also `lem:2a-sums`(a), the same inequality |
| lem:2b-gauss | proved | Incognita.P009.gauss_tail_shift (a), Incognita.P009.gauss_tail_sums (b), Incognita.P009.pstar_bound_sharp (c) | the frozen statements, in `Incognita/P009/CrossingProofs.lean`, from the lemmas above (in (b), `T` natural, cast to `ℝ`) |
| lem:ma3-normal | frozen | Incognita.Statements.P009.normal_cost_level (i), Incognita.Statements.P009.ma3_normal_cost (ii) | proofs: the same names under `Incognita.P009`; decisions 20, 21, 30 |
| lem:ma3-normal | proved | Incognita.P009.normal_cost_level (i), Incognita.P009.ma3_normal_cost (ii) | the frozen statements. (i) in `Incognita/P009/NormalCost.lean`, the paper's proof: `tsum_cdf_eq_integral_count` (Step 1), `count_mul_le` (Step 2), `integral_add_level_sq_le` (Step 3: the covariance inequality is the pointwise `z β̂(z) ≤ z β̂(0)`), `integral_level_sq_le` (Step 4). (ii) in `Incognita/P009/Ma3NormalCost.lean`, with (M1) `ma3Level_le_of_le` and (M2) `lower_le_ma3Level`, `ma3Level_le_plateau`, `ma3Level_le_upper`: the sum of tails is `ofReal_mul_lintegral_exit_sub_one_le`; the first term applies `normal_raised` with the slope `1 ≥ ϑ`, which covers `ϑ = 0`; the third is `mul_tsum_cdf_le_one_add`; `e^y < 2 √π` is not used |
| lem:blocks | frozen | Incognita.Statements.P009.concave_boundary_crossing | proof: the same name under `Incognita.P009`; decision 21 |
| lem:blocks | proved | Incognita.P009.concave_boundary_crossing | in `Incognita/P009/ConcaveBoundary.lean`, not by the paper's proof (Brownian motion, chords and blocks): one application of Ville's inequality to a discrete mixture of exponential martingales with slopes `x + √(2Λ̃(k))/√k` (`Incognita.measure_exists_one_le_lintegral_exp_le_of_iIndepFun`); this gives the constant 60.6 ≤ 62; `measure_exists_walk_le_boundary_le` is the bound for the boundary before the constants are put in |
| lem:ma3-blocks | frozen | Incognita.Statements.P009.gaussian_index_blocks | proof: the same name under `Incognita.P009`; decision 21 |
| lem:ma3-blocks | proved | Incognita.P009.gaussian_index_blocks | in `Incognita/P009/GaussianBlocks.lean`, the paper's proof: Ville's inequality for the exponential supermartingale `d ∑_{k<n} (θ₀ - X_k) - d² n/2`, `d = x + √(2G(M)/M)` (the log-likelihood ratio of `𝒩(θ₀ - d, 1)` to `𝒩(θ₀, 1)`), from `Incognita.measure_exists_le_mul_sum_sub_le_of_iIndepFun` (LMLExplore's time-uniform sub-Gaussian bound, for independent variables) |
| lem:ma3-tail | frozen | Incognita.Statements.P009.ma3_fall_split (o), Incognita.Statements.P009.ma3_fall_plateau (i), Incognita.Statements.P009.ma3_fall_branch (ii) | proofs: the same names under `Incognita.P009`; decisions 21, 31 |
| lem:ma3-tail | proved | Incognita.P009.ma3_fall_split (o), Incognita.P009.ma3_fall_plateau (i), Incognita.P009.ma3_fall_branch (ii) | in `Incognita/P009/Ma3Tail.lean`, the paper's proof: (o) by (M2), `lower_le_ma3Level`; (i) by (M3), `min_plateau_eq_of_le`, then `measureReal_exists_crossing_le_tsum` with `gauss_tail_sums`, and the Mills bound at each `k ≤ n_p`; (ii) by `concave_boundary_crossing` at `ℓ = ℓ_T` and LMLExplore's layer cake bound `MeasureTheory.lintegral_ofReal_le_two_mul_sqrt_of_measure_lt_le`; the bounds on the integrals need no measurability of `D_p`, `D_b` |
| lem:2b-decomp | frozen | Incognita.Statements.P009.ma3_decomp | proof: the same name under `Incognita.P009`; decisions 27, 30, 31 |
| lem:2b-decomp | proved | Incognita.P009.ma3_decomp | in `Incognita/P009/Ma3Decomp.lean`: Step 1 is `frozen_gaussian_decomposition_fall` (`FrozenDecomposition.lean`), which counts the pulls of `a` directly instead of through the exit time of `lem:reduction`, and from which `frozen_gaussian_decomposition` is now deduced; Step 2 is `one_le_mul_one_sub_sq`, with `ma3_normal_sum_le` (extracted from the proof of `ma3_normal_cost`) at the gap `Δ - D_+`. The hypothesis `T ≥ K` is not used |
| prop:sc-empty | frozen | Incognita.Statements.P009.scClass_empty_gaussian (first sentence), Incognita.Statements.P009.scClass_empty_gaussian_class ("in particular") | proofs: the same names under `Incognita.P009` |
| prop:sc-empty | proved | Incognita.P009.scClass_empty_gaussian, Incognita.P009.scClass_empty_gaussian_class | in `Incognita/P009/ScEmpty.lean`: the first action has the law `alg.policyZero ()` on every instance (`hasLaw_action_zero_trajMeasure`), so `E_θ[N_k(T)] ≥ p_k` (`measureReal_policyZero_le_integral_pullCount`); the arm `k` is one with `p_k > 0` instead of `p_k ≥ 1/K`, and the bound fails at `T = T₀` |
| lem:continuity | frozen | Incognita.Statements.P009.counts_continuity_bound (the bound), Incognita.Statements.P009.counts_continuous (continuity on `Θ^K`), Incognita.Statements.P009.counts_lipschitz_gaussian (Gaussian family) | proofs: the same names under `Incognita.P009`; decision 16 |
| lem:continuity | proved | Incognita.P009.counts_continuity_bound, Incognita.P009.counts_continuous, Incognita.P009.counts_lipschitz_gaussian | in `Incognita/P009/Continuity.lean`, through `Incognita.P009.abs_integral_pullCount_sub_le` (any two bandits with finite divergences arm by arm): the count is a function of the history of the first `T` rounds with values in `[0, T]`, so Pinsker's inequality is applied to the laws of the histories, whose divergence is `∑_j E_θ[N_j(T)] I(θ_j, θ'_j) ≤ T ∑_j I(θ_j, θ'_j)` (LMLExplore's divergence decomposition), instead of the laws of the first `T` samples of each stack (Step 1 of the paper's proof is not needed); continuity by the Bregman form of `I` and the analyticity of `ψ` on `Θ` |
| lem:mixture-set | frozen | Incognita.Statements.P009.mixture_lower_set | proof: the same name under `Incognita.P009`; decisions 19, 20, 23, 32 |
| lem:mixture-set | proved | Incognita.P009.mixture_lower_set | in `Incognita/P009/MixtureLower.lean`, the paper's proof of `lem:mixture`(i), written for a Borel `S`. The time is `σ = τ ∧ ⌊n*⌋` (`exists_truncation`); the mixture of the `P_{ϑ-u}` is the measure `𝕄 = m_σ P_ϑ`, so no measurability of `t ↦ ℙ t` is needed (`mixture_skeleton`, with Jensen's inequality of Step 1 by the tangent line of `exp`). Step 2 is `mixture_pointwise`, from `laplace_dichotomy` and `lintegral_mixture_le` (`MixtureLaplace.lean`); the change of measure of Steps 1, 5 and 6 is `mixture_transfer`. Steps 3 and 4 are `lintegral_stopped_cost_le` (`MixtureStopping.lean`): Wald's identities (`wald_centred`), `glr_window_expected_max`, and `δ|M_σ| ≤ (1 + δ²M_σ²)/2` instead of Cauchy–Schwarz. In Step 5, `δ|s̃| ≤ 2√(rℓ̄)` comes from the likelihood ratio at the single point `u = u₀/(2√(rℓ̄))`, without the paper's two cases. The change of measure at `σ` is `lintegral_stopped_eq`; the constants of Step 6 are `mixture_constant_le` |
| lem:3-unif | frozen | Incognita.Statements.P009.constant_level_remainder | proof: the same name under `Incognita.P009`; decisions 21, 27 |
| lem:3-unif | proved | Incognita.P009.constant_level_remainder | in `Incognita/P009/ConstantLevel.lean`, from `decomposition` with the constant boundary `b = √(2ℓ)`: Step 1 of the proof of `prop:ucba` is `sum_cdf_normal_le` and Step 4 is `sum_lintegral_final_failure_le`, both for one real boundary value `b`; the anytime failures are at most the final ones (`q_s ≤ r_T` and `g_s = g_s'` at a constant level) |
| lem:3-pointwise | frozen | Incognita.Statements.P009.ucba_pointwise_remainder | proof: the same name under `Incognita.P009`; decisions 21, 24, 27 |
| lem:3-pointwise | proved | Incognita.P009.ucba_pointwise_remainder | in `Incognita/P009/PointwiseRemainder.lean`, from `decomposition` and `decomposition_margins`: (F1) is `cdf_neg_add_le_mul_exp`, for every real `b`; Steps 2 and 3 are one lemma for the anytime and the final failure of a count, `lintegral_crossing_margin_le` |
| lem:2b-pn | frozen | Incognita.Statements.P009.ucbP_normal_term | proof: the same name under `Incognita.P009`; decisions 20, 21, 38 |
| lem:2b-pn | proved | Incognita.P009.ucbP_normal_term | in `Incognita/P009/UcbPNormal.lean`, from `capped_normal_cost` (the sum of the Gaussian tails) and `ofReal_mul_lintegral_exit_sub_one_le`. Steps 1–3 are `normal_cost_add_penalty_le`; Step 4 takes the raise at the exit count of `z = -b_C/2`; Step 5 bounds the penalty at two points as in `lem:normal-raised` (`le_penalty_add_penalty`) instead of counting the pieces, with the constants `0.0516 y` and `0.102 b_C`. The conditions `log T - ℓ_C ≤ c₀ log T` and `(log T - ℓ_C) e^{-ℓ_C/4} ≤ 1` are not used |
| lem:2b-pf | frozen | Incognita.Statements.P009.ucbP_failure_term | proof: the same name under `Incognita.P009`; decisions 20, 21, 38 |
| lem:2b-pf | proved | Incognita.P009.ucbP_failure_term | in `Incognita/P009/UcbPFailure.lean`: Step 1 is the union bound `measureReal_exists_crossing_le_sum`, Step 2 `mul_exp_neg_ucbpLevel_le` (the regimes are split at the count `1` instead of `n_r`: a level equal to `log T` costs `1` at any count), Step 3 `sum_Ico_rpow_mul_exp_neg_sqrt_le`; `ucbp_failure_cost` is the bound on the sum of the tails, used also by `ucbP_price_upper`. `κ ≥ 2` is not used |
| cite:INC-P007-lem:stack | cited | Incognita.Statements.P007.rewardByCount_stack | the frozen statement of P007 |
| cite:Lor70-thm1 | cited | (not frozen) | Lorden's bound on the overshoot |
| cite:She11-be | cited | (not frozen) | Berry–Esseen bound of Shevtsova; not used by the Lean proof of `lem:mills`(b) |

## Modelling decisions

1. **The family.** `def:family` takes a non-zero σ-finite measure `𝔪` on `ℝ`, not supported on a
   single point. Its members are LMLExplore's `𝔪.expFamily id θ` (the tilt `𝔪.tilted (θ ·)`, of
   density `e^{θx - ψ(θ)}`), `ψ = cgf id 𝔪`, `Θ = interior (integrableExpSet id 𝔪)`, the mean
   `μ(θ) = ψ'(θ)` is the integral of `id` (LMLExplore's `integral_expFamily`) and
   `I(θ, λ) = KL(P_θ, P_λ)` is Mathlib's `klDiv` (LMLExplore's `klDiv_expFamily` gives the Bregman
   form). No new definition: the standing assumptions on `𝔪` become hypotheses of the statements
   (`[SigmaFinite 𝔪] [NeZero 𝔪]` and `∀ c, ¬ id =ᵐ[𝔪] fun _ ↦ c`, LMLExplore's form of "not
   supported on a single point"); the non-emptiness of `Θ` follows from the parameter set. The
   parameter set is the predicate `IsParameterSet 𝔪 A`: a compact interval `Icc a₁ a₂ ⊆ Θ` with
   `a₁ < a₂`, or `𝔪 = gaussianReal 0 1` and `A = univ` (the paper's normalised Gaussian density is
   the law `𝒩(0, 1)`; its family is `𝒩(θ, 1)`, `expFamilyBandit_gaussian`).
2. **Instances.** An instance is `θ : α → ℝ` with `∀ k, θ k ∈ A`; the arms are a type `α` with
   `[Fintype α]`/`[Finite α]`, `[Nontrivial α]` (`K ≥ 2`), `[DecidableEq α]`, `[MeasurableSpace α]`,
   `[MeasurableSingletonClass α]` (roadmap's Lean conventions). The bandit kernel is
   `expFamilyBandit 𝔪 θ` (arm `k` has law `P_{θ_k}`). LMLExplore has no named constructor for it
   in general; its Lai–Robbins bounds use the set `{ν | ∀ a, ν a ∈ 𝔪.expFamily id '' Θ}`, which is
   `expFamilyClass 𝔪 Θ` (`expFamilyClass_interior`). For the Gaussian family it is LMLExplore's
   `gaussianBandit θ 1` (`expFamilyBandit_gaussianReal_eq_gaussianBandit`), so that the Gaussian
   statements can use LMLExplore's results on `gaussianBandit` (`integral_id_gaussianBandit`,
   `hasSubgaussianMGF_gaussianBandit`, `le_integral_regret_gaussianBandit`, its Markov instance). Sub-optimality is the paper's `θ_a < θ⋆`,
   written `θ a < ⨆ k, θ k`; it is equivalent to LML's `0 < gap` since `μ` is increasing.
3. **`𝒦_inf`.** `expFamilyKinf 𝔪 θ a` is LMLExplore's `dInf` on the laws `𝔪.expFamily id '' Θ`
   (the set of `dInf_image_expFamily`), from `P_{θ_a}` at the level `μ⋆ = μ(θ⋆)`, the mean of
   `P_{⨆ k, θ k}`; the strict inequality `μ(λ) > μ⋆` of the paper is that of `dInf`. It is valued in
   `ℝ≥0∞` (roadmap convention); in the bounds it is taken in `ℝ` by `ENNReal.toReal`, harmless since
   it is positive and finite at every sub-optimal arm of an instance in `Θ^K` (and the Gaussian
   value is `Δ_a² / 2`, `expFamilyKinf_gaussian`).
4. **Learners, runs, counts.** A learner is LML's `Algorithm Unit α ℝ` (P007's `def:learner`; the
   paper's internal randomization `U` and maps `f_t` are the policy kernels, as the paper's
   Conventions paragraph says), its run on `ν` is `trajMeasure alg (Environment.bandit ν)` and
   `N_a(T)` is LML's `pullCount IT.action a T`: rounds are numbered from `0` and the count of the
   rounds `0, …, T - 1` is the paper's `N_a(T)` (rounds `1, …, T`), as the paper itself notes. A
   horizon-dependent learner `(π_T)` is `π : ℕ → Algorithm Unit α ℝ` (P007's `def:family`); the
   values `π 0, π 1, π 2` are never used by the classes (`T ≥ T₀ ≥ 3`). The regret
   `R_T = Σ_a Δ_a E[N_a(T)]` is the integral of LML's `regret` (P007's `def:regret`).
5. **Uniform classes.** `uniformClass 𝔪 A c` is the set of `π` with `∃ C, ∃ T₀ ≥ 3, ∀ T ≥ T₀,
   ∀ θ ∈ A^K, ∀ a, θ_a < θ⋆ → E[N_a(T)] ≤ (log T + c log log T + C) / 𝒦_inf + 1`, the quantifiers in
   the paper's order (`C` and `T₀` before the instance). The quantifier over the instance carries
   `∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)]` (needed by `trajMeasure`), which holds for every
   `θ ∈ A^K` since `A ⊆ Θ` (`isMarkovKernel_expFamilyBandit`; an instance for the Gaussian family),
   so it does not weaken the class. `uniformClassAnytime` is the same bound for one learner at every
   round `t ≥ T₀`. The sets are the paper's `𝒰_c` and `𝒰_c^any`, so "`𝒰_c = ∅`" is
   `uniformClass 𝔪 A c = ∅`.
6. **Pointwise bounds and `𝒮_C`.** `SatisfiesPointwiseBound 𝔪 c π θ a` is (`eq:pointwise`), with
   `C'` and `T' ≥ 3` depending on `θ` and `a`; the hypotheses `θ ∈ (𝒜')^K` and `θ_a < θ⋆` stay in
   the statements. The class `𝒮_C(𝒜')` is P007's `IsUniformlySuperFastConvergentFamily π
   (expFamilyClass 𝔪 𝒜') C` (every `T ≥ 2`, `Δ_a` LML's `gap`) and, for an anytime learner,
   `IsUniformlySuperFastConvergent alg (expFamilyClass 𝔪 𝒜') C`: the paper cites
   [INC-P007, Definition 3.10] for it, so no new definition.
7. **Polynomial constant.** `polyConstClass T₀ c p B` is fixed to the Gaussian family
   (`expFamilyBandit (gaussianReal 0 1) θ`, `θ ∈ ℝ^K`), with `Δ_a^{-p}` the real power
   `gap … a ^ (-p)` (positive base at every sub-optimal arm). The paper's ranges `p ≥ 0`, `B ≥ 0`,
   `T₀ ≥ 3` are hypotheses of the statements, not of the definition.
8. **Algorithms.** Each index policy of Section 3 (`KL-UCB_𝒜`, `UCB-2L`, `UCB-A`, `UCB-R`,
   `KL-UCB-R_𝒜`, `MA-3`, `UCB-C`, `UCB-P`) is "pull every arm once, then an arm of largest index,
   any tie rule independent of the stacks". As P007's `IsHoeffdingUCB`, it is the predicate
   `IsIndexPolicy alg I` on an `Algorithm Unit α ℝ`: after every history, the policy is concentrated
   on the arms of largest index `I n h`; an arm not pulled has the index `⊤`, so every arm is pulled
   once before any is pulled twice (the paper's rounds `1, …, K`), and the tie rule, a function of
   the history and of the internal randomization, is independent of the stacks. A horizon-dependent
   algorithm is `∀ T, IsIndexPolicy (π T) (I_T)`. The Gaussian indices are `gaussianIndex ℓ` with the
   level `ℓ(t, N)` of the algorithm, taken at the round `t = n` (LML's round `n` follows the
   history of `n` rounds, the paper's `H_t` with `t = n`) and the count `N = N_k(t)`; the indices of
   `KL-UCB_𝒜` and `KL-UCB-R_𝒜` are `klIndex`, the restricted index `glrIndex` of (`eq:index-glr`)
   on `𝒜 = [a₁, a₂]` (in the parameter scale, as the paper, which compares the arms by `λ`). With
   the level `log (t + 1)`, `gaussianIndex` is P007's UCB index (`isIndexPolicy_gaussianIndex_log_iff`);
   with the levels `log (1 + (t + 1) log² (t + 1))` and `2 log₊ (T / (K N))` it is the index of
   LMLExplore's `ucbF 1` and `moss 1 T` (`gaussianIndex_eq_ucbFIndex`, `gaussianIndex_eq_mossIndex`),
   and LMLExplore's `indexAlgorithm` gives a learner of every Gaussian index
   (`isIndexPolicy_indexAlgorithm`, `measurable_gaussianIndex`), the witnesses the frozen
   statements on these algorithms will use.
9. **The high level of `UCB-2L`.** The paper defines `ℓ_h` as the solution, larger than
   `log log T - 4 log log log T`, of `T e^{-ℓ} / (4 √π ℓ^{3/2}) = log log T - 4 log log log T - 1`,
   for `log T` large enough. The left-hand side decreases in `ℓ > 0`, so `ucb2lHighLevel T` is the
   infimum of the `ℓ > ucb2lDrop T` at which the left-hand side is at most the right-hand side: the
   solution whenever it exists, a junk value otherwise (the statements on `UCB-2L` hold above a
   threshold only); `ucb2lHighLevel_eq` checks that it is the solution when one exists. `n₁` is
   `Nat.floor` of the paper's expression.
10. **What the constants depend on.** The paper says on what each constant and threshold depends;
    the frozen statements say it by the order of the quantifiers. A constant "depending only on `ψ`
    and `𝒜`" (`C₁`, `C₂`, `C₃`) is an existential after `𝔪` and `𝒜` and before the type of arms
    `α` (`∃ C, ∀ (α : Type*) [Fintype α] …`), a threshold "depending on `(ψ, 𝒜, K)`" an
    existential after `α`; the sequence `ε_T` of `thm:main`(ii), "depending on `T` only", comes
    before `α`; those of `thm:ma3`(ii) after `α` and the parameters. Where nothing depends on `K`
    and no constant is existential, `α` is an implicit argument (`[Finite α]` where no sum over the
    arms or `K` appears, a lint requirement).
11. **Learners in the statements.** "A learner using the horizon `T`" (lower bounds) is any LML
    `Algorithm Unit α ℝ`, quantified after `T`; "an anytime learner" is one `Algorithm`
    quantified before the round. An algorithm of Section 3 at the horizon `T` is any learner `alg`
    with `IsIndexPolicy alg I_T`, quantified after `T`, so that the statements cover every tie rule
    and the bounds are stated at the horizon where they hold, without a family `π`. The witnesses
    check that such learners exist at every horizon (`isIndexPolicy_indexAlgorithm`, with
    `measurable_gaussianIndex` and the new `measurable_klIndex`).
12. **Existential instances.** A lower bound "there are an instance `θ ∈ 𝒜^K` and a sub-optimal arm
    `a` with …" is `∃ θ, (∀ k, θ k ∈ 𝒜) ∧ ∃ a, θ a < ⨆ k, θ k ∧ ∀ [IsMarkovKernel …], bound`: the
    kernel is Markov for every `θ ∈ 𝒜^K` (`isMarkovKernel_expFamilyBandit`), so the `∀` over the
    instance proof neither weakens nor strengthens the bound. For the Gaussian family the instance
    is global and no binder is needed. A round "`t ∈ [√T, T]`" is a natural `t` with
    `√T ≤ t ∧ t ≤ T`, and "`ε_T → 0`" is `Tendsto ε atTop (𝓝 0)` for `ε : ℕ → ℝ`.
13. **Open intervals and the class `𝒮_C` (`thm:sc`).** "`𝒜' ⊆ Θ` is an open interval" is
    `IsOpen 𝒜' ∧ 𝒜'.OrdConnected` with `𝒜' ⊆ interior (integrableExpSet id 𝔪)`: the open intervals of
    `ℝ`, bounded or not, as the word says; the proof of parts (i) and (ii) uses no bound on `𝒜'`
    (only segments inside it and the openness of `Θ`), and for the Gaussian family with `𝒜' = ℝ`
    the class is empty (`prop:sc-empty`). `𝒮_C(𝒜')` is P007's class on `expFamilyClass 𝔪 𝒜'`
    (decision 6); the class is defined for `C > 0`, so the existential `C_A` of part (iv) comes with
    `0 < C_A`, and "`𝒮_C(𝒜') ≠ ∅`" in part (iii) is the existence of a family in the class.
14. **Null and meagre sets.** The set of part (i) (and (ii)) is
    `G = {θ | (∀ k, θ k ∈ 𝒜') ∧ θ a < ⨆ k, θ k ∧ SatisfiesPointwiseBound 𝔪 c π θ a}`. "Lebesgue-null"
    is `volume G = 0` for the Lebesgue measure of `α → ℝ` (Mathlib's product measure,
    `[Fintype α]`). "Meagre in `(𝒜')^K`" is `IsMeagre G` in `α → ℝ`: `G ⊆ (𝒜')^K`, an open set, and a
    subset of an open set `U` is meagre in `U` if and only if it is meagre in the whole space (a set
    nowhere dense in `U` is nowhere dense in the space, since a non-empty open set inside its closure
    would meet `U`; conversely the trace on `U` of a nowhere dense set is nowhere dense in `U`). The
    paper's proof shows the second form directly (Step 6, "also nowhere dense in `(𝒜')^K`").
15. **Lower bounds of `thm:price` as emptiness; the learners of Section 5.** Parts (i) and (ii)
    say "a learner in `𝒞_{T₀}(c, p, B)` has `c ≥ -3/2 - p`" (resp. `-1/2 - p`). They are frozen in
    the contrapositive form "`𝒞_{T₀}(c, p, B) = ∅` for `c < -3/2 - p`, `B ≥ 0`, `T₀ ≥ 3`", the form of
    `thm:main`'s `uniformClass_eq_empty`, logically equivalent. The non-vacuity of the classes is
    the content of part (iii) (`ucbP_price_upper`: `UCB-P` is in `𝒞_{T₀}(-3/2 - p, p, B_F)`), not of
    a cheap witness: a learner of such a class must pull a far sub-optimal arm `1 + o(1)` times,
    uniformly, which no learner of the library is proved to do. The learners `UCB-C`, `UCB-A` and
    `UCB-P` are predicates on `π T` (or on one `alg`) as in decision 11; when the statement is a
    property of the family `(π_T)` (a class, a pointwise bound as `T → ∞`), the family is
    quantified with `∀ T ≥ 3, IsIndexPolicy (π T) …` (the paper's `(π_T)_{T ≥ 3}`; the class and
    the pointwise bound use only `T ≥ 3`); otherwise the learner at the horizon `T` is quantified
    after `T`. The two-armed instance of `prop:fixed`(iii) is on `Bool`, the paper's arm `1` being
    `true`.
16. **`lem:continuity`.** `I(θ_j, θ'_j)` is Mathlib's `klDiv` of the two laws, taken in `ℝ` by
    `ENNReal.toReal` (finite on `Θ`, LMLExplore's `klDiv_expFamily`). The bound is stated under
    `∀ [IsMarkovKernel …]` for both instances (decision 12). "Continuous on `Θ^K`" is the continuity
    of the map on the subtype `{θ // ∀ j, θ j ∈ Θ}`, which is `ContinuousOn` on `Θ^K`: the run needs
    a Markov instance, built in the statement by `letI` from `isMarkovKernel_expFamilyBandit`.
    "Lipschitz in each coordinate with the constant `T^{3/2}/2`" is the bound
    `|E_θ[N_k(T)] - E_{θ'}[N_k(T)]| ≤ T^{3/2}/2 · |θ_j - x|` for `θ' = Function.update θ j x`.
17. **One stack of samples (Appendix `sec:pf-hk`).** "`X_1, X_2, …` i.i.d. of law `P_θ`" is a
    sequence `X : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)` with `HasLaw (X i) P_θ ℙ` and
    `iIndepFun X ℙ` (the form of P005's `confidence_sequence`), `X_i` being `X (i - 1)`; it applies
    to the stack of an arm in the bandit run (P007's `rewardByCount_stack`) as to the coordinates of
    a product measure. `S_n = ∑_{i < n} X i`, `x̄_n = S_n / n`, and the index of the first `n`
    samples is `glrIndex 𝔪 a₁ a₂ ℓ n x̄_n`. `R_𝒜(x; λ)` is the indexed supremum over the subtype
    `[a₁, λ]` of `(t - λ) x - ψ(t) + ψ(λ)`, as in `GlrIndex.lean`. A deterministic claim on the
    index of `x̄_n` (`lem:glr-index`) is stated for every real mean `x` (or sum `S`), hence on every
    sample. Probabilities are the measure `ℙ` of the event in `ℝ≥0∞` (`ℙ.real` for the identity of
    `lem:mills`(a)). The expectation `E_{λ*}` of `lem:mills` under another law is taken over a
    second i.i.d. sequence `Y` of law `P_{λ*}` on `(Ω', ℙ')`, `Q_n` depending only on the law of the
    sample; the log-likelihood ratio `log (dP_{λ*}/dP_θ)|_{𝓕_n}` is written out by (`eq:1a-lr`).
    The walk of `lem:2a-gauss-mixture` has measurable steps (the paper's random variables are
    measurable), so that its natural filtration (`Filtration.natural`, `𝓕_n = σ(B_0, …, B_n)`) is
    defined; "martingale" is Mathlib's `Martingale` for it.
18. **The maximiser `λ*_n` of `lem:glr-index`(iii).** "The maximum of `s_n` on `[a₁, w)` is
    attained at a point `λ*_n`" is frozen as the existence of a maximiser and the conclusions for
    every maximiser: the paper's proof shows that it is unique (`ψ` is strictly convex), so the two
    readings coincide. `lem:mills` takes a maximiser `λ*` and `z = s_n(λ*)` as hypotheses (the
    paper's "as in `lem:glr-index`(iii)"); the Gaussian and restricted zones are the hypotheses
    `ℓ/n < I(a₁, w)` and `I(a₁, w) ≤ ℓ/n`.
19. **The constants of a compact `𝒜` (`s:curv`, `s:2a-const`).** No new definition: the
    statements define them by `let`. `ψ''` is `iteratedDeriv 2 (cgf id 𝔪)` (the variance of `P_t`,
    LMLExplore's `variance_expFamily`), `v₋ = min_𝒜 ψ''` and `v₊ = max_𝒜 ψ''` are the `sInf` and
    `sSup` of the image of `[a₁, a₂]`, `r = v₊ / v₋`, `ρ̄` is the `sSup` of the image of `[a₁, a₂]`
    by `t ↦ ∫ |x - ψ'(t)|³ dP_t`, `|𝒜| = a₂ - a₁`; these maxima and minima are attained (continuous
    functions on the compact `𝒜 ⊆ Θ`). `C_J` and `A_F` are the paper's formulas in these terms.
20. **Sums and expectations of counts.** A sum of probabilities over the counts `n ≥ 1` is a
    `tsum` in `ℝ≥0∞` over `n + 1`, `n ∈ ℕ`, so that it needs no summability; the stopping count
    `τ_a(w)` is the infimum in `ℕ∞` of the counts (`⊤` for none), `G_a(w)` the cardinal
    `Set.encard`, and their expectations lower Lebesgue integrals; a bound `I · E[…] ≤ b` of the
    paper is the inequality in `ℝ≥0∞` with `ENNReal.ofReal I` and `ENNReal.ofReal b`, which also
    asserts the finiteness of the expectation (`I > 0`). The real series of `lem:2a-sums` are
    `tsum`s stated with their summability (a `tsum` of a series that is not summable is `0`).

21. **Gaussian random walks and tails (Sections `sec:pf-anytime`, `MA-3`).** "A random walk
    with `𝒩(0, 1)` steps" and "the sum of `s` i.i.d. variables of law `𝒩(0, 1)`" are, as in
    decision 17, a sequence `ξ : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)` with
    `HasLaw (ξ i) (gaussianReal 0 1) ℙ` and `iIndepFun ξ ℙ`, and `S_n = ∑_{i < n} ξ i` (the paper's
    times `n ≥ 1`; measurable steps where a proof needs a filtration, `crossing_sqrt`). `Φ̄(x)` is
    `cdf (gaussianReal 0 1) (-x)`, `φ` is `gaussianPDFReal 0 1`, and
    `Ψ₂(-b) = E[(Z - b)₊²]` is `∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1`. The crossing bound
    `p*(b, m)` of `s:3-pstar` is written out (no new definition): the indexed infimum over the
    subtype `Ioi 0` of `2 (⌊log m / log (1 + η)⌋₊ + 1) Φ̄(b / √(1 + η))`, `m` natural. Probabilities
    are measures in `ℝ≥0∞` and series of reals are stated with their summability (decision 20).
22. **The windowed likelihood ratio (Appendix `sec:pf-mixture`).** `Λ_x(λ'; λ)` (`eq:1a-f`) is
    written out, and `𝒢_n(λ)` is the indexed supremum over the subtype `[w₋, w₊]` of
    `n Λ_{x̄_n}(t; λ)`, `x̄_n = S_n / n` (`= 0` at `n = 0`, the paper's `𝒢_0 = 0`); the samples are
    as in decision 17. The log-likelihood ratio `log dP_η/dP_λ|_{𝓕_n}` is written out by
    (`eq:1a-lr`). The subscript-minus names `w₋, w₊, v₋, v₊` are `wm, wp, vm, vp` in Lean (`₋` is
    not an identifier character). The martingale `(M_n)_{n ≥ 1}` of `lem:robbins`(i) is
    `k ↦ M_{k+1}` for the natural filtration of `k ↦ S_{k+1}`.
23. **The setting of the mixture lemma.** Under `ℙ_λ` the samples are i.i.d. of law `P_λ`, `U` is
    independent of them and its law does not depend on `λ`: a measurable space `Ω` with a
    probability measure `ℙ t` for each `t ∈ W` (the parameters the lemma uses), measurable
    `X : ℕ → Ω → ℝ` and `U : Ω → 𝒰` with `HasLaw (X i) P_t (ℙ t)`, `iIndepFun X (ℙ t)`,
    `IndepFun U X (ℙ t)` and `(ℙ t).map U = (ℙ ϑ).map U`. The stopping time `τ : Ω → ℕ∞` of
    `𝓕_n = σ(U, X_1, …, X_n)` is Mathlib's `IsStoppingTime` unfolded: `{τ ≤ n}` is measurable for
    the σ-algebra induced by `(U, X_1, …, X_n)`. (`eq:H`) is an inequality in `ℝ≥0∞` with the lower
    Lebesgue integral of `τ` (decision 20), and `{τ ≤ n*}` is `{(τ : ℝ≥0∞) ≤ ENNReal.ofReal n*}`.
24. **Boundaries and levels (Appendix `sec:pf-anytime`).** "The index policy with boundary
    `G : ℕ_{≥1}² → (0, ∞)`" is given by its level `ℓ = G² / 2`: `IsIndexPolicy alg (gaussianIndex ℓ)`
    with `ℓ(t, n) > 0` for `t, n ≥ 1`, and `G(t, n) = √(2 ℓ(t, n))`; every positive boundary is of
    this form, and the Gaussian index `μ̂ + √(2 ℓ(t, N) / N)` is `μ̂ + G(t, N) / √N` (decision 8 for
    the round). `UCB-A` with a level `ℓ(t)` of the round only is `gaussianIndex fun t _ ↦ ℓ t` (its
    boundary `b_t = √(2 ℓ(t))`), and `UCB-R` is `gaussianIndex (raisedLevel (1/2) κ ℓ_min ϑ)`, whose
    boundary `√(2 λ(t, n))` is the paper's `B(ℓ(t), n)`. The raised boundary
    `B(ℓ, n) = √(2ℓ + 2ϑ log₊(ℓ / n))` of a real level `ℓ` is written out as
    `√(2 (ℓ + ϑ log₊(ℓ / n)))` (`Real.posLog`), with `ϑ ∈ (0, 1]`, the standing range of the
    appendix (Algorithm `alg:ucbr`), as a hypothesis. (`eq:3-D`) is written out for counts and
    rounds `n, s, t ≥ 1`.
25. **The decomposition (`lem:decomposition`).** It is stated for a Gaussian instance `θ`, a
    sub-optimal arm `a`, `Δ = θ⋆ - θ_a` and a walk `S_n = ∑_{i < n} ξ i` as in decision 21; the
    times `n ≤ s` of `q_s` and `n ≤ T - 1` of `r_T` start at `1`. The expectation over the
    independent `Z ∼ 𝒩(0, 1)` is the lower Lebesgue integral against `gaussianReal 0 1` of
    `z ↦ 1{z < c_s} (q_s(g_s(z)) + r_T(g'_s(z)))`, `q_s` and `r_T` being the measures `ℙ` of the events
    in `ℝ≥0∞`; the bound is in `ℝ≥0∞` with `ENNReal.ofReal (E N_a(T) - 1)` on the left (its right-hand
    side is finite). The "Moreover" facts are deterministic and form a statement of their own
    (`decomposition_margins`).
26. **The remainder `Γ(T)` of `prop:ucba` (`eq:3-Gamma`).** No new definition: it is written out by
    `let`, with `Ψ₂(-x) = ∫ z, max (z - x) 0 ^ 2 ∂𝒩(0, 1)` and `p*` as in decision 21; the sum over
    `s < T` is over `1 ≤ s ≤ T - 1`. "The first entry of the minimum is `+∞` if `b_s = b_T`" is
    `if b_s < b_T then min … else (second entry)`, the level being non-decreasing (`b_s ≤ b_T`).
    `Γ̄ = sup_{T ≥ 3} Γ(T) < ∞` is `BddAbove (Γ '' Ici 3)` and `Γ̄ = sSup (Γ '' Ici 3)`.
27. **Bounds `𝒦_inf (E N_a(t) - 1) ≤ X`.** `thm:anytime-upper` and `prop:ucba` are stated in the
    paper's form, the product of `(expFamilyKinf 𝔪 θ a).toReal` and `E N_a(t) - 1` in `ℝ`
    (equivalent to `E N_a(t) ≤ X / 𝒦_inf + 1`, `𝒦_inf > 0` at a sub-optimal arm); "the learner is in
    `𝒰_{-1/2}^any`" is a conjunct `alg ∈ uniformClassAnytime 𝔪 𝒜 (-1/2)`. A constant "depending only
    on" the parameters comes before the type of arms (decision 10).
28. **The raised level at a count, restricted index (Subsection `sec:pf-anytime-kl`).** The frozen
    index of `lem:normal-raised-kl` and the index of `lem:raised-crossing-kl` at the count `n` are
    `glrIndex 𝔪 a₁ a₂ (ℓ + ϑ log₊(ℓ / n)) n (S_n / n)` (the paper's `Λ^r_ℓ(n) = ℓ + ϑ log₊(ℓ / n)`);
    `Ī = max_{θ, λ ∈ 𝒜} I(θ, λ)` is the `sSup` of the image of `𝒜 × 𝒜` by
    `(θ, λ) ↦ (klDiv P_θ P_λ).toReal`; the other constants as in decision 19. The samples are
    measurable (the proofs use their natural filtration: Wald's identity, the strong Markov
    property, the mixture martingale of `lem:robbins`).
29. **`thm:hk-upper`.** Part (i) is three statements: the explicit bound at every `T ≥ 3` with
    `ℓ > 0` (`hk_upper_klucb`, no existential, `[Finite α]`), the constant `C₂ = C₂(ψ, 𝒜, κ)`
    (`hk_upper_klucb_const`, `C₂` before the arms, decision 10) and the class
    (`hk_klucb_uniformClass`: every family `π` with `IsIndexPolicy (π T) …` for `T ≥ 3` is in
    `uniformClass 𝔪 (Icc a₁ a₂) (-3/2)`, decision 15). `A_F`, `C_J`, `v₋`, `v₊`, `ρ̄` are written out
    as in `sum_failures` (decision 19). In part (ii), the absolute threshold `T₂` and the sequence
    `ε` come before the arms; the paper's "`ℓ_h + 1/2 + ε_T = log T - (3/2) log log T - log log log T
    - log (4 √π) + 1/2 + o(1)`" is, since `ε_T → 0`, the claim that
    `ℓ_h - (log T - (3/2) log log T - log log log T - log (4 √π))` tends to `0`, a conjunct of the
    statement.
30. **The normal cost of `MA-3` (`lem:ma3-normal`, `lem:2b-decomp`).** The counts `k(z)` and
    `k̃(w)` are the cardinals `Set.ncard` of their sets, which are finite (`Δ √s - β_s → ∞`); a
    sequence `(β_s)_{s ≥ 1}` is `β : ℕ → ℝ` with the hypotheses on `s ≥ 1`. The exit time `τ(w)` is
    the infimum in `ℕ∞` of the counts of a random walk with `𝒩(0, 1)` steps (decisions 20, 21), and
    `(w²/2)(E τ(w) - 1) ≤ Ψ(w)` an inequality in `ℝ≥0∞`. The cost function `Ψ` is written out by
    `let` with `ℓ_T = ma3Plateau cM y T` and `Λ_T(n) = ma3Level kM cM γ Y₀ y ϑ K T n`. The parameters
    satisfy the setting of Appendix `sec:pf-ma3` (`k_M > 0`, `c_M ≥ 0`, `γ ≥ 0`, `Y₀ ≥ 0`,
    `ϑ ∈ [0, 1]`, `e^y < 2 √π`), all kept as hypotheses; `K ≥ 2` and the horizon `T` are natural
    numbers. The horizon is `T ≥ 3` (in `lem:2b-decomp`, `T ≥ K` and `T ≥ 3`, that is
    `T ≥ max {3, K}`), as in version 2 of the paper; version 1 did not state it (erratum `E1`,
    resolved: no frozen statement changes), and the docstrings of `ma3_normal_cost` and
    `ma3_decomp`, frozen before version 2, still say that the paper does not. `ℓ_T`, `Λ_T` and
    `√(2 log log T)` contain `log log T`, undefined at `T = 1`, and `√(2 log log 2)` is not real,
    where Mathlib's junk values (`Real.log 0 = 0`, `√x = 0` for `x < 0`) would change the statement;
    `T ≥ 3` is the horizon of `thm:ma3`(i) and `lem:blocks`. The monotonicity of the two terms of
    `Ψ` that depend on `w` is `MonotoneOn … (Ioi 0)`; the first term is constant.
31. **The fall of the optimal index (`lem:ma3-tail`, `lem:2b-decomp`).** `D`, `D_p` and `D_b`
    depend only on the samples of an optimal arm, a random walk with `𝒩(0, 1)` steps: they are
    computed from a walk `S'_k = ∑_{i < k} ξ i` as in decision 21 (in `lem:2b-decomp`, a walk
    independent of the run, which carries their law, as in `decomposition`). `D` is the real
    supremum of its finite family over `k ∈ [1, T]`; `D_p` and `D_b` are suprema in `EReal` over the
    counts of their ranges (`⊥` for an empty range, the maximum of an empty family), so that
    (o) `D ≤ max {D_p, D_b}` is an inequality in `EReal`, stated almost surely as the paper does;
    `P(D_p > x)` is `ℙ {x < D_p}` in `ℝ≥0∞` and `E[(D_p)_+ ∧ z]` the integral of the real number
    `min (max D_p 0) z`. `lem:ma3-tail` takes `T ≥ 3`, as in version 2 of the paper (erratum `E1`,
    decision 30): the range of `lem:blocks`, which its part (ii) applies, and where `ℓ_T` is defined.
32. **`lem:mixture-set`.** The setting is that of `lem:mixture` (decision 23); "`S` Borel" is
    `MeasurableSet S`, `Λ_S = ∫_S du/u` is the set integral `∫ u in S, u⁻¹`, and (`eq:H`) is assumed
    for `u ∈ S` only. The conditions of part (i) of `lem:mixture` keep `log (u₁/u₀)`, as the paper
    says.
33. **A run with its randomization (`lem:stack-U`, `lem:stopping`).** These two lemmas speak of the
    variable `U` of `def:model`, which LML's `Algorithm` (a kernel at each round) does not carry.
    The statements take the paper's definition literally: `U : Ω → 𝒰` and maps `f t` on
    `𝒰 × Hist Unit α ℝ t`, measurable, `A t ω = f t (U ω, H_t ω)` at every `ω`, and the reward of
    the round `t` has the conditional law `ν_{f_t(U, H_t)}` given `(U, H_t)`: LML's `HasCondDistrib`
    with the kernel of the instance composed with `f t` (`Kernel.comap`). No new definition: `H_t`
    is LML's `history` with the trivial observation `noObs`. The stacks are LML's
    `rewardByCount A R k (s + 1)` (the paper's `X_{k,s+1}`) on the enlarged space
    `P.prod (streamMeasure ν)`, as in P007's `rewardByCount_stack`. "`A_{t+1}` is a measurable
    function of `U` and of the `X_{k,s}`, `s ≤ N_k(t)`" is a measurable `g` applied to `U` and to
    the array whose entries beyond the counts are replaced by `0`: `g` cannot read them.
34. **Counts as stopping times (`lem:stopping`).** `(𝓕_n)` is written by its generators
    (`MeasurableSpace.comap`), as in decision 23, and "the law of `(U, (X_{k',i})_{k' ≠ k})` does
    not depend on `θ_k`" by the explicit law `(P.map U) ⊗ ⨂_{k' ≠ k, i} P_{θ_{k'}}`, in which `θ_k`
    does not occur. This is what the paper's proof gives (`lem:stack-U`(i)), and it implies the
    equality of the laws for two values of `θ_k`.
35. **The segment of `thm:lower`.** `v₋ = vmin(𝒜₀)` and `v₊ = vmax(𝒜₀)` are the `sInf` and the
    `sSup` of the image of `[ϑ₀ - 4w₀, ϑ₀ + w₀]` by `iteratedDeriv 2 (cgf id 𝔪)`, given by equations
    `sInf … = vm`, `sSup … = vp`, so that they can be quantified before the family. The dependences
    `L_E(K; v₋, r, w₀)` and `L₂(c, C, K; v₋, r, w₀)` are the order of the quantifiers: the arms `α`,
    then `vm`, `vp`, `w₀` (`r = vp / vm`), then the threshold, then `𝔪`, `𝒜` and `ϑ₀`. The constants
    `c'_E(r)`, `c₁`, `C_LB` are written out by `let`. In part (iii) the arms `1` and `2` are any two
    distinct arms, chosen after the threshold `T₃`.
36. **The instances of the two stages (`lem:explosion`, `lem:ghosts`).** The arms `1` and `2` are
    two distinct arms `i₁`, `i₂`, and an instance is a function defined by cases (`i₁`, `i₂`, the
    ghosts at `ϑ₀ - 4w₀`). The quantities `X_T`, `δ'`, `n₁`, `n₂`, `n̄₃`, `c_X`, `ϖ`, `ℓ_r`, `R̄`,
    `K̄` are written by `let`; `ℓ_r` is the `sInf` of the set of admissible `y₀`, which is non-empty
    and closed. The events `E_x` of `lem:explosion` are measurable sets of trajectories of LML's
    canonical run: the paper's proofs use events on the counts only. In `lem:ghosts`, "the same law
    under all these instances" is the explicit law `⨂ P_{ϑ₀ - 4w₀}` of the ghost stacks on each
    instance (as in decision 34), and the last clause of (iv), a remark on the use of
    `lem:stopping`, is not a separate claim.
37. **Frozen indices (`lem:reduction`).** `I_k(n) = J k n (X_{k,1}, …, X_{k,n})` with `J k n`
    measurable on `Fin n → ℝ`. `IsIndexPolicy` is not used: the lemma is for any function of the
    samples, not only of their mean. The rule of the learner (forced pulls, then a maximal index,
    any tie rule) is a hypothesis on the run that holds almost surely. `τ_a(γ)` is an infimum in
    `ℕ∞` (decision 20) and `G_a(γ)` the cardinal `Set.encard`. The independence from `M_⋆` is stated
    for the pair of the two families, as the proof gives it.
38. **The terms `𝒩` and `ℰ` of `UCB-P` (`lem:2b-pn`, `lem:2b-pf`).** They are written on a random
    walk with `𝒩(0, 1)` steps (decision 21), with the level `ucbpLevel p κ c₀ T n`: the exit of the
    index below `θ⋆` is `S_n / n + b_n / √n < Δ`, and `D'` is a maximum over `Fin T`. `ℓ_C` and `b_C`
    are written by `let`. The bounds are in `ℝ≥0∞`, so that the first one asserts that `E τ` is
    finite. The paper's "so that `ℓ_C < log T`" is a consequence of the hypotheses and is not
    assumed.

## Back-translations

Read from the Lean alone, then compared with the paper's node. Common reading: `E[N_a(T)]` is the
expectation of LML's pull count of `a` in the rounds `0, …, T - 1` under the run of the learner on
the instance `expFamilyBandit 𝔪 θ` (the arm `k` draws from the tilt of `𝔪` by `θ_k`); `𝒦_inf` is
`(expFamilyKinf 𝔪 θ a).toReal`; "sub-optimal" is `θ a < ⨆ k, θ k`. The Gaussian statements fix
`𝔪 = 𝒩(0, 1)`, whose instance has the laws `𝒩(θ_k, 1)` and `𝒦_inf = Δ_a² / 2`.

**`klucb_upper`** (`thm:main`(i), upper bound, compact case). For a σ-finite non-zero `𝔪` not a.e.
constant and `a₁ < a₂` with `[a₁, a₂]` inside the interior of the natural parameters, there is a
real `C₂` such that for every finite type of arms with at least two elements there is `T₀` with:
for every `T ≥ T₀` and every learner whose policy, after every history, is concentrated on the arms
of largest restricted index (`klIndex` at the constant level `log T - (3/2) log log T`), every
`θ ∈ [a₁, a₂]^K` and every sub-optimal `a`, `E[N_a(T)] ≤ (log T - (3/2) log log T + C₂) / 𝒦_inf + 1`.
Differences: none of substance; `κ = 0` as the paper's part (i) says; the tie rule is free.

**`ucb2l_upper`** (`thm:main`(i), upper bound, `𝒜 = ℝ`). There is `C₂` such that for every `K ≥ 2`
there is `T₀` with: for `T ≥ T₀`, every learner concentrated on the arms of largest Gaussian index
with the two-level level `ucb2lLevel T` satisfies, for every `θ ∈ ℝ^K` and sub-optimal `a`,
`E[N_a(T)] ≤ (log T - (3/2) log log T + C₂) / 𝒦_inf + 1`. Differences: none of substance; the high
level is the paper's solution above the threshold (decision 9).

**`lower_bound`** (`thm:main`(i), lower bound). For `𝔪` as above and a parameter set `𝒜`, there
is `C₁` such that for every `K ≥ 2` there is `T₀` with: for every `T ≥ T₀`, every learner and every
`ε > 0`, some `θ ∈ 𝒜^K` and sub-optimal `a` have
`(log T - (3/2) log log T - log log log T - C₁ - ε) / 𝒦_inf + 1 ≤ E[N_a(T)]`. Differences: none.

**`uniformClass_nonempty`**, **`uniformClass_eq_empty`** (`thm:main`(i), "in particular"). For `𝔪`
as above, a parameter set `𝒜` and `K ≥ 2` arms, `uniformClass 𝔪 𝒜 (-3/2)` is not empty, and
`uniformClass 𝔪 𝒜 c = ∅` for every `c < -3/2`. Differences: none (`𝒰_c` is decision 5).

**`ucb2l_upper_third`** (`thm:main`(ii), upper bound). There is `ε : ℕ → ℝ` tending to `0` such
that for every `K ≥ 2` there is `T₀` with: for `T ≥ T₀`, every `UCB-2L` learner (as in
`ucb2l_upper`) satisfies, for every `θ ∈ ℝ^K` and sub-optimal `a`,
`E[N_a(T)] ≤ (log T - (3/2) log log T - log log log T - log (4 √π) + 1/2 + ε_T) / 𝒦_inf + 1`.
Differences: none; `ε` is chosen before `K`, as "depending on `T` only" says.

**`lower_bound_third`** (`thm:main`(ii), lower bound). For every `K ≥ 2` there is `T₀` with: for
`T ≥ T₀`, every learner and every `ε > 0`, some Gaussian `θ ∈ ℝ^K` and sub-optimal `a` have
`(log T - (3/2) log log T - log log log T - 31 - ε) / 𝒦_inf + 1 ≤ E[N_a(T)]`. Differences: none.

**`klucbR_upper_anytime`** (`thm:main`(iii), upper bound, compact case). For `𝔪`, `a₁ < a₂` as in
`klucb_upper`, there is `C₃` such that for every `K ≥ 2`, every learner concentrated on the arms of
largest restricted index at the raised level `raisedLevel (1/2) 0 1 1` (`β = 1/2`, `κ = 0`,
`ℓ_min = 1`, `ϑ = 1`, taken at the round and the count of the arm) satisfies, for every round
`t ≥ 3`, every `θ ∈ [a₁, a₂]^K` and sub-optimal `a`,
`E[N_a(t)] ≤ (log t - (1/2) log log t + C₃) / 𝒦_inf + 1`. Differences: none; no threshold, as in the
paper ("every round `t ≥ 3`"), and `C₃` before `K`.

**`ucbR_upper_anytime`** (`thm:main`(iii), upper bound, `𝒜 = ℝ`). The same with the Gaussian family,
`θ ∈ ℝ^K` and the Gaussian index at the raised level. Differences: none.

**`lower_bound_anytime`** (`thm:main`(iii), lower bound). For `𝔪`, `𝒜` as in `lower_bound`, `K ≥ 2`,
`c < -1/2` and `C ∈ ℝ`, there is `T₀` with: for `T ≥ T₀` and every learner there are a natural
`t` with `√T ≤ t ≤ T`, `θ ∈ 𝒜^K` and a sub-optimal `a` with
`(log t + c log log t + C) / 𝒦_inf + 1 < E[N_a(t)]`. Differences: none (strict inequality as in
the paper).

**`uniformClassAnytime_nonempty`**, **`uniformClassAnytime_eq_empty`** (`thm:main`(iii), "in
particular"). `uniformClassAnytime 𝔪 𝒜 (-1/2)` is not empty, and `uniformClassAnytime 𝔪 𝒜 c = ∅`
for `c < -1/2`. Differences: none.

**`lower_bound_anytime_third`** (`thm:main`(iv)). For every `K ≥ 2` there is `T₀` with: for
`T ≥ T₀`, every learner and every `ε > 0` there are `t` with `√T ≤ t ≤ T`, a Gaussian `θ ∈ ℝ^K` and
a sub-optimal `a` with `(log t - (1/2) log log t - log log log T - 32 - ε) / 𝒦_inf + 1 ≤ E[N_a(t)]`.
Differences: none; `t` is chosen after `ε`, the order of the paper's sentence.

**`ma3_minimax`** (`thm:ma3`(i)). For `K ≥ 2`, `T ≥ 3`, every learner concentrated on the arms of
largest Gaussian index with the level `ma3Level 16 (1/2) 1 3 0 1 K T` (a function of the count) and
every `θ ∈ ℝ^K`, the expected LML regret at `T` is at most `∑_a gap a + 51.1 √(K T)`. Differences:
`R_T` is LML's regret (`∑_a Δ_a E[N_a(T)]`, P007's `def:regret`); `51.1` is the paper's rounding up
of `C_HK ≤ 51.051` (proof of `thm:ma3`(i), Step 4), so the frozen bound is the paper's.

**`ma3_upper_third`** (`thm:ma3`(ii)). For `K ≥ 2` and `k_M > 0`, `c_M ≥ 0`, `γ ≥ 0`, `Y₀ ≥ 0`,
`ϑ ∈ [0, 1]`, `e^y < 2 √π`, there are `T₀` and `ε → 0` with: for `T ≥ T₀`, every `MA-3` learner with
these parameters satisfies, for every `θ ∈ ℝ^K` and sub-optimal `a`,
`E[N_a(T)] ≤ (log T - (3/2) log log T - log log log T - y + 5.2 + 31 k_M K e^{-c_M} + ε_T) / 𝒦_inf + 1`.
Differences: none.

**`ucbC_pointwise`** (`prop:fixed`(i)). For every finite type of at least two arms, `β ≥ 0`, `κ`,
and every family `π` such that, at every horizon `T ≥ 3`, `π T` is concentrated on the arms of
largest Gaussian index at the constant level `log T - β log log T - κ`: for every Gaussian instance
`θ ∈ ℝ^K` and sub-optimal `a`, (1) there is `ε : ℕ → ℝ` tending to `0` such that, for every large
`T`, `E[N_a(T)] ≤ (log T - β log log T + 1/2 - κ + ε_T) / 𝒦_inf + 1` under `π T`, and (2)
`SatisfiesPointwiseBound (gaussianReal 0 1) (-β) π θ a`: there are `C'` and `T' ≥ 3` with
`E[N_a(T)] ≤ (log T - β log log T + C') / 𝒦_inf + 1` for every `T ≥ T'`. Differences: the `o(1)` is
the sequence `ε`, chosen after `θ` and `a` (it depends on `θ`), the bound holding eventually; the
"hence" of the paper is the conjunct (2).

**`ucbC_not_uniform`** (`prop:fixed`(ii)). For every finite type of at least two arms: the class
`𝒰_c` of the Gaussian family with the parameter set `ℝ` is empty for every `c < -3/2`; and for every
`β > 3/2`, `κ` and every `UCB-C` family `π` (as above), `π ∉ 𝒰_c` for every `c < -3/2`.
Differences: none (the second conjunct, the paper's "hence", follows from the first).

**`ucbC_price`** (`prop:fixed`(iii)). For `β ≥ 0` and `κ` there is `T₀` such that for every `T ≥ T₀`
and every learner on the two arms `Bool` concentrated on the arms of largest Gaussian index at the
level `ℓ_C = log T - β log log T - κ`, on the Gaussian instance `θ_true = (2 ℓ_C)^{-1/2}`,
`θ_false = 0`, `e^κ (log T)^{β - 3/2} / (175 𝒦_inf(false)) + 1 ≤ E[N_false(T)]`. Differences: the
paper's arms `1, 2` are `true, false`; the threshold depends only on `(β, κ)`, as in the paper.

**`sc_lower_null`** (`thm:sc`(i)). For `𝔪` as in `lower_bound` and an open interval `𝒜'` (open,
order-connected, possibly unbounded) inside `Θ`: for every finite type of at least two arms, `C > 0`,
every family `π` with `E[N_a(T)] ≤ C log T / Δ_a²` at every instance of `(𝒜')^K`, every arm of
positive gap and every `T ≥ 2` (P007's `𝒮_C`), every `c < -5/2` and every arm `a`, the set of the
`θ ∈ (𝒜')^K` with `θ_a < θ⋆` at which `π` satisfies the pointwise bound with the coefficient `c` for
`a` has Lebesgue measure `0` in `ℝ^K` and is meagre in `ℝ^K`. Differences: "meagre in `(𝒜')^K`" is
meagre in `ℝ^K`, equivalent for a subset of the open set `(𝒜')^K` (decision 14); open intervals as
in decision 13.

**`sc_lower_null_anytime`** (`thm:sc`(ii)). The same for one anytime learner `alg` in P007's anytime
`𝒮_C(𝒜')`, the anytime pointwise bound (every round `t ≥ T'`) and every `c < -3/2`. Differences: as
for `sc_lower_null`.

**`sc_upper_pointwise`** (`thm:sc`(iii)). For every finite type of at least two arms, `M > 0` and
`C > 2`: if some family is in `𝒮_C((-M, M))` of the Gaussian family, then some family is in
`𝒮_C((-M, M))` and satisfies the pointwise bound with the coefficient `-5/2` at every
`θ ∈ (-M, M)^K` and every sub-optimal `a`. Differences: none.

**`ucbA_sc_upper_anytime`** (`thm:sc`(iv)). For `M > 0`, `κ` and `ℓ_min ≥ max {1, 1 - κ}` there is
`C_A > 0` such that for every finite type of at least two arms, every learner concentrated on the arms
of largest Gaussian index at the anytime level `anytimeLevel (3/2) κ ℓ_min t` (round `t`) is in the
anytime `𝒮_{C_A}((-M, M))` and satisfies the anytime pointwise bound with the coefficient `-3/2` at
every `θ ∈ (-M, M)^K` and every sub-optimal `a`. Differences: `C_A > 0` is stated, the class being
defined for positive constants; `C_A` is before `α`, as "depending only on `(M, κ, ℓ_min)`" says.

**`polyConstClass_eq_empty`** (`thm:price`(i)). For every finite type of at least two arms, `p ≥ 0`,
`c < -3/2 - p`, `B ≥ 0` and `T₀ ≥ 3`, no family `π` satisfies, for every `T ≥ T₀`, every Gaussian
`θ ∈ ℝ^K` and sub-optimal `a`, `E[N_a(T)] ≤ (log T + c log log T + B Δ_a^{-p}) / 𝒦_inf + 1`.
Differences: the contrapositive of the paper's implication (decision 15).

**`polyConstClassAnytime_eq_empty`** (`thm:price`(ii)). The same for one anytime learner at every
round `t ≥ T₀`, with `c < -1/2 - p`. Differences: as for `polyConstClass_eq_empty`.

**`ucbP_price_upper`** (`thm:price`(iii)). For `p ≥ 0`, `κ ≥ 2`, `0 < c₀ ≤ 1/500` there is `T₀ ≥ 3`
such that for every finite type of at least two arms, every family `π` with, at every `T ≥ 3`, `π T`
concentrated on the arms of largest Gaussian index at the level
`min {log T, log T - (3/2 + p) log log T - κ + c₀ log T / n}` (count `n`), is in
`polyConstClass T₀ (-3/2 - p) p B_F`, `B_F = e^κ (p / (2 e c₀))^{p/2} 2^{p/2} Γ(p + 2) 2^{p+2} / √(2π)`.
Differences: none; `0^0 = 1` gives the paper's convention at `p = 0`, and `T₀` comes before `α`
("depending only on `(p, κ, c₀)`").

**`scClass_empty_gaussian`** (`prop:sc-empty`, first sentence). For every finite type of at least
two arms, `C > 0`, `T₀ ≥ 2` and every family `π`, it is false that `E[N_k(T)] ≤ C log T / Δ_k²`
under `π T` for every `T ≥ T₀`, every Gaussian `θ ∈ ℝ^K` and every sub-optimal `k` (`Δ_k` LML's
gap). Differences: none.

**`scClass_empty_gaussian_class`** (`prop:sc-empty`, "in particular"). For every finite type of at
least two arms and `C > 0`, no family and no anytime learner is in P007's `𝒮_C` on the Gaussian
instances with parameters in `ℝ`. Differences: none.

**`counts_continuity_bound`** (`lem:continuity`, the bound). For `𝔪` as in `lower_bound`, every
finite type of at least two arms, every horizon `T`, learner `alg`, arm `k` and `θ, θ' ∈ Θ^K`,
`|E_θ[N_k(T)] - E_{θ'}[N_k(T)]| ≤ T √(T/2 · ∑_j KL(P_{θ_j}, P_{θ'_j}))`, the expectations under the
runs of `alg` on the two instances. Differences: none (`KL` in `ℝ` by `toReal`, finite here).

**`counts_continuous`** (`lem:continuity`, continuity). For `𝔪` as above, every finite type of at
least two arms, `T`, `alg` and `k`, the map `θ ↦ E_θ[N_k(T)]` from the subtype of the `θ ∈ Θ^K` to
`ℝ` is continuous. Differences: continuity on the subtype is `ContinuousOn` on `Θ^K` (decision 16).

**`counts_lipschitz_gaussian`** (`lem:continuity`, Gaussian family). For every finite type of at
least two arms, `T`, `alg`, `k`, every Gaussian `θ ∈ ℝ^K`, arm `j` and `x ∈ ℝ`, the expected counts
of `k` at `θ` and at `θ` with its `j`-th parameter replaced by `x` differ by at most
`T^{3/2}/2 · |θ_j - x|`. Differences: none.

**`glr_index_event`** (`lem:glr-index`(i); `lem:mills`, last sentence). For `𝔪` as in
`klucb_upper`, a compact `[a₁, a₂] ⊆ Θ` with `a₁ < a₂` and every real `x`, the function
`R(x; ·) = sup_{t ∈ [a₁, ·]} [(t - ·) x - ψ(t) + ψ(·)]` is continuous and monotone on `[a₁, a₂]`
and `0` at `a₁`; for `n ≥ 1`, `ℓ ↦ glrIndex 𝔪 a₁ a₂ ℓ n x` is monotone on `(0, ∞)`, and for `ℓ > 0`
the index lies in `[a₁, a₂]` and satisfies `n R(x; index) ≤ ℓ`, is not below `a₁`, and is below
`w ∈ (a₁, a₂]` if and only if `ℓ < n R(x; w)`. Differences: none of substance (decision 17);
"well defined" is "the supremum is attained".

**`glr_index_compare`** (`lem:glr-index`(ii)). For `λ ∈ [a₁, a₂]`: each term `f_x(t; λ)`,
`t ∈ [a₁, λ]`, is at most `R(x; λ)`; `x ↦ R(x; λ)` is antitone; `R(ψ'(t); λ) = KL(P_t, P_λ)` for
`t ∈ [a₁, λ]`; and `R(x; λ) = f_x(a₁; λ)` when `x ≤ ψ'(a₁)`. Differences: none.

**`glr_index_halfLine`** (`lem:glr-index`(iii)). For `ℓ > 0`, `n ≥ 1`, `w ∈ (a₁, a₂]` and
`s(t) = (ψ(w) - ψ(t) - ℓ/n) / (w - t)`: some `λ ∈ [a₁, w)` maximises `s` on `[a₁, w)`; every such
maximiser satisfies, for every real `S`, `ℓ < n R(S/n; w) ↔ S < n s(λ)`, and
`ψ(λ) = ψ(w) - (w - λ) s(λ) - ℓ/n`, `s(λ) < ψ'(w)`, `λ = a₁` if `KL(P_{a₁}, P_w) ≤ ℓ/n`, and
otherwise `a₁ < λ`, `s(λ) = ψ'(λ)` and `KL(P_λ, P_w) = ℓ/n`. Differences: every maximiser
(decision 18).

**`mills_identity`** (`lem:mills`(a)). For `a₁ < w < θ ≤ a₂`, `ℓ > 0`, `n ≥ 1`, a maximiser `λ`
of `s` with `z = s(λ)`, `X` i.i.d. of law `P_θ` on `(Ω, ℙ)` and `Y` i.i.d. of law `P_λ` on
`(Ω', ℙ')`, with `γ = θ - λ`, `D = n KL(P_w, P_θ) + n (θ - w)(ψ'(w) - z)` and
`Q = E'[e^{-γ (n z - S'_n)} 1{S'_n < n z}]`: `D ≥ 0`,
`ℙ(glrIndex … n (S_n / n) < w) = e^{-ℓ} e^{-D} Q`, and every `ω` with `S_n(ω) < n z` has
`ℓ + D < (λ - θ) S_n(ω) - n (ψ(λ) - ψ(θ))`. Differences: decision 17 (the second sequence `Y`, the
log-likelihood ratio written out); `D ≥ 0`, claimed in the paper's definition of `D_n`, is a
conjunct.

**`mills_bound`** (`lem:mills`(b)). In the same setting (without `X`),
`Q ≤ min {1, C_J / (γ √n)}` with `C_J = e/(e-1) (1/√(2π v₋) + 2 · 0.4748 ρ̄ (a₂ - a₁) / v₋^{3/2})`.
Differences: decision 19.

**`mills_gaussian_zone`** (`lem:mills`(c)). If moreover `ℓ/n < KL(P_{a₁}, P_w)`:
`Q ≤ C_J √(v₊/(2ℓ))` and `n KL(P_w, P_θ) + (θ - w) v₋ √(2ℓn/v₊) ≤ D`. Differences: decisions 18,
19.

**`mills_restricted_zone`** (`lem:mills`(d)). If `KL(P_{a₁}, P_w) ≤ ℓ/n`:
`(θ - w) ℓ / (w - a₁) ≤ D` and `θ - λ = (θ - w) + (w - a₁)`. Differences: decision 18.

**`sum_failures`** (`lem:sum-failures`). For `a₁ ≤ w < θ ≤ a₂`, `ℓ > 0` and `X` i.i.d. of law
`P_θ`: `KL(P_w, P_θ) ∑_{n ≥ 1} ℙ(glrIndex … n (S_n/n) < w) ≤ A_F e^{-ℓ} ℓ^{-3/2}` in `ℝ≥0∞`, with
`A_F = C_J [v₊^{5/2}/(2√2 v₋²) + 4√2 v₊/(e² √v₋)]`. Differences: decisions 19, 20.

**`blocks_kl_window`** (`lem:blocks-kl`(i)). For `λ ∈ [a₁, a₂]`, `X` i.i.d. of law `P_λ`, `ℓ > 0`,
`η > 0` and a real `N ≥ 1`: the probability that some natural `n` with `N ≤ n < (1 + η) N` has
`ℓ < n R(S_n/n; λ)` is at most `e^{-ℓ/(1+η)}`. Differences: `N` real (decision 17).

**`blocks_kl_horizon`** (`lem:blocks-kl`(ii)). For `T ≥ 3`: the probability that some
`1 ≤ n ≤ T` has `glrIndex … n (S_n/n) < λ` is at most `min {1, e ((ℓ + 1) log T + 1) e^{-ℓ}}`.
Differences: the counts start at `1`.

**`normal_kl_passage`** (`lem:normal-kl`(a)). For `θ_a < w` in `[a₁, a₂]`, `ℓ > 0`, `X` i.i.d. of
law `P_{θ_a}` and `τ` the first `n ≥ 1` with `glrIndex … n (S_n/n) < w` (`⊤` if none):
`KL(P_{θ_a}, P_w) (E τ - 1) ≤ ℓ + 2 v₊/v₋` in `ℝ≥0∞`. Differences: decision 20.

**`normal_kl_returns`** (`lem:normal-kl`(b)). With `G` the number of `n ≥ 1` with
`w ≤ glrIndex … n (S_n/n)`: `KL(P_{θ_a}, P_w) E G ≤ ℓ + 6 v₊/v₋` in `ℝ≥0∞`. Differences:
decision 20.

**`gauss_mixture_martingale`** (`lem:2a-gauss-mixture`). For measurable i.i.d. `𝒩(0, 1)` steps
`ξ`, `B_n = ∑_{i<n} ξ_i` and `ϱ > 0`, `M_n = √(ϱ/(n+ϱ)) exp(B_n²/(2(n+ϱ)))` is positive, equals
`1` at `n = 0`, is a martingale for the natural filtration of `B`, and
`ℙ(∃ n, e^y ≤ M_n) ≤ e^{-y}` for `y ≥ 0`. Differences: decision 17.

**`sum_exp_neg_sqrt`**, **`sum_rpow_exp_neg_sqrt`** (`lem:2a-sums`(a), (b)). For `y > 0`, the
series `∑_{k ≥ 1} e^{-y√k}` is summable with sum at most `e^{-y}(1 + 2(1+y)/y²)`; for `c > 0` and
`ζ ∈ [0, 1]`, `∑_{n ≥ 1} n^ζ e^{-c√n}` is summable with sum at most `2/c² + 2Γ(2ζ+2)/c^{2ζ+2}`.
Differences: decision 20.

**`sum_unimodal_le_integral`** (`lem:2a-sums`(c)). For `φ` non-negative, integrable and bounded
above on `(0, ∞)`, monotone on `(0, x*]` and antitone on `[x*, ∞) ∩ (0, ∞)` (`x*` real), and
`x : ℕ → ℝ` with
`0 < x 0` and gaps at least `h > 0`: `∑_j φ(x_j)` is summable and
`h ∑_j φ(x_j) ≤ ∫_{(0,∞)} φ + 2h sup_{(0,∞)} φ`. Differences: `φ` bounded above on `(0, ∞)` is
assumed (it follows from the other hypotheses when `x* > 0`; when `φ` is unbounded the paper's
right-hand side is `+∞` and its claim void, while Lean's `⨆` has a junk value); an infinite sequence (a finite one is continued with the gap
`h`, which adds non-negative terms). Superseded (SC1): read from the Lean, the right-hand side is
`∫_{(0,∞)} (φ + 2h sup φ)`, since the integral notation extends to the end of the expression; that
integrand is not integrable when `sup φ > 0`, so the Bochner integral is `0` and the statement is
false (`Incognita.P009.sum_unimodal_le_integral_false`).

**`sum_unimodal_le_integral_v2`** (`lem:2a-sums`(c), correction SC1). For `φ : ℝ → ℝ`
non-negative on `(0, ∞)`, integrable on `(0, ∞)`, with `φ((0, ∞))` bounded above, monotone on
`(0, x*]` and antitone on `[x*, ∞) ∩ (0, ∞)` for some real `x*`, for `h > 0` and `x : ℕ → ℝ` with
`0 < x 0` and `x j + h ≤ x (j + 1)` for every `j`: the series `∑_j φ(x j)` is summable and
`h ∑_j φ(x j) ≤ (∫_{(0,∞)} φ) + 2h · sup_{t > 0} φ(t)`. Differences with the paper's node: those of
`sum_unimodal_le_integral` (`φ` bounded above on `(0, ∞)` assumed, an infinite sequence, the
summability stated); the right-hand side is now the paper's, the integral of `φ` plus the constant.

**`mixture_lower`** (`lem:mixture`(i)). For the family `𝔪`, `ϑ ∈ Θ`, `0 < u₀ < u₁`,
`ε ∈ (0, 1]`, `ℓ̄ > 0`, `δ ∈ [0, u₀/ℓ̄]`, `W = [ϑ - (1+ε)u₁, ϑ + δ] ⊆ Θ`, `0 < v₋ ≤ ψ'' ≤ v₊` on
`W`, `n* = 4ℓ̄²/(v₋u₀²) ≥ 1`, measures `ℙ t` (`t ∈ W`) under which `X` is i.i.d. of law `P_t` and
independent of `U`, whose law does not depend on `t`, and a stopping time `τ` of `σ(U, X_1..X_n)`
with `KL(P_{ϑ-u}, P_ϑ) E_{ϑ-u}[τ] ≤ ℓ̄` for `u ∈ [u₀, u₁]`: if `ℓ̄ ≥ 1/q_ε` and
`log(u₁/u₀)√ℓ̄ ≤ e^{q_ε ℓ̄/2}`, then `ℙ(ϑ+δ)(τ ≤ n*) ≥ (c_E(r)/ϖ(n*)) log(u₁/u₀)√ℓ̄ e^{-ℓ̄}`, all
constants written out. Differences: decision 23; the conditions of (i) are premises of the
conclusion.

**`mixture_lower_localized`** (`lem:mixture`(ii)). The same setting with `ε = 1`
(`W = [ϑ - 2u₁, ϑ + δ]`): if `ℓ̄ ≥ max {24r, 20}`, `log(u₁/u₀)√ℓ̄ ≤ e^{ℓ̄/(8r)}` and
`2J(n*) ≤ e^{ℓ̄/(64r)}`, then `ℙ(ϑ+δ)(τ ≤ n*) ≥ c'_E(r) e^{-1.1ε_A - ε_B log ℓ̄} log(u₁/u₀)√ℓ̄
e^{-ℓ̄}`. Differences: decision 23.

**`mixture_constants_gaussian`** (`lem:mixture`, last sentence). `c_E(1) ≥ 2.5·10⁻⁵` and
`c'_E(1) ≥ 4.0·10⁻⁹`, the constants written out at `r = 1`. Differences: "`r = 1` for the Gaussian
family" is not stated (it is `ψ'' = 1`).

**`glr_window_maximal`** (`lem:maximal`). For `w₋ ≤ λ ≤ w₊` in `Θ`, `X` i.i.d. of law `P_λ`,
`N ≥ 1` and `y > 0`: the probability that some `n ∈ [N, 2N)` has `y ≤ 𝒢_n(λ)` is at most
`2e^{-y/2}`. Differences: decision 22.

**`glr_window_expected_max`** (`cor:maximal`). In the same setting, for real `n̄ ≥ 1`, the lower
integral of `max_{n ≤ n̄} 𝒢_n(λ)` is at most `2 log(2J(n̄)) + 2`, and
`exp(2(2 log(2J(n̄)) + 2)) = 16e⁴J(n̄)⁴`. Differences: decisions 20, 22.

**`robbins_mixture`** (`lem:robbins`(i)). For `[w₋, w₊] ⊆ Θ` with `w₋ < w₊`, `0 < v₋ ≤ ψ'' ≤ v₊`
on it, `λ` in it, measurable `X` i.i.d. of law `P_λ` and `n₁ > 0`: with
`M_n = ∫_{w₋}^{w₊} exp(n Λ_{x̄_n}(η; λ)) φ_{σ₁}(η - λ) dη`, `M_n > 0` and `E M_n ≤ 1` for `n ≥ 1`,
`(M_{k+1})_k` is a martingale for the natural filtration of `(S_{k+1})_k`, and for `n ≥ 1`, if
`Λ_{x̄_n}(·; λ)` has a maximiser over `[w₋, w₊]` in `(w₋, w₊)`, then
`M_n ≥ p₁ (1 + rn/n₁)^{-1/2} exp(𝒢_n(λ)(1 - n₁/n))`. Differences: decision 22; the paper's
"the maximiser lies in `(w₋, w₊)`" is the existence of an interior maximiser (it is unique).

**`robbins_expected_excess`** (`lem:robbins`(ii)). In the same setting, for `n₀ > 0` with
`n₀ ≥ 8/(v₋(w₊ - w₋)²)`, the lower integral of `sup_{n ≥ n₀} (𝒢_n(λ) - ½ log(n/n₀))₊` is at most
`6.16 + log(1 + 2r)`. Differences: decisions 20, 22.

**`crossing_drift`** (`lem:crossing`(i)). For i.i.d. `𝒩(0, 1)` steps, `b, γ > 0` and `m ≥ 1`: the
series `∑_{n ≥ 1} Φ̄(b + γ√n)` is summable, `ℙ(∃ n ∈ [1, m], S_n ≤ -γn - b√n)` is at most its sum,
and its sum is at most `Ψ₂(-b)/γ²`. Differences: decision 21.

**`crossing_sqrt`** (`lem:crossing`(ii)). For measurable i.i.d. `𝒩(0, 1)` steps, `b > 0` and
`m ≥ 1`: `ℙ(∃ n ∈ [1, m], S_n ≤ -b√n) ≤ p*(b, m)`. Differences: decision 21.

**`psi2_neg_le`** (`lem:crossing`(iii)). For `b > 0`, `Ψ₂(-b) ≤ φ(b)(2/b³ + 3/b⁵)`. Differences:
decision 21.

**`sum_normal_tail`** (`lem:crossing`(iv)). For `b, Δ > 0`, `∑_{s ≥ 1} Φ̄(√s Δ - b)` is summable
with sum at most `(b² + 1)/Δ²`. Differences: decision 21.

**`pstar_bound`** (`lem:3-pstar`). For `b ≥ 1` and natural `m ≥ 1`,
`p*(b, m) ≤ min {1, 4e^{1/2}((b² + 1) log m + 1) φ(b)/b}`. Differences: decision 21.

**`gauss_tail_shift`** (`lem:2b-gauss`(a)). For `b > 0` and `u ≥ 0`,
`Φ̄(b + u) ≤ (φ(b)/b) e^{-bu}`. Differences: decision 21.

**`gauss_tail_sums`** (`lem:2b-gauss`(b)). For `b > 0`: for every `ξ > 0`, `∑_{k ≥ 1} e^{-ξ√k}` is
summable with sum at most `e^{-ξ}(1 + 2(1+ξ)/ξ²)`; for every `x > 0` and natural `T ≥ 1`,
`∑_{k ≥ 1} Φ̄(b + x√k)` is summable and `Tx² ∑ ≤ (2Tφ(b)/b³) χ(bx)`, `χ` written out.
Differences: decision 21; `T` natural (the horizon).

**`pstar_bound_sharp`** (`lem:2b-gauss`(c)). For `b ≥ 1` and natural `m ≥ 1`,
`p*(b, m) ≤ 2√(2e)((b² + 1) log m + 1) φ(b)/b`. Differences: decision 21.

**`concave_boundary_crossing`** (`lem:blocks`). For `κ_M > 0`, natural `K ≥ 2`, `c_M ≥ 0`,
natural `T ≥ 3`, `ℓ > c_M`, i.i.d. `𝒩(0, 1)` variables and `x > 0`: with `Λ̃`, `B` and `s_p` written
out, `Tx² ℙ(∃ s ∈ ℕ, s > s_p, S'_s ≤ -B(s) - xs) ≤ 62κ_M K e^{-c_M}` in `ℝ≥0∞`. Differences:
decision 21.

**`gaussian_index_blocks`** (`lem:ma3-blocks`). For `X` i.i.d. of law `𝒩(θ₀, 1)`, `x > 0`, `G`
nonnegative and non-increasing on `[1, ∞)` and real `1 ≤ m ≤ M`: the probability that some natural
`n ∈ [m, M]` has `S_n/n + √(2G(n)/n) < θ₀ - x` is at most `exp(-(m/M)G(M) - mx²/2)`.
Differences: decision 21; `G : ℝ → ℝ`, its values below `1` do not enter.

**`raised_boundary_monotone`** (`lem:monotone`). For `0 < ϑ ≤ 1` and natural `n, s ≥ 1`, the map
`ℓ ↦ √(2(ℓ + ϑ log₊(ℓ/s))) √(n/s) - √(2(ℓ + ϑ log₊(ℓ/n)))` is antitone on `[ϑ, ∞)` if `n ≤ s` and
monotone there if `s < n`. Differences: decision 24 (`ϑ ≤ 1` is the standing range).

**`normal_raised`** (`lem:normal-raised`). For `0 < ϑ ≤ 1`, `ℓ > 0`, `Δ > 0`, the series
`∑_{s ≥ 1} Φ̄(√s Δ - √(2(ℓ + ϑ log₊(ℓ/s))))` is summable and `Δ²/2` times its sum is at most
`ℓ + 5.2`. Differences: decisions 20, 21, 24.

**`raised_crossing`** (`lem:raised-crossing`). For measurable i.i.d. `𝒩(0, 1)` steps,
`0 < ϑ ≤ 1`, `ℓ > 0`, `γ > 0`, with `b = √(2ℓ)`, `y = b²γ`, `υ = b²/(b² + 1)` and `M` the minimum
of `ℓ/(ϑ+1) + 2` and `4ℓ^{1-ϑ}/y² + 2^{ϑ+2} Γ(2ϑ+2) ℓ / y^{2ϑ+2}`:
`ℙ(∃ n ≥ 1, S_n ≤ -γn - √(2(ℓ + ϑ log₊(ℓ/n))) √n)` is at most
`φ(b)/b [M + (ℓ+1) e^{-y/√2} + 2 √e √(1 + 1/b²) (1 + 2(b²+1) log(1 + 1/(υy))) e^{-υy}]`.
Differences: decisions 21, 24.

**`decomposition`** (`lem:decomposition`, the bound). For a finite type of at least two arms,
measurable i.i.d. `𝒩(0, 1)` steps `ξ` (walk `S`), a level `ℓ(t, n) > 0` (`t, n ≥ 1`), `T ≥ 2`, the
two inequalities (`eq:3-D`) on `G = √(2ℓ)`, every learner concentrated on the arms of largest
Gaussian index with the level `ℓ`, every `θ` and sub-optimal `a`: with `Δ = θ⋆ - θ_a`,
`c_s = √s Δ - G(T, s)`, `g_s(z) = Δ - (z + G(s, s))/√s`, `g'_s(z) = Δ - (z + G(T, s))/√s`,
`q_s(γ) = ℙ(∃ 1 ≤ n ≤ s, S_n ≤ -γn - G(s, n)√n)` and `r(γ) = ℙ(∃ 1 ≤ n ≤ T-1, S_n ≤ -γn - G(T, n)√n)`,
`ofReal(E N_a(T) - 1) ≤ ∑_{s=1}^{T-1} (ofReal Φ̄(c_s) + ∫⁻ 1{z < c_s} (q_s(g_s(z)) + r(g'_s(z))) d𝒩(0,1)(z))`.
Differences: decisions 24, 25.

**`decomposition_margins`** (`lem:decomposition`, "Moreover"). (1) For every level `ℓ`, real `Δ`,
`z`, natural `T` and `1 ≤ s ≤ T - 1` with `z < √s Δ - √(2ℓ(T, s))`:
`0 < Δ - (z + √(2ℓ(T, s)))/√s`, and if `√(2ℓ(s, s)) ≤ √(2ℓ(T, s))` then
`Δ - (z + √(2ℓ(T, s)))/√s ≤ Δ - (z + √(2ℓ(s, s)))/√s`. (2) For every level `ℓ(t)` positive and
non-decreasing on `t ≥ 1` and every `T ≥ 2`, the boundary `G(t, n) = √(2ℓ(t))` satisfies both
inequalities (`eq:3-D`) and `G(s, s) ≤ G(T, s)` for `1 ≤ s ≤ T - 1`. Differences: decision 25 (the
facts are deterministic; `z` is a value of `Z`).

**`decomp_raised`** (`lem:decomp-raised`). For `0 < ϑ ≤ 1`, `κ`, `0 < ℓ_min` with `ϑ ≤ ℓ_min`, in
the setting of `decomposition` (walk, `T ≥ 2`, `θ`, sub-optimal `a`) and every learner concentrated
on the arms of largest Gaussian index with the level `raisedLevel (1/2) κ ℓ_min ϑ`, with
`G(t, n) = √(2 raisedLevel … t n)`: the two inequalities (`eq:3-D`) and `G(s, s) ≤ G(T, s)` for
`1 ≤ s ≤ T - 1`; for such `s` and every `z < c_s`, `0 < g'_s(z) ≤ g_s(z)`; and the bound of
`decomposition` with this `G`. Differences: decisions 24, 25; the ranges of `ϑ`, `κ`, `ℓ_min` are
those of Algorithm `alg:ucbr`.

**`ucba_upper`** (`prop:ucba`(i)). For a finite type of at least two arms, a level `ℓ(t)` positive
and non-decreasing on `t ≥ 1`, every learner concentrated on the arms of largest Gaussian index
with the level `ℓ(t)`, every Gaussian `θ`, sub-optimal `a` and `T ≥ 2`:
`𝒦_inf (E N_a(T) - 1) ≤ ℓ(T) + 1/2 + Γ(T)`, `Γ(T)` written out as in (`eq:3-Gamma`).
Differences: decisions 24, 26, 27.

**`ucba_upper_anytime`** (`prop:ucba`(ii)). For `0 ≤ β < 1/2`, `κ` and `ℓ_min > 0`, with
`ℓ = anytimeLevel β κ ℓ_min` and `Γ` of (`eq:3-Gamma`) for it: `ℓ` is monotone, `Γ` is bounded above
on `T ≥ 3`, and for every finite type of at least two arms and every learner concentrated on the
arms of largest Gaussian index with the level `ℓ(t)`: for every Gaussian `θ`, sub-optimal `a` and
`t ≥ 3`, `𝒦_inf (E N_a(t) - 1) ≤ log t - β log log t + max {ℓ_min, -κ} + 1/2 + sup_{T ≥ 3} Γ(T)`,
and the learner is in `uniformClassAnytime (gaussianReal 0 1) univ (-β)`. Differences: decisions
26, 27.

**`anytime_upper_ucbR`** (`thm:anytime-upper`(i)). For `0 < ϑ ≤ 1`, `κ ≥ 0` and
`ℓ_min ∈ [ϑ, 2]` there is `C_R` such that for every finite type of at least two arms, every learner
concentrated on the arms of largest Gaussian index with the level `raisedLevel (1/2) κ ℓ_min ϑ`
satisfies `𝒦_inf (E N_a(t) - 1) ≤ log t - (1/2) log log t + C_R` for every Gaussian `θ`, sub-optimal
`a` and `t ≥ 3`, and is in `uniformClassAnytime (gaussianReal 0 1) univ (-1/2)`. Differences:
decisions 24, 27; `C_R` before the arms.

**`anytime_upper_klucbR`** (`thm:anytime-upper`(ii)). For `𝔪` as in `klucb_upper`, `a₁ < a₂` with
`[a₁, a₂] ⊆ Θ`, `0 < ϑ ≤ 1`, `κ` and `ℓ_min > 0` there is `C_R` such that for every finite type of
at least two arms, every learner concentrated on the arms of largest restricted index with the level
`raisedLevel (1/2) κ ℓ_min ϑ` satisfies `𝒦_inf (E N_a(t) - 1) ≤ log t - (1/2) log log t + C_R` for
every `θ ∈ [a₁, a₂]^K`, sub-optimal `a` and `t ≥ 3`, and is in
`uniformClassAnytime 𝔪 (Icc a₁ a₂) (-1/2)`. Differences: decisions 1, 27; `C_R` before the arms.

**`normal_raised_kl`** (`lem:normal-raised-kl`). For `𝔪` and `[a₁, a₂]` as above, `0 < ϑ ≤ 1`,
`θ_a < w` in `[a₁, a₂]`, `ℓ ≥ 4 Ī` (`Ī` the largest divergence of two laws of `[a₁, a₂]`) and
measurable i.i.d. `X` of law `P_{θ_a}`: with `G` the number of `n ≥ 1` with
`w ≤ glrIndex … (ℓ + ϑ log₊(ℓ/n)) n (S_n/n)`, `KL(P_{θ_a}, P_w) E G ≤ ℓ + ϑ log₊(e Ī) + 6.82 v₊/v₋`
in `ℝ≥0∞`. Differences: decisions 19, 20, 28.

**`raised_crossing_kl`** (`lem:raised-crossing-kl`). For `𝔪` and `[a₁, a₂]` as above,
`0 < ϑ ≤ 1`, `θ⋆ ∈ [a₁, a₂]`, `g > 0` with `w = θ⋆ - g > a₁`, `ℓ ≥ 1` and measurable i.i.d. `X` of
law `P_{θ⋆}`: `KL(P_w, P_{θ⋆}) ℙ(∃ n ≥ 1, glrIndex … (ℓ + ϑ log₊(ℓ/n)) n (S_n/n) < w)` is at most
`e^{-ℓ} ℓ^{-3/2} [C_a (min {2x², 2Γ(2ϑ+2) x^{-2ϑ}} + 2ℓ^{-ϑ} + 2x² e^{-x}) + C_b x² (1 + log₊(1/x)) e^{-x}
+ C_c ℓ^{-1/2} y² e^{-y}]`, with `x`, `y`, `C_a`, `C_b`, `C_c`, `C_J`, `m_𝒜` written out as in the
paper. Differences: decisions 19, 28.

**`hk_upper_klucb`** (`thm:hk-upper`(i), the bound). For `𝔪` σ-finite, non-zero, not a.e.
constant, `a₁ < a₂` with `[a₁, a₂] ⊆ Θ`, a finite type of at least two arms, `κ ∈ ℝ` and a natural
`T ≥ 3` with `ℓ = log T - (3/2) log log T - κ > 0`: every learner concentrated on the arms of largest
restricted index at the constant level `ℓ` satisfies, for every `θ ∈ [a₁, a₂]^K` (Markov instance)
and every sub-optimal `a`, `𝒦_inf (E N_a(T) - 1) ≤ ℓ + 2r + 4r (ℓ + 2r) p̄_T + 4r A_F e^κ
(log T / ℓ)^{3/2}`, with `r = v₊/v₋`, `p̄_T = min {1, e ((ℓ + 1) log T + 1) e^{-ℓ}}` and `A_F` written
out as in `sum_failures`. Differences: none (decisions 19, 27, 29).

**`hk_upper_klucb_const`** (`thm:hk-upper`(i), "Hence"). For `𝔪`, `a₁ < a₂` as above and `κ ∈ ℝ`
there is `C₂` such that for every finite type of at least two arms, every `T ≥ 3` with `ℓ > 0`,
every learner as above, every `θ ∈ [a₁, a₂]^K` and sub-optimal `a`,
`𝒦_inf (E N_a(T) - 1) ≤ log T - (3/2) log log T + C₂`. Differences: none; `C₂` before the arms.

**`hk_klucb_uniformClass`** (`thm:hk-upper`(i), the class). For `𝔪`, `a₁ < a₂` as above, a finite
type of at least two arms and `κ ∈ ℝ`, every family `π` whose member `π T`, for `T ≥ 3`, is
concentrated on the arms of largest restricted index at the level `log T - (3/2) log log T - κ` is
in `uniformClass 𝔪 (Icc a₁ a₂) (-3/2)`. Differences: none (decisions 5, 15).

**`hk_upper_ucb2l`** (`thm:hk-upper`(ii)). There are a natural `T₂` and `ε : ℕ → ℝ` with `ε → 0`
such that `ucb2lHighLevel T - (log T - (3/2) log log T - log log log T - log (4 √π)) → 0`, and, for
every finite type of at least two arms and every `T ≥ max {T₂, K}`, every learner concentrated on
the arms of largest Gaussian index at the level `ucb2lLevel T` satisfies, for every Gaussian `θ` and
sub-optimal `a`, `𝒦_inf (E N_a(T) - 1) ≤ ucb2lHighLevel T + 1/2 + ε_T`. Differences: the `o(1)` of
the paper's last equality is written as the convergence of the difference (decision 29).

**`mixture_lower_set`** (`lem:mixture-set`). With every hypothesis of `mixture_lower` except
(`eq:H`), and a measurable `S ⊆ [u₀, u₁]` with `Λ_S = ∫_S u⁻¹ du > 0` such that
`I(ϑ - u, ϑ) E_{ϑ-u}[τ] ≤ ℓ̄` (in `ℝ≥0∞`) for every `u ∈ S`: if `ℓ̄ ≥ 1/q_ε` and
`log (u₁/u₀) √ℓ̄ ≤ e^{q_ε ℓ̄/2}`, then `ℙ_{ϑ+δ}(τ ≤ n*) ≥ (c_E(r)/ϖ(n*)) Λ_S √ℓ̄ e^{-ℓ̄}`. Differences:
those of `mixture_lower` (decisions 20, 23, 32).

**`constant_level_remainder`** (`lem:3-unif`). For a finite type of at least two arms, `ℓ > 0` and
`T ≥ 2`, every learner concentrated on the arms of largest Gaussian index at the constant level `ℓ`
satisfies, for every Gaussian `θ` and sub-optimal `a`,
`𝒦_inf (E N_a(T) - 1) ≤ ℓ + 1/2 + 4T Ψ₂(-b) + 4 (b² + 1) p*(b, T - 1)`, `b = √(2ℓ)`, with `Ψ₂(-·)`
and `p*` written out as in `ucba_upper`. Differences: the learner follows the index at every round,
not only up to `T` (decision 11); none of substance.

**`ucba_pointwise_remainder`** (`lem:3-pointwise`). For a finite type of at least two arms, a level
`ℓ(t)` positive and non-decreasing on `t ≥ 1`, every learner concentrated on the arms of largest
Gaussian index at the level `ℓ(t)`, every Gaussian `θ`, sub-optimal `a` (`Δ = θ⋆ - θ_a`) and `T ≥ 2`:
`𝒦_inf (E N_a(T) - 1) ≤ ℓ(T) + 1/2 + R_T(Δ)`, `R_T(Δ)` the paper's sum over `1 ≤ s ≤ T - 1` and
final terms, with `h₁(x) = 1 + 4/x + 8/x²`, `b_t = √(2 ℓ(t))`, `Φ̄` and `p*` written out. Differences:
none (decisions 21, 24).

**`normal_cost_level`** (`lem:ma3-normal`(i)). For `β` positive and non-increasing on `s ≥ 1` and
`Δ > 0`, with `α(s) = Δ √s - β_s` and `k(z)` the number of `s ≥ 1` with `α(s) < z`: the series
`∑_{s ≥ 1} Φ̄(α(s))` is summable, `(Δ²/2) ∑ Φ̄(α(s)) ≤ 1/2 + (1/2) ∫ β_{max {k(z), 1}}² d𝒩(0, 1)(z)`,
and for every `z₀ ≥ 0` it is at most `1/2 + (1/2) β_{max {k(-z₀), 1}}² + (1/2) β₁² Φ̄(z₀)`.
Differences: the summability is added (decision 20).

**`ma3_normal_cost`** (`lem:ma3-normal`(ii)). For the parameters of `MA-3` in the appendix's
setting, natural `K ≥ 2`, `T ≥ 3` and a walk `S_n` with i.i.d. `𝒩(0, 1)` steps, with
`b_n = √(2 Λ_T(n))`, `τ(w)` the first `n ≥ 1` with `S_n/n + b_n/√n < w` (`⊤` if none), `k̃(w)` and
`Ψ(w)` as in the paper: for every `w > 0`, `(w²/2)(E τ(w) - 1) ≤ Ψ(w)` in `ℝ≥0∞`, and the second and
third terms of `Ψ` are non-decreasing on `(0, ∞)`. Differences: decision 30 (the first term is
constant; `K ≥ 2` the paper's convention). The horizon `T ≥ 3` is that of version 2 of the paper
(erratum `E1`).

**`ma3_fall_split`** (`lem:ma3-tail`(o)). For the parameters of `MA-3`, natural `K ≥ 2`, `T ≥ 3` and
a walk `S'_k` with i.i.d. `𝒩(0, 1)` steps: almost surely,
`max_{1 ≤ k ≤ T} (-S'_k/k - b_k/√k) ≤ max {D_p, D_b}`, the suprema in `EReal` of
`-S'_k/k - √(2 Λ̲(k)/k)` over `1 ≤ k ≤ n_p` and over `n_p < k ≤ T`. Differences: decision 31.

**`ma3_fall_plateau`** (`lem:ma3-tail`(i)). In the same setting, for `x, z > 0`,
`T x² ℙ(D_p > x) ≤ 2 F χ(b x)` (in `ℝ≥0∞`) and `E[min (max D_p 0) z] ≤ z n_p φ(b)/b`, with
`b = √(2 ℓ_T)`, `F = T φ(b)/b³`, `χ(u) = (u²/2 + u + 1) e^{-u}`. Differences: decision 31.

**`ma3_fall_branch`** (`lem:ma3-tail`(ii)). In the same setting, for `x, z > 0`,
`T x² ℙ(D_b > x) ≤ 62 k_M K e^{-c_M}` and `E[min (max D_b 0) z] ≤ 2 √(62 k_M K e^{-c_M} / T)`.
Differences: decision 31.

**`ma3_decomp`** (`lem:2b-decomp`). For a finite type of `K ≥ 2` arms, the parameters of `MA-3`,
`T ≥ K` and `T ≥ 3`, every learner concentrated on the arms of largest Gaussian index at the level of `MA-3`,
every Gaussian `θ`, sub-optimal `a` (`Δ = θ⋆ - θ_a`), `η ∈ (0, 1)` and an auxiliary walk with
i.i.d. `𝒩(0, 1)` steps defining `D`:
`𝒦_inf (E N_a(T) - 1) ≤ Ψ(Δ) (1 + (2/η³) E[min (max D 0) Δ] / Δ) + (Δ²/2) T ℙ(D > (1 - η) Δ)`.
Differences: `D` on an auxiliary walk (decision 31). The two hypotheses on `T` are the
`T ≥ max {3, K}` of version 2 of the paper (decision 30, erratum `E1`).

**`stacks_indep_randomization`** (`lem:stack-U`). For a σ-finite non-zero `𝔪` not carried by a
point, a finite type of at least two arms, `θ` with values in `Θ`, a probability space with a
measurable `U`, measurable maps `f_t`, actions `A_t = f_t(U, H_t)` and measurable rewards `R_t` of
conditional law `P_{θ_{A_t}}` given `(U, H_t)`: on the product with an independent array of rewards,
the array `(X_{k,s+1})_{k,s}` of the rewards by count is independent of `U` and has the law
`⨂ P_{θ_k}`; and for every `t` there is a measurable `g` with
`A_t = g(U, (X_{k,s+1} 1{s < N_k(t)})_{k,s})` everywhere. Differences: decision 33.

**`counts_stopping_time`** (`lem:stopping`). In the same setting, for an arm `k` and `T : ℕ`: for
every `n`, the event `{N_k(T) ≤ n}` belongs to the σ-algebra of `U`, the stacks of the other arms
and the first `n` rewards of `k`; `N_k(T) ≤ T`; and `(U, stacks of the other arms)` has the law
`(law of U) ⊗ ⨂_{j ≠ k, s} P_{θ_j}`. Differences: decisions 33, 34.

**`lower_segment`** (`thm:lower`(i), the bound). For a finite type of at least two arms and reals
`v₋`, `v₊`, `w₀ > 0`, there is `L_E` such that for every family, parameter set `𝒜` and `ϑ₀` with
`[ϑ₀ - 4w₀, ϑ₀ + w₀] ⊆ 𝒜` on which `ψ''` has the infimum `v₋` and the supremum `v₊`, every natural
`T` with `log T ≥ L_E`, every learner and every `ε > 0`, some `θ` with values in the segment and
some sub-optimal `a` have
`𝒦_a (E N_a(T) - 1) ≥ log T - (3/2) log log T - log log log T - log (8/c₁) - ε`. Differences:
decisions 12, 35.

**`lower_constant_gaussian`** (`thm:lower`(i), last sentence). At `v₋ = v₊ = w₀ = 1`,
`log (8/c₁) ≤ 31` (the value is about `30.42`). Differences: the constants are written out.

**`lower_segment_anytime`** (`thm:lower`(ii)). For the arms, `c < -1/2`, `C`, `v₋`, `v₊`, `w₀ > 0`,
there is `L₂` such that, for every family and segment as above, every natural `T` with
`log T ≥ L₂` and every learner, it is false that `𝒦_a (E N_a(t) - 1) ≤ log t + c log log t + C` for
all natural `t ∈ [√T, T]`, all `θ` with values in the segment and all sub-optimal `a`. Differences:
decision 35.

**`lower_segment_anytime_third`** (`thm:lower`(iii)). For the arms there is `T₃` such that, for all
distinct `i₁`, `i₂`, `T ≥ T₃`, learners and `ε > 0`, some natural `t ∈ [√T, T]`, Gaussian `θ` with
`|θ_{i₁} - θ_{i₂}| ≤ 1` and sub-optimal `a` have
`𝒦_a (E N_a(t) - 1) - log t + (1/2) log log t ≥ - log log log T - 32 - ε`. Differences: decisions
12, 35.

**`explosion`** (`lem:explosion`). For a family and a segment as in `thm:lower`, distinct arms `i₁`,
`i₂`, `T ≥ 3`, a learner, `λ̃ ≤ log T - 1`, and sets `E x` of trajectories: if `ℓ_r ≤ log T / 2`,
`n₁ ≥ 1`, `n₂ + 1 ≤ T / 2` and, for `x ∈ X_T`, `E x` is measurable,
`I(ϑ₀ - x, ϑ₀) ∫_{(E x)ᶜ} N_{i₂}(T) ≤ λ̃` and `I(ϑ₀ - x, ϑ₀) n̄₃ P(E x) ≤ 1` on `ν_x`, then on `ν'`
the cost `I(ϑ₀, ϑ₀ + δ') E N_{i₁}(T)` is at least
`(c_X / ϖ(n₂)) (log T)^{-7/2} min {T e^{-λ̃-1}, √T} - I(ϑ₀, ϑ₀ + δ') E ∑_{j ≠ i₁, i₂} N_j(T)`.
Differences: decision 36.

**`ghosts`** (`lem:ghosts`). For a family and a segment as in `thm:lower`, at least three arms, two
distinct ones `i₁`, `i₂`, `T ≥ 3`, a learner and `t ≤ T`: on each instance `ν_x`, `ν_{x,u}`, `ν'`,
an arm with the largest parameter is `i₁` or `i₂`, `θ⋆` is in `[ϑ₀ - w₀/(2e log T), ϑ₀ + δ']`, the
other arms have `𝒦_j ≥ 9 v₋ w₀² / 2`, their expected total count at `t` is at most `R̄` if each has
`𝒦_j (E N_j(t) - 1) ≤ log T`, and their stacks have the law `⨂ P_{ϑ₀ - 4w₀}`; the two bounds of
(iii) hold; and `N_{i₁}(t) + N_{i₂}(t) = t - ∑_{j ≠ i₁, i₂} N_j(t)` on every trajectory.
Differences: decision 36.

**`frozen_index_reduction`** (`lem:reduction`). For an instance `θ` with values in `Θ`, `T ≥ K`, a
run, measurable `J k n`, `s` with `θ_s = θ⋆` and `a ≠ s`: if almost surely the arm of each round
`t < K` is new and the arm of each round `K ≤ t < T` has the largest index
`J k N_k(t) (X_{k,1}, …)`, then almost surely `N_a(T) ≤ min {T, τ_a(M)}`, `M` the minimum of the
index of `s` over the counts `1, …, T`; `γ ↦ τ_a(γ)` is non-increasing everywhere; and
`((τ_a(γ))_γ, (G_a(γ))_γ)` is independent of `M`. Differences: decision 37.

**`ucbP_normal_term`** (`lem:2b-pn`). For `p ≥ 0`, `κ ≥ 2`, `0 < c₀ ≤ 1/500`, `T ≥ 3`, a walk with
i.i.d. `𝒩(0, 1)` steps and the conditions of the paper on `ℓ_C`, `b_C` and `log T`: for every
`Δ > 0`, `(Δ²/2)(E τ - 1) ≤ ℓ_C + 1` in `ℝ≥0∞`, `τ` the first `n ≥ 1` with `S_n/n + b_n/√n < Δ`.
Differences: decision 38.

**`ucbP_failure_term`** (`lem:2b-pf`). For `p ≥ 0`, `κ ≥ 2`, `c₀ > 0`, `T ≥ 3`, such a walk,
`ℓ_C ≥ log T / 2` and `c₀ log T / (log T - ℓ_C) ≥ 2`: for every `Δ > 0`,
`(Δ²/2) T ℙ(D' > Δ/2) ≤ 4 / (√(2π) b_C³) + B_F Δ^{-p}` in `ℝ≥0∞`, `D'` the maximum over
`1 ≤ k ≤ T` of `-S_k/k - b_k/√k`. Differences: decision 38.

## Open problems

None found while stating the definitions.
