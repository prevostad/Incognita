# Blueprint of P009-regret-beyond-log

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The definitions of the model and of the classes are in
`Incognita/StochasticBandits/ExpFamilyClasses.lean`, the index learners of Section 3 in
`Incognita/StochasticBandits/SecondOrderIndices.lean`. The frozen statements of `thm:main`, `thm:ma3`
and of Section 5 (`prop:fixed`, `thm:sc`, `thm:price`, with `prop:sc-empty` and `lem:continuity`)
and the tools of the known-horizon upper bounds (Appendix `sec:pf-hk`: `lem:glr-index`, `lem:mills`,
`lem:sum-failures`, `lem:blocks-kl`, `lem:normal-kl`, `lem:2a-gauss-mixture`, `lem:2a-sums`) are in
`Statements/P009/`, their witnesses in `Incognita/P009/Witnesses.lean`; the other results
come in the next statements pull requests (Size rule of `formalize-statements`), and their rows say
"(next statements pull request)" until then.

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
| thm:ma3 | frozen | Incognita.Statements.P009.ma3_minimax (part (i)), Incognita.Statements.P009.ma3_upper_third (part (ii)) | proofs: the same names under `Incognita.P009` |
| prop:fixed | frozen | Incognita.Statements.P009.ucbC_pointwise (part (i)), Incognita.Statements.P009.ucbC_not_uniform (part (ii)), Incognita.Statements.P009.ucbC_price (part (iii)) | proofs: the same names under `Incognita.P009` |
| thm:sc | frozen | Incognita.Statements.P009.sc_lower_null (part (i)), Incognita.Statements.P009.sc_lower_null_anytime (part (ii)), Incognita.Statements.P009.sc_upper_pointwise (part (iii)), Incognita.Statements.P009.ucbA_sc_upper_anytime (part (iv)) | proofs: the same names under `Incognita.P009`; decisions 13, 14 |
| thm:price | frozen | Incognita.Statements.P009.polyConstClass_eq_empty (part (i)), Incognita.Statements.P009.polyConstClassAnytime_eq_empty (part (ii)), Incognita.Statements.P009.ucbP_price_upper (part (iii)) | proofs: the same names under `Incognita.P009`; decision 15 |
| lem:stack-U | frozen | (next statements pull request) | |
| lem:stopping | frozen | (next statements pull request) | |
| lem:mixture | frozen | (next statements pull request) | |
| lem:maximal | frozen | (next statements pull request) | |
| cor:maximal | frozen | (next statements pull request) | |
| lem:robbins | frozen | (next statements pull request) | |
| thm:lower | frozen | (next statements pull request) | |
| lem:explosion | frozen | (next statements pull request) | |
| lem:ghosts | frozen | (next statements pull request) | |
| thm:hk-upper | frozen | (next statements pull request) | |
| lem:reduction | frozen | (next statements pull request) | |
| lem:glr-index | frozen | Incognita.Statements.P009.glr_index_event (i), Incognita.Statements.P009.glr_index_compare (ii), Incognita.Statements.P009.glr_index_halfLine (iii) | proofs: the same names under `Incognita.P009`, from the lemmas of `Incognita/P009/GlrIndex.lean` below; decisions 17, 18 |
| lem:glr-index | proved | Incognita.P009.glrIndex_lt_iff | (i), in `Incognita/P009/GlrIndex.lean`: (`eq:2a-event`) for `ℓ ≥ 0`, any `n`; with `Incognita.P009.glrSup_mono` (monotonicity of `R(x; ·)` by the convexity of `ψ`, LMLExplore's `convexOn_cgf`), `glrSup_left` (`R(x; a₁) = 0`), `glrIndex_mem_Icc` (`U ∈ 𝒜`, so `{U < a₁} = ∅`), `glrIndex_mono_level` (`ℓ ↦ U` non-decreasing). The continuity of `R(x; ·)` is not proved: the proof of (`eq:2a-event`) uses only its lower semicontinuity at `w`, from the continuity of `ψ` at `w` for a fixed `t < w` |
| lem:glr-index | proved | Incognita.P009.glrSup_deriv_cgf_eq_klDiv | (ii), in `Incognita/P009/GlrIndex.lean`: `R(ψ'(t); λ) = KL(P_t, P_λ)` (Bregman form `glrSup_deriv_cgf`); `le_glrSup`, `antitone_glrSup`, `glrSup_of_le_deriv` are the other three claims |
| lem:glr-index | proved | Incognita.P009.exists_glr_halfLine | (iii), in `Incognita/P009/GlrIndex.lean`: `λ*` and `z` are existential (no new definition); the event by `lt_glrSup_iff_of_isMax`, for any maximiser of `s_n`; the maximiser comes from tangent lines of `ψ` (and, in the Gaussian zone, the intermediate value theorem for `t ↦ I(t, w)`) instead of the paper's computation of `s_n'`; the uniqueness of the maximiser is not stated |
| lem:mills | frozen | Incognita.Statements.P009.mills_identity (a), Incognita.Statements.P009.mills_bound (b), Incognita.Statements.P009.mills_gaussian_zone (c), Incognita.Statements.P009.mills_restricted_zone (d); the last sentence ("for `w = a₁` the event is empty") is part of Incognita.Statements.P009.glr_index_event | proofs: the same names under `Incognita.P009`; decisions 17–19 |
| lem:sum-failures | frozen | Incognita.Statements.P009.sum_failures | proof: the same name under `Incognita.P009`; decisions 17, 19, 20 |
| lem:blocks-kl | frozen | Incognita.Statements.P009.blocks_kl_window (i), Incognita.Statements.P009.blocks_kl_horizon (ii) | proofs: the same names under `Incognita.P009`; decisions 17, 20 |
| lem:normal-kl | frozen | Incognita.Statements.P009.normal_kl_passage (a), Incognita.Statements.P009.normal_kl_returns (b) | proofs: the same names under `Incognita.P009`; decisions 17, 19, 20 |
| lem:2a-gauss-mixture | frozen | Incognita.Statements.P009.gauss_mixture_martingale | proof: the same name under `Incognita.P009`; decision 17 |
| lem:2a-sums | frozen | Incognita.Statements.P009.sum_exp_neg_sqrt (a), Incognita.Statements.P009.sum_rpow_exp_neg_sqrt (b), Incognita.Statements.P009.sum_unimodal_le_integral (c) | proofs: the same names under `Incognita.P009`; decision 20 |
| thm:anytime-upper | frozen | (next statements pull request) | |
| lem:decomposition | frozen | (next statements pull request) | |
| lem:crossing | frozen | (next statements pull request) | |
| lem:crossing | proved | Incognita.P009.measureReal_exists_crossing_le | (i), in `Incognita/P009/Crossing.lean`: the walk is `S_n = ∑_{i < n} X_i` with `X_i` independent of law `𝒩(0, 1)`; for every `n ≥ 1` (no bound `m`, as the paper notes) and every `b` (the paper's `b > 0` is not used); the middle term `∑_{n ≥ 1} Φ̄(b + γ √n)` is `measureReal_exists_crossing_le_tsum`. The sum-integral comparison is replaced by a pointwise count, `#{n ≥ 1 : c √n < Y} ≤ Y₊² / c²` (`tsum_measure_mul_sqrt_lt_le` in `Incognita/P009/CrossingTail.lean`) |
| lem:crossing | proved | Incognita.P009.measureReal_exists_le_neg_mul_sqrt_le_iInf | (ii), for `b ≥ 0`, with `p*(b, m)` written as the infimum over `η ∈ (0, ∞)`; the bound at a fixed `η` is `measureReal_exists_le_neg_mul_sqrt_le`, Lévy's inequality `measureReal_exists_le_le_two_mul` (first crossing time, symmetry of `S_N - S_n`). These two lemmas also assume the steps measurable (`Measurable (X i)`), which the paper's random walk is |
| lem:crossing | proved | Incognita.P009.integral_max_sub_sq_le | (iii), `Ψ₂(-b) = ∫ max (z - b) 0 ^ 2 ∂𝒩(0, 1)`, in `Incognita/P009/CrossingTail.lean`: the paper's closed form of `Ψ₂(-b)` and Mills' bound are merged into one comparison with the derivative of `-φ(z) ((1 + b²)(1/z - 1/z³ + 3/z⁵) + z - 2b)` (`hasDerivAt_millsAntideriv`) |
| lem:crossing | proved | Incognita.P009.tsum_cdf_sub_mul_sqrt_le_sq_add_one | (iv), `Φ̄(√s Δ - b)` written `cdf (gaussianReal 0 1) (b - Δ √s)`, for every `b`; with the summability of the series |
| lem:3-pstar | frozen | (next statements pull request) | |
| lem:3-pstar | proved | Incognita.P009.pstar_le | in `Incognita/P009/Crossing.lean`: `√e` is `exp (1 / 2)`; the entry `1` is the value at `η = m` (one block) instead of the limit `η → ∞`; the tail factor is `cdf_neg_div_sqrt_le` |
| prop:ucba | frozen | (next statements pull request) | |
| lem:monotone | frozen | (next statements pull request) | |
| lem:monotone | proved | Incognita.P009.antitoneOn_raisedBoundary_sub, Incognita.P009.monotoneOn_raisedBoundary_sub | in `Incognita/P009/RaisedBoundary.lean`: `B(ℓ, m)` is `√(2 (ℓ + ϑ log₊(ℓ / m)))`, `n`, `s` positive reals, `ϑ > 0` (`ϑ ≤ 1` not used); without derivatives, by `√x' - √x = (x' - x) / (√x' + √x)` (`sqrt_mul_raisedBoundary_sub_le`) and the paper's two facts, `d_{m'} ≤ d_m` (`posLog_div_sub_posLog_div_le`) and Step 2 (`mul_add_posLog_div_le`, by `log x ≤ x - 1`) |
| lem:decomp-raised | frozen | (next statements pull request) | |
| lem:decomp-raised | proved | Incognita.P009.raisedBoundary_sub_le_of_le, Incognita.P009.raisedBoundary_sub_le_of_lt, Incognita.P009.sqrt_two_mul_raisedLevel_le | the hypotheses only, in `Incognita/P009/RaisedBoundary.lean`: (`eq:3-D`) and `G(s, s) ≤ G(T, s)` for `G(t, n) = √(2 raisedLevel β κ ℓ_min ϑ t n)`, `β ≤ 1`, `0 < ϑ ≤ ℓ_min`; the level is non-decreasing by `monotone_anytimeLevel` (`β ≤ 1`, by `log x ≤ x - 1` and `log 3 > 1`); the conclusion, that of `lem:decomposition`, is not proved yet |
| lem:raised-crossing | frozen | (next statements pull request) | |
| lem:normal-raised | frozen | (next statements pull request) | |
| lem:normal-raised-kl | frozen | (next statements pull request) | |
| lem:raised-crossing-kl | frozen | (next statements pull request) | |
| lem:2b-gauss | frozen | (next statements pull request) | |
| lem:2b-gauss | proved | Incognita.P009.cdf_neg_add_le (a), Incognita.P009.tsum_exp_neg_mul_sqrt_le and Incognita.P009.mul_tsum_cdf_neg_add_mul_sqrt_le (b), Incognita.P009.pstar_le_two_mul_sqrt_two_mul_exp (c) | in `Incognita/P009/GaussianTails.lean`: `∑_{k ≥ 1}` is `∑' k : ℕ` at `k + 1`; in (b) `χ(bx)` is written out and `T ≥ 0` (the paper's `T ≥ 1` is not used); the sum is compared with `∫_1^{1+M}` by Mathlib's `AntitoneOn.sum_le_integral`; in (c) `√(2e)` is `√(2 * exp 1)`; `tsum_exp_neg_mul_sqrt_le` is also `lem:2a-sums`(a), the same inequality |
| lem:ma3-normal | frozen | (next statements pull request) | |
| lem:blocks | frozen | (next statements pull request) | |
| lem:ma3-blocks | frozen | (next statements pull request) | |
| lem:ma3-tail | frozen | (next statements pull request) | |
| lem:2b-decomp | frozen | (next statements pull request) | |
| prop:sc-empty | frozen | Incognita.Statements.P009.scClass_empty_gaussian (first sentence), Incognita.Statements.P009.scClass_empty_gaussian_class ("in particular") | proofs: the same names under `Incognita.P009` |
| prop:sc-empty | proved | Incognita.P009.scClass_empty_gaussian, Incognita.P009.scClass_empty_gaussian_class | in `Incognita/P009/ScEmpty.lean`: the first action has the law `alg.policyZero ()` on every instance (`hasLaw_action_zero_trajMeasure`), so `E_θ[N_k(T)] ≥ p_k` (`measureReal_policyZero_le_integral_pullCount`); the arm `k` is one with `p_k > 0` instead of `p_k ≥ 1/K`, and the bound fails at `T = T₀` |
| lem:continuity | frozen | Incognita.Statements.P009.counts_continuity_bound (the bound), Incognita.Statements.P009.counts_continuous (continuity on `Θ^K`), Incognita.Statements.P009.counts_lipschitz_gaussian (Gaussian family) | proofs: the same names under `Incognita.P009`; decision 16 |
| lem:continuity | proved | Incognita.P009.counts_continuity_bound, Incognita.P009.counts_continuous, Incognita.P009.counts_lipschitz_gaussian | in `Incognita/P009/Continuity.lean`, through `Incognita.P009.abs_integral_pullCount_sub_le` (any two bandits with finite divergences arm by arm): the count is a function of the history of the first `T` rounds with values in `[0, T]`, so Pinsker's inequality is applied to the laws of the histories, whose divergence is `∑_j E_θ[N_j(T)] I(θ_j, θ'_j) ≤ T ∑_j I(θ_j, θ'_j)` (LMLExplore's divergence decomposition), instead of the laws of the first `T` samples of each stack (Step 1 of the paper's proof is not needed); continuity by the Bregman form of `I` and the analyticity of `ψ` on `Θ` |
| lem:mixture-set | frozen | (next statements pull request) | |
| lem:3-unif | frozen | (next statements pull request) | |
| lem:3-pointwise | frozen | (next statements pull request) | |
| lem:2b-pn | frozen | (next statements pull request) | |
| lem:2b-pf | frozen | (next statements pull request) | |
| cite:INC-P007-lem:stack | cited | Incognita.Statements.P007.rewardByCount_stack | the frozen statement of P007 |
| cite:Lor70-thm1 | cited | (not frozen) | Lorden's bound on the overshoot |
| cite:She11-be | cited | (not frozen) | Berry–Esseen bound of Shevtsova |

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
`h`, which adds non-negative terms).

## Open problems

None found while stating the definitions.
