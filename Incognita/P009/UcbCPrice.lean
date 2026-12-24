/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.UcbC

/-! # P009, `prop:fixed`(iii): the price of the constant level of `UCB-C`

`UCB-C` is the Gaussian index policy at a constant level `ℓ`; let `b = √(2 ℓ)`. The proof is the
paper's.

* `sub_one_le_pullCount_of_first_sample_le`: Step 1 along a run. If the first sample of the arm `1`
  is at most `θ_2 - b` and the walk of the arm `2` stays above `-b √n`, then the arm `1` is never
  pulled again, and the arm `2` is pulled at least `T - 1` times;
* `mul_cdf_mul_le_integral_pullCount_sub_one`: Steps 1–3 at a fixed horizon, with the product of the
  probabilities of these two events (the stacks are independent);
* `ucbC_price`: the frozen statement of [INC-P009, Proposition `prop:fixed`(iii)].
-/

@[expose] public section

open MeasureTheory Finset Filter Learning Bandits Incognita.StochasticBandits

open ProbabilityTheory (gaussianReal gaussianPDFReal cdf HasLaw iIndepFun IndepFun)

open scoped Topology

namespace Incognita.P009

/-- On a run of two arms where the pulled arm has the largest Gaussian index of a level `ℓ`, both
arms are pulled in the first two rounds. -/
lemma one_le_pullCount_bool {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → Bool} {R : ℕ → Ω → ℝ}
    {ℓ : ℕ → ℕ → ℝ} {ω : Ω}
    (hω : ∀ n c, gaussianIndex ℓ n (history O A R n ω) c ≤
      gaussianIndex ℓ n (history O A R n ω) (A n ω)) (c : Bool) {T : ℕ} (hT : 2 ≤ T) :
    1 ≤ pullCount A c T ω := by
  by_contra h
  have h0 : ∀ t ≤ T, pullCount A c t ω = 0 := fun t ht ↦ by
    have := pullCount_mono (A := A) c ht ω
    omega
  have hA : ∀ t < T, A t ω ≠ c := fun t ht hc ↦ by
    have := h0 (t + 1) (by omega)
    rw [pullCount_add_one, ite_eq_left hc] at this
    omega
  have h1 := hω 1 c
  rw [gaussianIndex_history_of_eq_zero (h0 1 (by omega))] at h1
  have h2 : pullCount A (A 1 ω) 1 ω ≠ 0 := by
    have h3 : A 0 ω = A 1 ω := by
      have := hA 0 (by omega)
      have := hA 1 (by omega)
      cases h : A 0 ω <;> cases h' : A 1 ω <;> cases c <;> simp_all
    simp [pullCount_one, h3]
  rw [gaussianIndex_history_of_ne_zero h2] at h1
  exact EReal.coe_ne_top _ (top_le_iff.mp h1)

/-- [INC-P009, proof of Proposition `prop:fixed`(iii), Step 1] Along a run of two arms where the
pulled arm has the largest Gaussian index at the constant level `ℓ`, with `b = √(2 ℓ)`: if the first
sample of the arm `true` is at most `θ_false - b` and the centred walk of the arm `false` stays
above `-b √n` for `1 ≤ n ≤ T`, then `true` is pulled at most once before `T`, so `false` is pulled
at least `T - 1` times. -/
lemma sub_one_le_pullCount_of_first_sample_le {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → Bool}
    {R : ℕ → Ω → ℝ} {ℓ : ℝ} (θ : Bool → ℝ) {ω : Ω × (ℕ → Bool → ℝ)}
    (hω : ∀ n c, gaussianIndex (fun _ _ ↦ ℓ) n (history O A R n ω.1) c ≤
      gaussianIndex (fun _ _ ↦ ℓ) n (history O A R n ω.1) (A n ω.1)) {T : ℕ}
    (h1 : rewardByCount A R true 1 ω ≤ θ false - √(2 * ℓ))
    (h2 : ∀ n : ℕ, 1 ≤ n → n ≤ T →
      -√(2 * ℓ) * √(n : ℝ) < ∑ i ∈ range n, (rewardByCount A R false (i + 1) ω - θ false)) :
    T - 1 ≤ pullCount A false T ω.1 := by
  have htrue : pullCount A true T ω.1 ≤ 1 := by
    by_contra! h
    obtain ⟨t, htT, hAt, hNt⟩ := Incognita.P007.exists_action_eq_and_pullCount_eq h
    have hw := exists_walk_le_of_action_eq (T := T) (fun _ _ _ _ _ _ ↦ le_rfl)
      (fun _ _ _ _ _ _ _ ↦ le_rfl) θ true false hω htT hAt hNt le_rfl
    have key : ∀ n : ℕ, 1 ≤ n → n ≤ T → ¬ ∑ i ∈ range n,
        (rewardByCount A R false (i + 1) ω - θ false) ≤
          -((θ false - θ true) - ((∑ i ∈ range 1, (rewardByCount A R true (i + 1) ω - θ true)) /
            √((1 : ℕ) : ℝ) + √(2 * ℓ)) / √((1 : ℕ) : ℝ)) * n - √(2 * ℓ) * √(n : ℝ) := by
      intro n hn hnT hle
      have h3 := h2 n hn hnT
      simp only [sum_range_one, zero_add, Nat.cast_one, Real.sqrt_one, div_one] at hle
      have h4 : 0 ≤ (θ false - √(2 * ℓ) - rewardByCount A R true 1 ω) * n :=
        mul_nonneg (by linarith) (Nat.cast_nonneg n)
      linarith
    rcases hw with ⟨n, hn, hns, hle⟩ | ⟨n, hn, hnT, hle⟩
    · exact key n hn (by omega) hle
    · exact key n hn (by omega) hle
  have hsum : pullCount A true T ω.1 + pullCount A false T ω.1 = T := by
    simpa using sum_pullCount (A := A) (t := T) (ω := ω.1)
  omega

/-- [INC-P009, proof of Proposition `prop:fixed`(iii), Steps 1–3] At a constant level `ℓ`, with
`b = √(2 ℓ)`, on a two-armed Gaussian instance with `Δ = θ_true - θ_false`, for `T ≥ 2`:
`(T - 2) Φ̄(b + Δ) (1 - p*(b, T)) ≤ E N_false(T) - 1`. -/
lemma mul_cdf_mul_le_integral_pullCount_sub_one {ℓ : ℝ} (θ : Bool → ℝ) {T : ℕ} (hT : 2 ≤ T)
    {alg : Algorithm Unit Bool ℝ} (halg : IsIndexPolicy alg (gaussianIndex fun _ _ ↦ ℓ)) :
    (T - 2) * (cdf (gaussianReal 0 1) (-(√(2 * ℓ) + (θ true - θ false))) *
        (1 - ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log T / Real.log (1 + (η : ℝ))⌋₊ + 1) *
          cdf (gaussianReal 0 1) (-(√(2 * ℓ) / √(1 + (η : ℝ)))))) ≤
      ∫ ω, (pullCount IT.action false T ω : ℝ) ∂(trajMeasure alg
        (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1 := by
  set b := √(2 * ℓ)
  set ν := expFamilyBandit (gaussianReal 0 1) θ with hν
  set P := trajMeasure alg (Environment.bandit ν) with hP
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hAm := h.measurable_action
  have hRm := h.measurable_feedback
  set Q := P.prod (streamMeasure ν) with hQ
  let W : ℕ → (ℕ → Round Unit Bool ℝ) × (ℕ → Bool → ℝ) → ℝ :=
    fun i ω ↦ rewardByCount IT.action IT.feedback false (i + 1) ω - θ false
  let Z : (ℕ → Round Unit Bool ℝ) × (ℕ → Bool → ℝ) → ℝ :=
    fun ω ↦ (∑ i ∈ range 1, (rewardByCount IT.action IT.feedback true (i + 1) ω - θ true)) /
      √((1 : ℕ) : ℝ)
  have hWm : ∀ i, Measurable (W i) := fun i ↦
    (measurable_rewardByCount hAm hRm false (i + 1)).sub_const _
  have hZl : HasLaw Z (gaussianReal 0 1) Q := hasLaw_sum_rewardByCount_div_sqrt h true le_rfl
  have hZm : Measurable Z := (Finset.measurable_sum _ fun i _ ↦
    (measurable_rewardByCount hAm hRm true (i + 1)).sub_const _).div_const _
  let S₁ : Set ℝ := Set.Iic (-(b + (θ true - θ false)))
  let S₂ : Set (ℕ → ℝ) := {w | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ ∑ i ∈ range n, w i ≤ -b * √(n : ℝ)}
  have hS₂ : MeasurableSet S₂ := by
    have : S₂ = ⋃ n ∈ Finset.Icc 1 T, {w | ∑ i ∈ range n, w i ≤ -b * √(n : ℝ)} := by
      ext w; simp [S₂, and_assoc]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun n _ ↦ measurableSet_le (by fun_prop) measurable_const
  let E₁ := Z ⁻¹' S₁
  let E₂ := (fun ω i ↦ W i ω) ⁻¹' S₂ᶜ
  have hE₁ : MeasurableSet E₁ := hZm measurableSet_Iic
  have hE₂ : MeasurableSet E₂ := (Measurable.of_eval hWm) hS₂.compl
  have hP₁ : Q.real E₁ = cdf (gaussianReal 0 1) (-(b + (θ true - θ false))) := by
    rw [ProbabilityTheory.cdf_eq_real]
    exact hZl.measureReal_eq (p := fun z ↦ z ∈ S₁) measurableSet_Iic
  have hP₂ : 1 - (⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log T / Real.log (1 + (η : ℝ))⌋₊ + 1) *
      cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))) ≤ Q.real E₂ := by
    have h1 := measureReal_exists_le_neg_mul_sqrt_le_iInf hWm (iIndepFun_rewardByCount_sub h false)
      (hasLaw_rewardByCount_sub h false) (Real.sqrt_nonneg (2 * ℓ)) T
    have h2 : Q.real E₂ = 1 - Q.real ((fun ω i ↦ W i ω) ⁻¹' S₂) :=
      probReal_compl_eq_one_sub ((Measurable.of_eval hWm) hS₂)
    rw [h2]
    exact sub_le_sub_left h1 1
  have hind : Q.real (E₁ ∩ E₂) = Q.real E₁ * Q.real E₂ := by
    simp only [measureReal_def]
    rw [(indepFun_sum_rewardByCount h (by decide : true ≠ false) 1).measure_inter_preimage_eq_mul
      _ _ measurableSet_Iic hS₂.compl, ENNReal.toReal_mul]
  -- the pulls of the arm `false`, on the event and outside it
  have hae : ∀ᵐ ω ∂Q, 1 + (T - 2) * (E₁ ∩ E₂).indicator 1 ω ≤
      (pullCount IT.action false T ω.1 : ℝ) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := streamMeasure ν)).ae
      (ae_index_le_action_of_isIndexPolicy halg (measurable_gaussianIndex _)
        (Environment.bandit ν))] with ω hω
    by_cases hE : ω ∈ E₁ ∩ E₂
    · rw [Set.indicator_of_mem hE]
      have h1 : Z ω ≤ -(b + (θ true - θ false)) := hE.1
      simp only [Z, sum_range_one, zero_add, Nat.cast_one, Real.sqrt_one, div_one] at h1
      have h2 := sub_one_le_pullCount_of_first_sample_le (T := T) θ hω (by linarith)
        fun n hn hnT ↦ not_le.1 fun hle ↦ hE.2 ⟨n, hn, hnT, hle⟩
      have h3 : (T : ℝ) - 1 ≤ pullCount IT.action false T ω.1 := by
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
        exact_mod_cast h2
      simp only [Pi.one_apply]
      linarith
    · rw [Set.indicator_of_notMem hE, mul_zero, add_zero]
      exact_mod_cast one_le_pullCount_bool hω false hT
  have hi : Integrable ((E₁ ∩ E₂).indicator
      (1 : (ℕ → Round Unit Bool ℝ) × (ℕ → Bool → ℝ) → ℝ)) Q :=
    (integrable_const (1 : ℝ)).indicator (hE₁.inter hE₂)
  have e1 := integral_fun_fst (μ := P) (ν := streamMeasure ν)
    fun ω ↦ (pullCount IT.action false T ω : ℝ)
  rw [probReal_univ, one_smul] at e1
  have hint := integral_mono_ae ((integrable_const _).add (hi.const_mul _))
    ((integrable_pullCount hAm false T).comp_fst _) hae
  rw [integral_add' (integrable_const _) (hi.const_mul _), integral_const_mul,
    integral_indicator_one (hE₁.inter hE₂), hind, hP₁, e1] at hint
  have hT0 : (0 : ℝ) ≤ T - 2 := sub_nonneg.2 (by exact_mod_cast hT)
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP₂
    (ProbabilityTheory.cdf_nonneg (gaussianReal 0 1) (-(b + (θ true - θ false))))) hT0
  simp only [integral_const, probReal_univ, one_smul] at hint
  linarith

/-- [INC-P009, proof of Proposition `prop:fixed`(iii), Step 2] For `b ≥ 2`,
`Φ̄(b + 1/b) ≥ e^{-9/8} φ(b) / (2b)`. -/
lemma gaussianPDFReal_div_le_cdf_neg_add_inv {b : ℝ} (hb : 2 ≤ b) :
    Real.exp (-(9 / 8)) * gaussianPDFReal 0 1 b / (2 * b) ≤
      cdf (gaussianReal 0 1) (-(b + b⁻¹)) := by
  have hb0 : 0 < b := by linarith
  have hv0 : 0 < b + b⁻¹ := by positivity
  have hcdf : cdf (gaussianReal 0 1) (-(b + b⁻¹)) =
      (gaussianReal 0 1).real (Set.Ici (b + b⁻¹)) := by
    rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero]; simp
  rw [hcdf]
  refine le_trans ?_
    (LMLExplore.div_mul_gaussianPDFReal_le_measureReal_Ici_gaussianReal_zero_one hv0)
  have h1 : (b + b⁻¹) ^ 2 = b ^ 2 + 2 + b⁻¹ ^ 2 := by field_simp; ring
  have h2 : b⁻¹ ^ 2 ≤ (2 : ℝ)⁻¹ ^ 2 := by gcongr
  have hφ : Real.exp (-(9 / 8)) * gaussianPDFReal 0 1 b ≤ gaussianPDFReal 0 1 (b + b⁻¹) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
      mul_left_comm, ← Real.exp_add]
    gcongr
    linarith
  have hfrac : 1 / (2 * b) ≤ (b + b⁻¹) / (1 + (b + b⁻¹) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (b + b⁻¹) * (2 * b) = 2 * b ^ 2 + 2 := by field_simp
    nlinarith
  calc _ = 1 / (2 * b) * (Real.exp (-(9 / 8)) * gaussianPDFReal 0 1 b) := by ring
    _ ≤ _ := mul_le_mul hfrac hφ (mul_nonneg (Real.exp_nonneg _)
        (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)) (by positivity)

/-- The conditions on the horizon of [INC-P009, proof of Proposition `prop:fixed`(iii), Step 4]:
for large `T`, with `L = log T` and `b = √(2 ℓ_C)`: `T ≥ 20`, `2 ≤ b ≤ (3/2) √L`,
`p*(b, T) ≤ 1/10`, and `T φ(b) = e^κ L^β / √(2π)`. -/
lemma eventually_ucbC_price_conditions {β : ℝ} (hβ : 0 ≤ β) (κ : ℝ) :
    ∀ᶠ T : ℕ in atTop, 20 ≤ T ∧ 0 < Real.log T ∧ 2 ≤ √(2 * constantLevel β κ T) ∧
      √(2 * constantLevel β κ T) ≤ 3 / 2 * √(Real.log T) ∧
      (⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log T / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        cdf (gaussianReal 0 1) (-(√(2 * constantLevel β κ T) / √(1 + (η : ℝ))))) ≤ 1 / 10 ∧
      T * gaussianPDFReal 0 1 √(2 * constantLevel β κ T) =
        (√(2 * Real.pi))⁻¹ * (Real.exp κ * Real.log T ^ β) := by
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := ((tendsto_log_rpow_mul_exp_neg_log (β + 3)).const_mul
    (180 * Real.exp κ)).eventually_le_const (show 180 * Real.exp κ * 0 < 1 / 10 by norm_num)
  filter_upwards [eventually_constantLevel_bounds hβ κ, hsmall, eventually_ge_atTop 20,
    hlog.eventually_ge_atTop 4, hlog.eventually_ge_atTop (8 * |κ|)]
    with T ⟨h1, h2, h3, _, _, h6⟩ h7 hT hL4 hLκ
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hL0 : 0 < Real.log T := by linarith
  have hdef : constantLevel β κ T = Real.log T - β * Real.log (Real.log T) - κ := rfl
  have hp := (h6 T (by omega) le_rfl).trans h7
  have hp0 := pstar_nonneg √(2 * constantLevel β κ T) T
  have hℓ : 0 < constantLevel β κ T := by
    by_contra h
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith)] at h3
    norm_num at h3
    linarith
  have hsq : √(2 * constantLevel β κ T) ^ 2 = 2 * constantLevel β κ T :=
    Real.sq_sqrt (by linarith)
  refine ⟨hT, hL0, Real.le_sqrt_of_sq_le (by linarith), ?_, ?_, ?_⟩
  · have := neg_abs_le κ
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hL0.le]
    linarith
  · refine le_trans (le_mul_of_one_le_left hp0 ?_) hp
    linarith
  · have hexp : T * Real.exp (-constantLevel β κ T) = Real.exp κ * Real.log T ^ β := by
      have h : -constantLevel β κ T = κ + Real.log (Real.log T) * β - Real.log T := by
        rw [hdef]; ring
      rw [h, Real.exp_sub, Real.exp_add, Real.exp_log hT0, Real.rpow_def_of_pos hL0]
      field_simp
    rw [← hexp, TauCeti.Probability.gaussianPDFReal_zero_one, hsq,
      mul_div_cancel_left₀ _ two_ne_zero]
    ring

/-- **[INC-P009, Proposition `prop:fixed`(iii)]** The price of the constant level: for `β ≥ 0` and
`κ`, for every `T` above a threshold depending only on `(β, κ)`, `UCB-C` at the level
`ℓ_C = log T - β log log T - κ` satisfies, on the two-armed Gaussian instance `((2 ℓ_C)^{-1/2}, 0)`,
`E N_2(T) ≥ e^κ (log T)^{β - 3/2} / (175 𝒦_inf) + 1`. -/
theorem ucbC_price :
    ∀ β : ℝ, 0 ≤ β → ∀ κ : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ alg : Learning.Algorithm Unit Bool ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex
            fun _ _ ↦ Incognita.StochasticBandits.constantLevel β κ T) →
        Real.exp κ * Real.log T ^ (β - 3 / 2) /
            (175 * (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1)
              (fun b : Bool ↦
                if b then (√(2 * Incognita.StochasticBandits.constantLevel β κ T))⁻¹ else 0)
              false).toReal) + 1 ≤
          ∫ ω, (Learning.pullCount Learning.IT.action false T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                (fun b : Bool ↦ if b then
                  (√(2 * Incognita.StochasticBandits.constantLevel β κ T))⁻¹ else 0)))) := by
  intro β hβ κ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (eventually_ucbC_price_conditions hβ κ)
  refine ⟨T₀, fun T hT alg halg ↦ ?_⟩
  obtain ⟨hT20, hL0, hb2, hbL, hp, hφ⟩ := hT₀ T hT
  have hlow := mul_cdf_mul_le_integral_pullCount_sub_one (T := T) (fun c : Bool ↦
    if c then (√(2 * constantLevel β κ T))⁻¹ else 0) (by omega) halg
  simp only [ite_true, Bool.false_eq_true, ite_false, sub_zero] at hlow
  set b := √(2 * constantLevel β κ T)
  set p := ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log T / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))
  set L := Real.log T
  have hb0 : 0 < b := by linarith
  have hsup : (⨆ c : Bool, if c then b⁻¹ else 0) = b⁻¹ := by
    refine le_antisymm (ciSup_le fun c ↦ ?_) ?_
    · cases c <;> simp [hb0.le]
    · exact le_ciSup (f := fun c : Bool ↦ if c then b⁻¹ else 0) (Set.finite_range _).bddAbove true
  rw [expFamilyKinf_gaussian, hsup, ENNReal.toReal_ofReal (by positivity)]
  simp only [Bool.false_eq_true, ite_false, sub_zero]
  rw [← le_sub_iff_add_le]
  refine le_trans ?_ hlow
  -- the probability of the first bad sample
  have hE₁ := gaussianPDFReal_div_le_cdf_neg_add_inv hb2
  have hT' : (9 / 10 : ℝ) * T ≤ T - 2 := by
    have : (20 : ℝ) ≤ T := by exact_mod_cast hT20
    linarith
  have hφ0 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 b
  set X := Real.exp κ * L ^ β with hX
  have hX0 : 0 < X := by positivity
  have he : (10 / 32 : ℝ) ≤ Real.exp (-(9 / 8)) := by
    rw [Real.exp_neg, show (10 / 32 : ℝ) = (32 / 10)⁻¹ by norm_num]
    refine inv_anti₀ (Real.exp_pos _) ?_
    have h1 : Real.exp (9 / 8) ^ 8 ≤ (32 / 10) ^ 8 := by
      rw [← Real.exp_natCast_mul, show ((8 : ℕ) : ℝ) * (9 / 8) = (9 : ℕ) * 1 by norm_num,
        Real.exp_natCast_mul]
      calc Real.exp 1 ^ 9 ≤ (2.7182818286 : ℝ) ^ 9 := by
            gcongr; exact Real.exp_one_lt_d9.le
        _ ≤ _ := by norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1
  have hπ : (10 / 26 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
    rw [show (10 / 26 : ℝ) = (26 / 10)⁻¹ by norm_num]
    refine inv_anti₀ (by positivity) (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
    linarith [Real.pi_lt_d2]
  have hb3 : b ^ 3 ≤ 27 / 8 * L ^ (3 / 2 : ℝ) := by
    calc b ^ 3 ≤ (3 / 2 * √L) ^ 3 := by gcongr
      _ = 27 / 8 * L ^ (3 / 2 : ℝ) := by
          rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (L ^ (1 / 2 : ℝ)) 3,
            ← Real.rpow_mul hL0.le]
          norm_num
  have hp1 : 0 ≤ 1 - p := by linarith
  calc Real.exp κ * L ^ (β - 3 / 2) / (175 * (b⁻¹ ^ 2 / 2))
      = X * (2 * b ^ 2 / 175) / L ^ (3 / 2 : ℝ) := by
        rw [hX, Real.rpow_sub hL0]; field_simp
    _ ≤ 9 / 10 * (10 / 32 * (10 / 26 * X) / (2 * b) * (9 / 10)) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : 9 / 10 * (10 / 32 * (10 / 26 * X) / (2 * b) * (9 / 10)) * L ^ (3 / 2 : ℝ) =
            X * (81 / 1664 * L ^ (3 / 2 : ℝ) / b) := by field_simp; ring
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ hX0.le
        rw [le_div_iff₀ hb0]
        nlinarith [Real.rpow_nonneg hL0.le (3 / 2 : ℝ)]
    _ ≤ 9 / 10 * (Real.exp (-(9 / 8)) * ((√(2 * Real.pi))⁻¹ * X) / (2 * b) * (1 - p)) := by
        gcongr
        linarith
    _ = 9 / 10 * T * (Real.exp (-(9 / 8)) * gaussianPDFReal 0 1 b / (2 * b) * (1 - p)) := by
        rw [← hφ]; ring
    _ ≤ (T - 2) * (cdf (gaussianReal 0 1) (-(b + b⁻¹)) * (1 - p)) := by
        have : (0 : ℝ) ≤ T - 2 := le_trans (by positivity) hT'
        gcongr

end Incognita.P009
