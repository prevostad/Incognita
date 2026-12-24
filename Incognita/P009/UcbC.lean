/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.ScEmpty
public import Incognita.P009.TwoLevelCost

/-! # P009, `prop:fixed`(i) and `thm:sc`(iii): the pointwise coefficients of `UCB-C`

`UCB-C` is the Gaussian index policy at the constant level `ℓ_C = log T - β log log T - κ`; let
`b_C = √(2 ℓ_C)` and `L = log T`.

* `constant_level_cost`: the three terms (`eq:2b-fixed-dec`) of the proof of [INC-P009, Proposition
  `prop:fixed`(i)] at a fixed horizon, from `frozen_gaussian_decomposition` with the split `1/2`;
* `eventually_constantLevel_bounds`: for large `T`, `L ≤ b_C² ≤ 4L`, `T φ(b_C) ≤ e^κ L^β`, and
  `(b_C² + 1) p*(b_C, m) ≤ 180 e^κ L^{β + 3} e^{-L}` for `1 ≤ m ≤ T`;
* `ucbC_pointwise`: the frozen statement of [INC-P009, Proposition `prop:fixed`(i)];
* `eventually_ucbC_class_bound`: [INC-P009, proof of Theorem `thm:sc`(iii), Step 1], with
  `β = 5/2` and a `κ` for which the bound `4 T Ψ₂(-b_C) ≤ 20 e^κ L` is enough;
* `sc_upper_pointwise`: the frozen statement of [INC-P009, Theorem `thm:sc`(iii)] (Step 2, the
  gluing).
-/

@[expose] public section

open MeasureTheory Finset Filter Learning Bandits Incognita.StochasticBandits

open ProbabilityTheory (gaussianReal gaussianPDFReal cdf HasLaw iIndepFun)

open scoped Topology

namespace Incognita.P009

/-- [INC-P009, proof of Proposition `prop:fixed`(i), Steps 1–3] At a constant level `ℓ > 0`, with
`b = √(2ℓ)`: `𝒦_inf (E N_a(T) - 1)` is at most the normal term `ℓ + 1/2`, plus the partial term
`2 (b² + 1) p*(b, T)`, plus the failure term `4 T φ(b) / b³ · χ(b Δ / 2)`,
`χ(y) = (y²/2 + y + 1) e^{-y}`. -/
lemma constant_level_cost {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ℓ : ℝ} (hℓ : 0 < ℓ) (T : ℕ) {alg : Algorithm Unit α ℝ}
    (halg : IsIndexPolicy alg (gaussianIndex fun _ _ ↦ ℓ)) (θ : α → ℝ) {a : α}
    (ha : θ a < ⨆ k, θ k) :
    let Δ := (⨆ k, θ k) - θ a
    let b := √(2 * ℓ)
    (expFamilyKinf (gaussianReal 0 1) θ a).toReal *
        (∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg
          (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
      ℓ + 1 / 2 + 2 * ((b ^ 2 + 1) * ⨅ η : Set.Ioi (0 : ℝ),
          2 * (⌊Real.log T / Real.log (1 + (η : ℝ))⌋₊ + 1) *
            cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))) +
        4 * T * gaussianPDFReal 0 1 b / b ^ 3 *
          (((b * (Δ / 2)) ^ 2 / 2 + b * (Δ / 2) + 1) * Real.exp (-(b * (Δ / 2)))) := by
  intro Δ b
  have hΔ : 0 < Δ := sub_pos.2 ha
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = 2 * ℓ := Real.sq_sqrt (by positivity)
  -- a random walk with `𝒩(0, 1)` steps: the coordinates of the product measure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
  have hξm : ∀ i, Measurable (ξ i) := fun i ↦ measurable_pi_apply i
  have hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P := fun i ↦
    ⟨(hξm i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hξind : iIndepFun ξ P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hdec := frozen_gaussian_decomposition hξm hξ hξind (fun _ ↦ ℓ) T halg θ ha (1 / 2)
  have hp := measureReal_exists_le_neg_mul_sqrt_le_iInf hξm hξind hξ hb.le T
  have hfail := mul_sq_mul_crossing_le hξ hξind hb (half_pos hΔ) T T
  have hN := sum_cdf_normal_le b hΔ T
  have hN' := sum_cdf_normal_le b (half_pos hΔ) T
  have hp0 := pstar_nonneg b T
  set p := ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log T / Real.log (1 + (η : ℝ))⌋₊ + 1) *
    cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))
  set F := 2 * T * gaussianPDFReal 0 1 b / b ^ 3 *
    (((b * (Δ / 2)) ^ 2 / 2 + b * (Δ / 2) + 1) * Real.exp (-(b * (Δ / 2))))
  simp only [neg_zero, zero_mul, zero_sub, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    one_div_mul_eq_div] at hdec
  simp only [neg_mul] at hdec hp hfail
  rw [expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity)]
  have hpart := mul_le_mul hN' hp measureReal_nonneg (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (hdec.trans (add_le_add_left (add_le_add hN hpart) _))
    (by positivity : 0 ≤ Δ ^ 2 / 2)
  refine h1.trans ?_
  have h2 : Δ ^ 2 / 2 * ((b ^ 2 + 1) / Δ ^ 2 + (b ^ 2 + 1) / (Δ / 2) ^ 2 * p) =
      ℓ + 1 / 2 + 2 * ((b ^ 2 + 1) * p) := by
    rw [hb2]
    field_simp
  rw [mul_add, h2]
  refine add_le_add le_rfl ?_
  calc _ = 2 * (T * (Δ / 2) ^ 2 * _) := by ring
    _ ≤ 2 * F := mul_le_mul_of_nonneg_left hfail zero_le_two
    _ = _ := by ring

/-- For large `T`, with `L = log T` and `b = √(2 ℓ_C)` for the constant level
`ℓ_C = L - β log L - κ`: `1 ≤ L`, `ℓ_C ≤ L - κ`, `L ≤ b² ≤ 4L`, `T φ(b) ≤ e^κ L^β`, and
`(b² + 1) p*(b, m) ≤ 180 e^κ L^{β + 3} e^{-L}` for `1 ≤ m ≤ T` (`lem:2b-gauss`(c)). -/
lemma eventually_constantLevel_bounds {β : ℝ} (hβ : 0 ≤ β) (κ : ℝ) :
    ∀ᶠ T : ℕ in atTop, 1 ≤ Real.log T ∧ constantLevel β κ T ≤ Real.log T - κ ∧
      Real.log T ≤ √(2 * constantLevel β κ T) ^ 2 ∧
      √(2 * constantLevel β κ T) ^ 2 ≤ 4 * Real.log T ∧
      T * gaussianPDFReal 0 1 √(2 * constantLevel β κ T) ≤ Real.exp κ * Real.log T ^ β ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ T → (√(2 * constantLevel β κ T) ^ 2 + 1) *
        (⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
          cdf (gaussianReal 0 1) (-(√(2 * constantLevel β κ T) / √(1 + (η : ℝ))))) ≤
        180 * Real.exp κ * (Real.log T ^ (β + 3) * Real.exp (-1 * Real.log T)) := by
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : ∀ᶠ T : ℕ in atTop, β * Real.log (Real.log T) ≤ 1 / 4 * Real.log T := by
    have h := (Real.isLittleO_log_id_atTop.const_mul_left β).def (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [hlog.eventually h, hlog.eventually_ge_atTop 0] with T hT hT0
    have h1 := (le_abs_self _).trans hT
    simpa [abs_of_nonneg hT0] using h1
  filter_upwards [hloglog, hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (4 * |κ|),
    eventually_ge_atTop 1] with T h1 h2 h3 hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hL0 : 0 < Real.log T := by linarith
  have hκ := abs_le.1 (show |κ| ≤ Real.log T / 4 by linarith)
  have hll : 0 ≤ β * Real.log (Real.log T) := mul_nonneg hβ (Real.log_nonneg h2)
  have hdef : constantLevel β κ T = Real.log T - β * Real.log (Real.log T) - κ := rfl
  set ℓ := constantLevel β κ T
  set L := Real.log T with hL
  have hsq : √(2 * ℓ) ^ 2 = 2 * ℓ := Real.sq_sqrt (by linarith)
  set b := √(2 * ℓ)
  have hb1 : 1 ≤ b := (one_le_sq_iff₀ (Real.sqrt_nonneg _)).1 (by rw [hsq]; linarith)
  have hexp : T * Real.exp (-ℓ) = Real.exp κ * L ^ β := by
    have h : -ℓ = κ + Real.log L * β - L := by rw [hdef]; ring
    rw [h, Real.exp_sub, Real.exp_add, Real.exp_log hT0, Real.rpow_def_of_pos hL0]
    field_simp
  have hφ : T * gaussianPDFReal 0 1 b ≤ Real.exp κ * L ^ β := by
    rw [← hexp, TauCeti.Probability.gaussianPDFReal_zero_one, hsq,
      mul_div_cancel_left₀ _ two_ne_zero]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_nonneg _) ?_) hT0.le
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three]))
  have hb4 : b ^ 2 ≤ 4 * L := by rw [hsq]; linarith
  refine ⟨h2, by linarith, by rw [hsq]; linarith, hb4, hφ, fun m hm hmT ↦ ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlogm : Real.log m ≤ L := Real.log_le_log hm0 (by exact_mod_cast hmT)
  have hlogm0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hφ0 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 b
  have he : √(2 * Real.exp 1) ≤ 3 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.exp_one_lt_d9]⟩
  have hφ' : gaussianPDFReal 0 1 b / b ≤ Real.exp κ * L ^ β * Real.exp (-1 * L) := by
    refine (div_le_self hφ0 hb1).trans ?_
    rw [neg_one_mul, Real.exp_neg, hL, Real.exp_log hT0, ← div_eq_mul_inv, le_div_iff₀ hT0,
      mul_comm]
    exact hφ
  have hpoly : (b ^ 2 + 1) * Real.log m + 1 ≤ 6 * L ^ 2 := by
    calc (b ^ 2 + 1) * Real.log m + 1 ≤ (4 * L + 1) * L + 1 := by gcongr
      _ ≤ 6 * L ^ 2 := by nlinarith
  calc _ ≤ (5 * L) * (2 * 3 * (6 * L ^ 2) * (Real.exp κ * L ^ β * Real.exp (-1 * L))) := by
        gcongr
        · exact pstar_nonneg b m
        · linarith
        · exact (pstar_bound_sharp hb1 hm).trans (by gcongr)
    _ = _ := by
        rw [Real.rpow_add hL0, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        ring

/-- `L^s e^{-L} → 0` along `L = log T`. -/
lemma tendsto_log_rpow_mul_exp_neg_log (s : ℝ) :
    Tendsto (fun T : ℕ ↦ Real.log T ^ s * Real.exp (-1 * Real.log T)) atTop (𝓝 0) :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 one_pos).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- `L^β e^{-c √L} → 0` along `L = log T`, for `c > 0`. -/
lemma tendsto_log_rpow_mul_exp_neg_sqrt_log (β : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℕ ↦ Real.log T ^ β * Real.exp (-c * √(Real.log T))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * β) c hc).comp
    (Real.tendsto_sqrt_atTop.comp hlog)).congr' ?_
  filter_upwards [hlog.eventually_ge_atTop 0] with T hT
  simp only [Function.comp_apply]
  rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt hT]

/-- [INC-P009, Proposition `prop:fixed`(i)] `UCB-C`, the Gaussian index policy at the constant level
`log T - β log log T - κ`, has at every fixed Gaussian instance, for every sub-optimal arm `a`,
`E N_a(T) ≤ (log T - β log log T + 1/2 - κ + o(1)) / 𝒦_inf + 1`, and satisfies the pointwise bound
with the coefficient `-β`. The hypothesis of at least two arms is not used. -/
@[nolint unusedArguments]
theorem ucbC_pointwise :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ β : ℝ, 0 ≤ β → ∀ κ : ℝ,
      ∀ π : ℕ → Learning.Algorithm Unit α ℝ,
        (∀ T : ℕ, 3 ≤ T → Incognita.StochasticBandits.IsIndexPolicy (π T)
          (Incognita.StochasticBandits.gaussianIndex
            fun _ _ ↦ Incognita.StochasticBandits.constantLevel β κ T)) →
      ∀ θ : α → ℝ, ∀ a, θ a < (⨆ k, θ k) →
        (∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ᶠ T : ℕ in Filter.atTop,
          ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
              ∂(Learning.trajMeasure (π T) (Learning.Environment.bandit
                (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                  θ))) ≤
            (Real.log T - β * Real.log (Real.log T) + 1 / 2 - κ + ε T) /
              (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
                a).toReal + 1) ∧
        Incognita.StochasticBandits.SatisfiesPointwiseBound (ProbabilityTheory.gaussianReal 0 1)
          (-β) π θ a := by
  intro α _ _ _ _ _ β hβ κ π hπ θ a ha
  set Δ := (⨆ k, θ k) - θ a with hΔdef
  have hΔ : 0 < Δ := sub_pos.2 ha
  have hK : 0 < (expFamilyKinf (gaussianReal 0 1) θ a).toReal := by
    rw [expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity), ← hΔdef]
    positivity
  have hmain : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ T : ℕ in atTop,
      ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure (π T)
          (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) ≤
        (Real.log T - β * Real.log (Real.log T) + 1 / 2 - κ + ε T) /
          (expFamilyKinf (gaussianReal 0 1) θ a).toReal + 1 := by
    refine ⟨fun T ↦ 2 * (180 * Real.exp κ * (Real.log T ^ (β + 3) *
        Real.exp (-1 * Real.log T))) +
      64 * Real.exp κ * (Real.log T ^ β * Real.exp (-(3 / 8 * Δ) * √(Real.log T))), ?_, ?_⟩
    · simpa using (((tendsto_log_rpow_mul_exp_neg_log (β + 3)).const_mul
        (180 * Real.exp κ)).const_mul 2).add ((tendsto_log_rpow_mul_exp_neg_sqrt_log β
          (by positivity : 0 < 3 / 8 * Δ)).const_mul (64 * Real.exp κ))
    filter_upwards [eventually_constantLevel_bounds hβ κ, eventually_ge_atTop 3]
      with T ⟨h1, _, h3, h4, h5, h6⟩ hT
    have hℓ : 0 < constantLevel β κ T := by
      by_contra h
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith)] at h3
      norm_num at h3
      linarith
    have hcost := constant_level_cost hℓ T (hπ T hT) θ ha
    simp only [← hΔdef] at hcost
    set b := √(2 * constantLevel β κ T)
    have hb1 : 1 ≤ b := (one_le_sq_iff₀ (Real.sqrt_nonneg _)).1 (h1.trans h3)
    have hbL : √(Real.log T) ≤ b := Real.sqrt_le_iff.2 ⟨by linarith, h3⟩
    have hφ0 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 b
    have hpart := h6 T (by omega) le_rfl
    -- the failure term
    have hfail : 4 * T * gaussianPDFReal 0 1 b / b ^ 3 *
        (((b * (Δ / 2)) ^ 2 / 2 + b * (Δ / 2) + 1) * Real.exp (-(b * (Δ / 2)))) ≤
          64 * Real.exp κ * (Real.log T ^ β * Real.exp (-(3 / 8 * Δ) * √(Real.log T))) := by
      have e1 : 4 * T * gaussianPDFReal 0 1 b / b ^ 3 ≤ 4 * (Real.exp κ * Real.log T ^ β) :=
        (div_le_self (by positivity) (one_le_pow₀ hb1)).trans (by linarith)
      have e2 : Real.exp (-(3 / 4 * (b * (Δ / 2)))) ≤
          Real.exp (-(3 / 8 * Δ) * √(Real.log T)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left hbL (by positivity : 0 ≤ 3 / 8 * Δ)
        linarith
      calc _ ≤ 4 * (Real.exp κ * Real.log T ^ β) *
            (16 * Real.exp (-(3 / 8 * Δ) * √(Real.log T))) :=
            mul_le_mul e1 ((quadratic_mul_exp_neg_le (by positivity)).trans (by gcongr))
              (by positivity) (by positivity)
        _ = _ := by ring
    rw [← sub_le_iff_le_add, le_div_iff₀ hK, mul_comm]
    have hdef : constantLevel β κ T = Real.log T - β * Real.log (Real.log T) - κ := rfl
    linarith
  refine ⟨hmain, ?_⟩
  obtain ⟨ε, hε, hT⟩ := hmain
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hT.and (hε.eventually_le_const one_pos))
  refine ⟨3 / 2 - κ, max 3 T₁, le_max_left _ _, fun T hTT ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hT₁ T ((le_max_right _ _).trans hTT)
  refine h1.trans (add_le_add_left (div_le_div_of_nonneg_right ?_ hK.le) _)
  linarith

/-- [INC-P009, proof of Theorem `thm:sc`(iii), Step 1] For `C > 2` there is `κ` such that `UCB-C`
with `β = 5/2` satisfies `E N_a(T) ≤ C log T / Δ²` for every large `T`, uniformly over the Gaussian
instances and the sub-optimal arms with a gap `Δ ≤ 2M`. -/
lemma eventually_ucbC_class_bound (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (M : ℝ) {C : ℝ} (hC : 2 < C) :
    ∃ κ : ℝ, ∀ᶠ T : ℕ in atTop, ∀ alg : Algorithm Unit α ℝ,
      IsIndexPolicy alg (gaussianIndex fun _ _ ↦ constantLevel (5 / 2) κ T) →
      ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k → (⨆ k, θ k) - θ a ≤ 2 * M →
        ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg
          (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) ≤
            C * Real.log T / ((⨆ k, θ k) - θ a) ^ 2 := by
  set κ := Real.log ((C - 2) / 80) with hκ
  have hκe : 40 * Real.exp κ = (C - 2) / 2 := by
    rw [hκ, Real.exp_log (by linarith)]; ring
  refine ⟨κ, ?_⟩
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := ((tendsto_log_rpow_mul_exp_neg_log (5 / 2 + 3)).const_mul
    (180 * Real.exp κ)).eventually_le_const (show 180 * Real.exp κ * 0 < 1 by norm_num)
  filter_upwards [eventually_constantLevel_bounds (by norm_num : (0 : ℝ) ≤ 5 / 2) κ, hsmall,
    hlog.eventually_ge_atTop ((4 * M ^ 2 + 9 - 2 * κ) / ((C - 2) / 2)), eventually_ge_atTop 2]
    with T ⟨h1, h2, h3, _, h5, h6⟩ h7 h8 hT alg halg θ a ha hM
  rw [div_le_iff₀ (by linarith)] at h8
  have hℓ : 0 < constantLevel (5 / 2) κ T := by
    by_contra h
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith)] at h3
    norm_num at h3
    linarith
  have hcost := constant_level_remainder hℓ hT alg halg θ a ha
  have hp := (h6 (T - 1) (by omega) (by omega)).trans h7
  simp only at hcost
  set Δ := (⨆ k, θ k) - θ a with hΔdef
  have hΔ : 0 < Δ := sub_pos.2 ha
  set b := √(2 * constantLevel (5 / 2) κ T)
  set L := Real.log T
  have hL0 : 0 < L := by linarith
  have hb1 : 1 ≤ b := (one_le_sq_iff₀ (Real.sqrt_nonneg _)).1 (h1.trans h3)
  have hb0 : 0 < b := by linarith
  -- the first remainder: `T Ψ₂(-b) ≤ 5 e^κ L`
  have hΨ : T * (∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1) ≤ 5 * Real.exp κ * L := by
    have hφ0 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 b
    have hb3 : L ^ (3 / 2 : ℝ) ≤ b ^ 3 := by
      calc L ^ (3 / 2 : ℝ) ≤ (b ^ 2) ^ (3 / 2 : ℝ) := by gcongr
        _ = b ^ 3 := by
            rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb0.le, ← Real.rpow_natCast b 3]
            norm_num
    calc _ ≤ T * (gaussianPDFReal 0 1 b * (2 / b ^ 3 + 3 / b ^ 5)) := by
          gcongr; exact psi2_neg_le hb0
      _ ≤ T * (gaussianPDFReal 0 1 b * (2 / b ^ 3 + 3 / b ^ 3)) := by
          gcongr
          norm_num
      _ = 5 * (T * gaussianPDFReal 0 1 b) / b ^ 3 := by ring
      _ ≤ 5 * (Real.exp κ * L ^ (5 / 2 : ℝ)) / L ^ (3 / 2 : ℝ) := by gcongr
      _ = 5 * Real.exp κ * L := by
          rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hL0, Real.rpow_one]
          field_simp
  rw [expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity), ← hΔdef] at hcost
  have hΔM : Δ ^ 2 ≤ 4 * M ^ 2 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- [INC-P009, Theorem `thm:sc`(iii)] For the Gaussian family with the means in `(-M, M)` and
`C > 2`: if the class `𝒮_C` is not empty, it contains a horizon-dependent learner that satisfies the
pointwise bound with the coefficient `-5/2` at every instance and every sub-optimal arm. The learner
is `UCB-C` with `β = 5/2` at the large horizons, and a learner of the class at the small ones. -/
theorem sc_upper_pointwise :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ M : ℝ, 0 < M → ∀ C : ℝ, 2 < C →
      (∃ π : ℕ → Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily π
          (Incognita.StochasticBandits.expFamilyClass (ProbabilityTheory.gaussianReal 0 1)
            (Set.Ioo (-M) M)) C) →
      ∃ π : ℕ → Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily π
          (Incognita.StochasticBandits.expFamilyClass (ProbabilityTheory.gaussianReal 0 1)
            (Set.Ioo (-M) M)) C ∧
        ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Ioo (-M) M) → ∀ a, θ a < (⨆ k, θ k) →
          Incognita.StochasticBandits.SatisfiesPointwiseBound (ProbabilityTheory.gaussianReal 0 1)
            (-5 / 2) π θ a := by
  intro α _ _ _ _ _ M _ C hC ⟨π', hπ'⟩
  have := Fintype.ofFinite α
  obtain ⟨κ, hκ⟩ := eventually_ucbC_class_bound α M hC
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hκ
  -- `UCB-C` with `β = 5/2`
  let σ : ℕ → Algorithm Unit α ℝ := fun T ↦ LMLExplore.Bandits.indexAlgorithm
    (fun n x ↦ gaussianIndex (fun _ _ ↦ constantLevel (5 / 2) κ T) n x.1)
    fun n ↦ (measurable_gaussianIndex _ n).comp measurable_fst
  have hσ : ∀ T, IsIndexPolicy (σ T) (gaussianIndex fun _ _ ↦ constantLevel (5 / 2) κ T) :=
    fun T ↦ isIndexPolicy_indexAlgorithm _ (measurable_gaussianIndex _)
  refine ⟨fun T ↦ if T < T₁ then π' T else σ T, ?_, fun θ _ a ha ↦ ?_⟩
  · rintro ν ⟨θ, hθ, rfl⟩ _ a hgap T hT
    by_cases h : T < T₁
    · simp only [ite_eq_left h]
      exact hπ' _ ⟨θ, hθ, rfl⟩ a hgap T hT
    · simp only [ite_eq_right h]
      rw [gap_expFamilyBandit_gaussian] at hgap ⊢
      refine hT₁ T (not_lt.1 h) (σ T) (hσ T) θ a (sub_pos.1 hgap) ?_
      have : (⨆ k, θ k) ≤ M := ciSup_le fun k ↦ (hθ k).2.le
      linarith [(hθ a).1]
  · obtain ⟨-, C', T', hT', hle⟩ := ucbC_pointwise α (5 / 2) (by norm_num) κ σ
      (fun T _ ↦ hσ T) θ a ha
    refine ⟨C', max T' T₁, hT'.trans (le_max_left _ _), fun T hT ↦ ?_⟩
    have h : ¬ T < T₁ := not_lt.2 ((le_max_right _ _).trans hT)
    simp only [ite_eq_right h]
    rw [neg_div]
    exact hle T ((le_max_left _ _).trans hT)

end Incognita.P009
