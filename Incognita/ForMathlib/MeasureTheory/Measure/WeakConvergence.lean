/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Integrals of unbounded continuous functions under weak convergence

If probability measures `μ_n` converge weakly to `μ` and a continuous real function `F` has
bounded second moments, `sup_n ∫ F² dμ_n < ∞`, then `∫ F² dμ < ∞` and `∫ F dμ_n → ∫ F dμ`:
the uniform integrability given by the second moments replaces the boundedness of `F`.

## Main statements

* `Incognita.ProbabilityMeasure.lintegral_sq_le_of_tendsto`: `∫ F² dμ ≤ sup_n ∫ F² dμ_n`.
* `Incognita.ProbabilityMeasure.tendsto_integral_of_lintegral_sq_bdd`: `∫ F dμ_n → ∫ F dμ`.
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal BoundedContinuousFunction

namespace Incognita.ProbabilityMeasure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The truncation `max (-M) (min a M)` is at distance at most `a² / M` of `a`, for `M > 0`. -/
lemma abs_sub_clamp_le {a M : ℝ} (hM : 0 < M) : |a - max (-M) (min a M)| ≤ a ^ 2 / M := by
  rw [le_div_iff₀ hM]
  rcases le_total a M with h₁ | h₁ <;> rcases le_total (-M) a with h₂ | h₂
  · rw [min_eq_left h₁, max_eq_right h₂, sub_self, abs_zero, zero_mul]
    positivity
  · rw [min_eq_left h₁, max_eq_left h₂, abs_of_nonpos (by linarith)]
    nlinarith
  · rw [min_eq_right h₁, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith
  · linarith

/-- A continuous function with a finite second moment under a probability measure is
integrable. -/
lemma integrable_of_lintegral_sq_ne_top {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}
    (hF : Continuous F) (h : ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ ≠ ⊤) : Integrable F μ := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  have hle : ∀ x, ‖F x‖ₑ ≤ 1 + ENNReal.ofReal (F x ^ 2) := fun x ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (F x), sq_abs (F x)]
  calc ∫⁻ x, ‖F x‖ₑ ∂μ ≤ ∫⁻ x, (1 + ENNReal.ofReal (F x ^ 2)) ∂μ := lintegral_mono hle
    _ = 1 + ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ := by
        rw [lintegral_add_left measurable_const]
        simp
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h.lt_top⟩

/-- Under weak convergence `μ_n → μ`, the second moment of a continuous function under `μ` is at
most the supremum of its second moments under the `μ_n` (lower semicontinuity of the integral of a
nonnegative continuous function, from the portmanteau theorem). -/
lemma lintegral_sq_le_of_tendsto [TopologicalSpace.PseudoMetrizableSpace X]
    {μs : ℕ → MeasureTheory.ProbabilityMeasure X} {μ : MeasureTheory.ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {F : X → ℝ} (hF : Continuous F) :
    ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂(μ : Measure X) ≤
      ⨆ n, ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂(μs n : Measure X) := by
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (hF.pow 2) (fun x ↦ sq_nonneg (F x))
    fun G hG ↦ MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ le_iSup
    (fun n ↦ ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂(μs n : Measure X)) n)

/-- For a probability measure with second moment at most `B`, the integral of `F` is within
`B / M` of that of its truncation at level `M > 0`. -/
lemma abs_integral_sub_integral_clamp_le {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}
    (hF : Continuous F) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hμ : ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ ≤ B) {M : ℝ} (hM : 0 < M) :
    |∫ x, F x ∂μ - ∫ x, max (-M) (min (F x) M) ∂μ| ≤ B.toReal / M := by
  have hFi : Integrable F μ := integrable_of_lintegral_sq_ne_top hF (ne_top_of_le_ne_top hB hμ)
  have hGi : Integrable (fun x ↦ max (-M) (min (F x) M)) μ := by
    refine Integrable.of_bound (C := M) (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  rw [← integral_sub hFi hGi, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have hle : ∫⁻ x, ENNReal.ofReal ‖F x - max (-M) (min (F x) M)‖ ∂μ ≤
      B * ENNReal.ofReal (1 / M) := by
    calc ∫⁻ x, ENNReal.ofReal ‖F x - max (-M) (min (F x) M)‖ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (F x ^ 2) * ENNReal.ofReal (1 / M) ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← div_eq_mul_one_div]
          exact ENNReal.ofReal_le_ofReal (abs_sub_clamp_le hM)
      _ = (∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ) * ENNReal.ofReal (1 / M) :=
          lintegral_mul_const _ (by fun_prop)
      _ ≤ B * ENNReal.ofReal (1 / M) := by gcongr
  calc (∫⁻ x, ENNReal.ofReal ‖F x - max (-M) (min (F x) M)‖ ∂μ).toReal
      ≤ (B * ENNReal.ofReal (1 / M)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top) hle
    _ = B.toReal / M := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        ring

/-- **Vitali's theorem under weak convergence.** If `μ_n → μ` weakly and the continuous function
`F` has bounded second moments, `sup_n ∫ F² dμ_n < ∞`, then `∫ F dμ_n → ∫ F dμ`. -/
lemma tendsto_integral_of_lintegral_sq_bdd [TopologicalSpace.PseudoMetrizableSpace X]
    {μs : ℕ → MeasureTheory.ProbabilityMeasure X} {μ : MeasureTheory.ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {F : X → ℝ} (hF : Continuous F)
    (hB : (⨆ n, ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂(μs n : Measure X)) < ⊤) :
    Tendsto (fun n ↦ ∫ x, F x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, F x ∂(μ : Measure X))) := by
  set B := ⨆ n, ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂(μs n : Measure X)
  have hBμ := lintegral_sq_le_of_tendsto hμ hF
  have hBn : ∀ n, ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂(μs n : Measure X) ≤ B := fun n ↦
    le_iSup (fun n ↦ ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂(μs n : Measure X)) n
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := 3 * (B.toReal + 1) / ε
  have hM : 0 < M := by positivity
  have hBM : B.toReal / M < ε / 3 := by
    rw [div_lt_iff₀ hM]
    simp only [M]
    field_simp
    nlinarith [ENNReal.toReal_nonneg (a := B)]
  let G : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max (-M) (min (F x) M), by fun_prop⟩ (2 * M) fun x y ↦ by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith [le_max_left (-M) (min (F x) M), le_max_left (-M) (min (F y) M),
        max_le (by linarith : -M ≤ M) (min_le_right (F x) M),
        max_le (by linarith : -M ≤ M) (min_le_right (F y) M)]
  have hG := (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) G
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hG (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h₁ := abs_integral_sub_integral_clamp_le hF hB.ne (hBn n) hM
  have h₂ := abs_integral_sub_integral_clamp_le hF hB.ne hBμ hM
  have h₃ := hN n hn
  simp only [G, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
    Real.dist_eq] at h₃
  rw [Real.dist_eq]
  have t₁ := abs_sub_le (∫ x, F x ∂(μs n : Measure X))
    (∫ x, max (-M) (min (F x) M) ∂(μs n : Measure X)) (∫ x, F x ∂(μ : Measure X))
  have t₂ := abs_sub_le (∫ x, max (-M) (min (F x) M) ∂(μs n : Measure X))
    (∫ x, max (-M) (min (F x) M) ∂(μ : Measure X)) (∫ x, F x ∂(μ : Measure X))
  rw [abs_sub_comm] at h₂
  linarith

end Incognita.ProbabilityMeasure
