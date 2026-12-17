/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Convergence of lower Lebesgue integrals under a bound on the second moments

Vitali's theorem in its simplest form, for functions with values in `[0, ∞]`: on a finite
measure, if `g_n → g` pointwise and `∫⁻ g_n² ≤ C < ∞` for every `n`, then `∫⁻ g_n → ∫⁻ g`. The
lower bound is Fatou's lemma; the upper bound truncates at a level `R`:
`g ≤ min(g, R) + g² / R`, and the truncations converge by dominated convergence.

## Main statements

* `MeasureTheory.tendsto_lintegral_of_lintegral_sq_le`.
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `x ≤ min(x, R) + x² / R` in `[0, ∞]`, for `R ≠ 0`. -/
lemma le_min_add_sq_mul_inv (x : ℝ≥0∞) {R : ℝ≥0∞} (hR : R ≠ 0) :
    x ≤ min x R + x ^ 2 * R⁻¹ := by
  rcases le_or_gt x R with hxR | hxR
  · rw [min_eq_left hxR]
    exact le_self_add
  · have h1 : 1 ≤ x * R⁻¹ := by
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hR) (Or.inl hxR.ne_top), one_mul]
      exact hxR.le
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * (x * R⁻¹) := by gcongr
      _ = x ^ 2 * R⁻¹ := by rw [sq, mul_assoc]
      _ ≤ min x R + x ^ 2 * R⁻¹ := le_add_self

/-- **Vitali's theorem, second moments.** On a finite measure, if `g_n → g` pointwise and
`∫⁻ g_n² ≤ C < ∞` for every `n`, then `∫⁻ g_n → ∫⁻ g`. -/
lemma tendsto_lintegral_of_lintegral_sq_le [IsFiniteMeasure μ] {g : ℕ → α → ℝ≥0∞}
    {f : α → ℝ≥0∞} (hg : ∀ n, Measurable (g n))
    (hlim : ∀ a, Tendsto (fun n ↦ g n a) atTop (𝓝 (f a))) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hsq : ∀ n, ∫⁻ a, g n a ^ 2 ∂μ ≤ C) :
    Tendsto (fun n ↦ ∫⁻ a, g n a ∂μ) atTop (𝓝 (∫⁻ a, f a ∂μ)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · calc ∫⁻ a, f a ∂μ = ∫⁻ a, liminf (fun n ↦ g n a) atTop ∂μ :=
          lintegral_congr fun a ↦ (hlim a).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ a, g n a ∂μ) atTop := lintegral_liminf_le hg
  · -- for every level `R = k + 1`, `limsup ≤ ∫⁻ f + C / R`
    have hR : ∀ k : ℕ, limsup (fun n ↦ ∫⁻ a, g n a ∂μ) atTop ≤
        ∫⁻ a, f a ∂μ + C * ((k : ℝ≥0∞) + 1)⁻¹ := by
      intro k
      set R : ℝ≥0∞ := (k : ℝ≥0∞) + 1
      have hR0 : R ≠ 0 := by simp [R]
      have hRtop : R ≠ ∞ := by simp [R]
      have hle : ∀ n, ∫⁻ a, g n a ∂μ ≤ ∫⁻ a, min (g n a) R ∂μ + C * R⁻¹ := fun n ↦ by
        calc ∫⁻ a, g n a ∂μ ≤ ∫⁻ a, (min (g n a) R + g n a ^ 2 * R⁻¹) ∂μ :=
              lintegral_mono fun a ↦ le_min_add_sq_mul_inv _ hR0
          _ = ∫⁻ a, min (g n a) R ∂μ + (∫⁻ a, g n a ^ 2 ∂μ) * R⁻¹ := by
              rw [lintegral_add_left ((hg n).min measurable_const),
                lintegral_mul_const _ ((hg n).pow_const 2)]
          _ ≤ ∫⁻ a, min (g n a) R ∂μ + C * R⁻¹ := by gcongr; exact hsq n
      have hdom : Tendsto (fun n ↦ ∫⁻ a, min (g n a) R ∂μ) atTop
          (𝓝 (∫⁻ a, min (f a) R ∂μ)) :=
        tendsto_lintegral_of_dominated_convergence (fun _ ↦ R)
          (fun n ↦ (hg n).min measurable_const)
          (fun n ↦ Eventually.of_forall fun a ↦ min_le_right _ _)
          (by simp [lintegral_const, ENNReal.mul_ne_top hRtop (measure_ne_top μ _)])
          (Eventually.of_forall fun a ↦ (hlim a).min tendsto_const_nhds)
      calc limsup (fun n ↦ ∫⁻ a, g n a ∂μ) atTop
          ≤ limsup (fun n ↦ ∫⁻ a, min (g n a) R ∂μ + C * R⁻¹) atTop :=
            limsup_le_limsup (Eventually.of_forall hle)
        _ = ∫⁻ a, min (f a) R ∂μ + C * R⁻¹ := (hdom.add tendsto_const_nhds).limsup_eq
        _ ≤ ∫⁻ a, f a ∂μ + C * R⁻¹ := by
            gcongr with a
            exact min_le_left _ _
    have hzero : Tendsto (fun k : ℕ ↦ ∫⁻ a, f a ∂μ + C * ((k : ℝ≥0∞) + 1)⁻¹) atTop
        (𝓝 (∫⁻ a, f a ∂μ)) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using this
      simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul h1 (Or.inr hC))
    exact ge_of_tendsto' hzero hR

end MeasureTheory
