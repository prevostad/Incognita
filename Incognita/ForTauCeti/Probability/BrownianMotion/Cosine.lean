/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForTauCeti.Probability.BrownianMotion.Martingale
public import Mathlib.Probability.Martingale.Basic

/-! # The martingale `e^{θ²t/2} cos(θW_t)` of a filtered Brownian motion

For a pre-Brownian motion `W` relative to a filtration `ℱ` (Tau Ceti's
`IsFilteredPreBrownianReal`) and `θ ∈ ℝ`, the process `e^{θ²t/2} cos(θW_t)`, the real part of the
exponential martingale of parameter `iθ`, is a martingale of mean `1`. It follows from
`cos(θW_t) = cos(θW_s) cos(θ(W_t - W_s)) - sin(θW_s) sin(θ(W_t - W_s))`, the independence of
`W_t - W_s` and `ℱ_s`, and `E cos(θN) = e^{-θ²v/2}`, `E sin(θN) = 0` for `N ~ N(0, v)`.

## Main statements

* `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_exp_mul_cos`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

/-- `E cos(θN) = e^{-θ²v/2}` and `E sin(θN) = 0` for `N ~ N(0, v)`: the real and imaginary parts of
the characteristic function. -/
lemma ProbabilityTheory.integral_cos_sin_gaussianReal (θ : ℝ) (v : ℝ≥0) :
    ∫ x, Real.cos (θ * x) ∂(gaussianReal 0 v) = Real.exp (-(θ ^ 2 * v / 2)) ∧
      ∫ x, Real.sin (θ * x) ∂(gaussianReal 0 v) = 0 := by
  have h := charFun_gaussianReal (μ := 0) (v := v) θ
  rw [charFun_apply_real] at h
  have hc : Integrable (fun x ↦ ((Real.cos (θ * x) : ℝ) : ℂ)) (gaussianReal 0 v) :=
    Integrable.ofReal (Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x ↦ Real.abs_cos_le_one _))
  have hs : Integrable (fun x ↦ ((Real.sin (θ * x) : ℝ) : ℂ) * Complex.I) (gaussianReal 0 v) :=
    (Integrable.ofReal (Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x ↦ Real.abs_sin_le_one _))).mul_const _
  have e : ∀ x : ℝ, Complex.exp (θ * x * Complex.I) =
      ((Real.cos (θ * x) : ℝ) : ℂ) + ((Real.sin (θ * x) : ℝ) : ℂ) * Complex.I := fun x ↦ by
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have e' : Complex.exp (θ * ((0 : ℝ) : ℂ) * Complex.I - v * θ ^ 2 / 2) =
      ((Real.exp (-(θ ^ 2 * v / 2)) : ℝ) : ℂ) := by
    push_cast
    congr 1
    ring
  simp_rw [e] at h
  rw [integral_add hc hs, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    e'] at h
  constructor
  · have h1 := congrArg Complex.re h
    rwa [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      Complex.ofReal_re] at h1
  · have h1 := congrArg Complex.im h
    rwa [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add,
      Complex.ofReal_im] at h1

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- `e^{θ²t/2} cos(θW_t)` is a martingale. -/
lemma martingale_exp_mul_cos (hW : IsFilteredPreBrownianReal ℱ W P) (θ : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (θ ^ 2 * t / 2) * Real.cos (θ * W t ω)) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm : ∀ r : ℝ≥0, Measurable[ℱ r] fun ω ↦ Real.exp (θ ^ 2 * r / 2) * Real.cos (θ * W r ω) :=
    fun r ↦ (Real.measurable_cos.comp ((hW.adapted r).const_mul θ)).const_mul _
  have hbd : ∀ {Z : Ω → ℝ}, Measurable Z → (∀ ω, |Z ω| ≤ 1) → Integrable Z P := fun hZ h ↦
    Integrable.of_bound hZ.aestronglyMeasurable 1 (ae_of_all _ h)
  have hint : ∀ r : ℝ≥0,
      Integrable (fun ω ↦ Real.exp (θ ^ 2 * r / 2) * Real.cos (θ * W r ω)) P := fun r ↦
    (hbd (Real.measurable_cos.comp ((hW.measurable r).const_mul θ))
      fun ω ↦ Real.abs_cos_le_one _).const_mul _
  refine ⟨fun r ↦ (hm r).stronglyMeasurable, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun A _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ ?_)
    (hm s).stronglyMeasurable.aestronglyMeasurable).symm
  have hA' := ℱ.le s A hA
  have h1 : Measurable[ℱ s] (A.indicator fun ω ↦ Real.cos (θ * W s ω)) :=
    (Real.measurable_cos.comp ((hW.adapted s).const_mul θ)).indicator hA
  have h2 : Measurable[ℱ s] (A.indicator fun ω ↦ Real.sin (θ * W s ω)) :=
    (Real.measurable_sin.comp ((hW.adapted s).const_mul θ)).indicator hA
  have hlaw := hW.toIsPreBrownianReal.hasLaw_sub_of_le hst
  obtain ⟨g1, g2⟩ := integral_cos_sin_gaussianReal θ (t - s)
  have k1 : ∫ ω, Real.cos (θ * (W t ω - W s ω)) ∂P = Real.exp (-(θ ^ 2 * (t - s) / 2)) := by
    rw [← NNReal.coe_sub hst, ← g1]
    exact hlaw.integral_comp (f := fun x ↦ Real.cos (θ * x)) (by fun_prop)
  have k2 : ∫ ω, Real.sin (θ * (W t ω - W s ω)) ∂P = 0 := by
    rw [← g2]
    exact hlaw.integral_comp (f := fun x ↦ Real.sin (θ * x)) (by fun_prop)
  have hΔ : Measurable fun ω ↦ θ * (W t ω - W s ω) :=
    ((hW.measurable t).sub (hW.measurable s)).const_mul θ
  have i1 : Integrable (fun ω ↦ A.indicator (fun ω ↦ Real.cos (θ * W s ω)) ω *
      Real.cos (θ * (W t ω - W s ω))) P := by
    refine hbd ((h1.mono (ℱ.le s) le_rfl).mul (Real.measurable_cos.comp hΔ)) fun ω ↦ ?_
    rw [abs_mul, ← one_mul (1 : ℝ)]
    refine mul_le_mul ?_ (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
    by_cases h : ω ∈ A <;> simp [h, Real.abs_cos_le_one]
  have i2 : Integrable (fun ω ↦ A.indicator (fun ω ↦ Real.sin (θ * W s ω)) ω *
      Real.sin (θ * (W t ω - W s ω))) P := by
    refine hbd ((h2.mono (ℱ.le s) le_rfl).mul (Real.measurable_sin.comp hΔ)) fun ω ↦ ?_
    rw [abs_mul, ← one_mul (1 : ℝ)]
    refine mul_le_mul ?_ (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
    by_cases h : ω ∈ A <;> simp [h, Real.abs_sin_le_one]
  have key : ∫ ω in A, Real.cos (θ * W t ω) ∂P =
      Real.exp (-(θ ^ 2 * (t - s) / 2)) * ∫ ω in A, Real.cos (θ * W s ω) ∂P := by
    calc ∫ ω in A, Real.cos (θ * W t ω) ∂P
        = ∫ ω, (A.indicator (fun ω ↦ Real.cos (θ * W s ω)) ω * Real.cos (θ * (W t ω - W s ω)) -
            A.indicator (fun ω ↦ Real.sin (θ * W s ω)) ω * Real.sin (θ * (W t ω - W s ω))) ∂P := by
          rw [← integral_indicator hA']
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          by_cases h : ω ∈ A
          · simp only [Set.indicator_of_mem h]
            rw [← Real.cos_add]
            ring_nf
          · simp [Set.indicator_of_notMem h]
      _ = _ := by
          rw [integral_sub i1 i2,
            hW.integral_mul_comp_sub hst h1 (g := fun x ↦ Real.cos (θ * x)) (by fun_prop),
            hW.integral_mul_comp_sub hst h2 (g := fun x ↦ Real.sin (θ * x)) (by fun_prop), k1, k2,
            integral_indicator hA']
          ring
  rw [integral_const_mul, integral_const_mul, key, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

end TauCeti.Probability.IsFilteredPreBrownianReal
