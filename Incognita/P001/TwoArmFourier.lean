/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Analysis.Fourier.AddCircle
public import Incognita.P001.TwoArmSeries
public import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # P001, `lem:K2-series`: the expansion in the functions `cos(ω_j x)` on `(-b, b)`

The analytic half of the proof of the frozen statement
`Incognita.Statements.P001.twoArm_tc_series` [INC-P001, Lemma `lem:K2-series`]. The functions
`cos(ω_j x)`, `sin(ω_j x)`, `ω_j = (2j + 1)π/(2b)`, `j ≥ 0`, are orthogonal and total on `(-b, b)`:
`e^{iω_n x} = e^{iπx/(2b)} e^{2πi n x/(2b)}`, `n ∈ ℤ`, is the Fourier basis of the period `2b`
multiplied by a function of modulus one. So Parseval's identity pairs a square integrable `f` with
a measure of bounded density by their coefficients (`hasSum_cos_mul_cos_measure`). It is used with
the law of the statistic of the test on the event that it has not reached `±b`.

## Main statements

* `hasSum_cos_mul_cos_measure`:
  `∫ f dν = ∑_j (1/b) (∫_{-b}^b f(x) cos(ω_j x) dx) (∫ cos(ω_j x) dν)`.
* `integral_exp_mul_cos_tcFreq`, `integral_exp_mul_cos_tcFreq_neg`: the coefficients of `e^{μx}` on
  `(-b, b)` and on `(-b, 0)` [INC-P001, proof of Lemma `lem:K2-series`, Step 2].
-/

@[expose] public section

open MeasureTheory Real Set

open scoped ComplexConjugate ENNReal

namespace Incognita.P001

open Incognita.StochasticBandits.TwoArm

variable {b : ℝ}

/-! ### The expansion -/

/-- `e^{-2πi n x/(2b)} e^{-iπx/(2b)} = e^{-i ω x}` with `ω = (2n + 1)π/(2b)`, for `n ∈ ℤ`. -/
lemma fourier_neg_mul_cexp (hb : 0 < b) (n : ℤ) (x : ℝ) :
    (fourier (-n) (x : AddCircle (b - -b)) : ℂ) * Complex.exp (-(π / (2 * b) * x : ℝ) * Complex.I) =
      Complex.exp (-(((2 * n + 1) * π / (2 * b) * x : ℝ)) * Complex.I) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [fourier_coe_apply, ← Complex.exp_add]
  congr 1
  push_cast
  rw [show (b : ℂ) - -b = 2 * b by ring]
  field_simp
  ring

/-- The Fourier coefficients on `(-b, b]` of `f(x) e^{-iπx/(2b)}` are
`(2b)⁻¹ (∫ f cos(ωx) - i ∫ f sin(ωx))`, `ω = (2n + 1)π/(2b)`. -/
lemma fourierCoeffOn_mul_cexp (hb : 0 < b) (hab : -b < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc (-b) b)) (n : ℤ) :
    fourierCoeffOn hab (fun x ↦ (f x : ℂ) * Complex.exp (-(π / (2 * b) * x : ℝ) * Complex.I)) n =
      (2 * b : ℝ)⁻¹ * (((∫ x in Ioc (-b) b, f x * cos ((2 * n + 1) * π / (2 * b) * x) : ℝ) : ℂ) -
        ((∫ x in Ioc (-b) b, f x * sin ((2 * n + 1) * π / (2 * b) * x) : ℝ) : ℂ) * Complex.I) := by
  set ω : ℝ := (2 * n + 1) * π / (2 * b)
  have hc : IntegrableOn (fun x ↦ f x * cos (ω * x)) (Ioc (-b) b) :=
    hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun x ↦ abs_cos_le_one _)
  have hs : IntegrableOn (fun x ↦ f x * sin (ω * x)) (Ioc (-b) b) :=
    hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun x ↦ abs_sin_le_one _)
  have hc' : Integrable (fun x ↦ ((f x * cos (ω * x) : ℝ) : ℂ)) (volume.restrict (Ioc (-b) b)) :=
    Integrable.ofReal hc
  have hs' : Integrable (fun x ↦ ((f x * sin (ω * x) : ℝ) : ℂ) * Complex.I)
      (volume.restrict (Ioc (-b) b)) := (Integrable.ofReal hs).mul_const _
  rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hab.le,
    ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_sub hc' hs', Complex.real_smul]
  congr 1
  · push_cast
    rw [one_div]
    congr 1
    ring
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul]
    rw [mul_left_comm, fourier_neg_mul_cexp hb n x,
      show (2 * n + 1) * π / (2 * b) * x = ω * x from rfl, ← Complex.ofReal_neg, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring

/-- **The expansion in `cos(ω_j x)`** on `(-b, b]`, for two square integrable functions, the second
one orthogonal to the functions `sin(ω_j x)`:
`∫ f q = ∑_j (1/b) (∫ f cos(ω_j x)) (∫ q cos(ω_j x))`. -/
lemma hasSum_cos_mul_cos (hb : 0 < b) {f q : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-b) b)))
    (hq : MemLp q 2 (volume.restrict (Ioc (-b) b)))
    (hsin : ∀ j, ∫ x in Ioc (-b) b, q x * sin (tcFreq b j * x) = 0) :
    HasSum (fun j ↦ 1 / b * ((∫ x in Ioc (-b) b, f x * cos (tcFreq b j * x)) *
      ∫ x in Ioc (-b) b, q x * cos (tcFreq b j * x))) (∫ x in Ioc (-b) b, f x * q x) := by
  have hab : -b < b := by linarith
  set e : ℝ → ℂ := fun x ↦ Complex.exp (-(π / (2 * b) * x : ℝ) * Complex.I) with he
  have hem : Continuous e := by fun_prop
  have hen : ∀ x, ‖e x‖ = 1 := fun x ↦ by
    simp only [he, ← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hL : ∀ {g : ℝ → ℝ}, MemLp g 2 (volume.restrict (Ioc (-b) b)) →
      MemLp (fun x ↦ (g x : ℂ) * e x) 2 (volume.restrict (Ioc (-b) b)) := fun {g} hg ↦
    MemLp.of_le (g := fun x ↦ (g x : ℂ)) hg.ofReal
      (hg.ofReal.aestronglyMeasurable.mul hem.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by rw [norm_mul, hen, mul_one])
  have h := (hasSum_conj_fourierCoeffOn_mul hab (hL hf) (hL hq)).nat_add_neg_add_one
  have h2 := (Complex.hasSum_re h).mul_left (2 * b)
  convert h2 using 1
  · ext j
    have e1 : (2 * ((j : ℤ) : ℝ) + 1) * π / (2 * b) = tcFreq b j := by simp [tcFreq]
    have e2 : (2 * ((-((j : ℤ) + 1) : ℤ) : ℝ) + 1) * π / (2 * b) = -tcFreq b j := by
      simp only [tcFreq]
      push_cast
      ring
    rw [fourierCoeffOn_mul_cexp hb hab (hf.integrable one_le_two),
      fourierCoeffOn_mul_cexp hb hab (hq.integrable one_le_two),
      fourierCoeffOn_mul_cexp hb hab (hf.integrable one_le_two),
      fourierCoeffOn_mul_cexp hb hab (hq.integrable one_le_two), e1, e2]
    simp only [neg_mul, cos_neg, sin_neg, mul_neg, integral_neg, hsin j]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, map_mul, map_sub, Complex.neg_re, Complex.neg_im, Complex.ofReal_neg]
    field_simp
    ring
  · rw [intervalIntegral.integral_of_le hab.le, Complex.real_smul, Complex.re_ofReal_mul]
    have hint : ∀ x, conj ((f x : ℂ) * e x) * ((q x : ℂ) * e x) = ((f x * q x : ℝ) : ℂ) := by
      intro x
      have h1 : conj (e x) * e x = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hen]
        simp
      rw [map_mul, Complex.conj_ofReal]
      push_cast
      linear_combination (f x : ℂ) * q x * h1
    simp_rw [hint]
    rw [integral_complex_ofReal, Complex.ofReal_re]
    field_simp
    ring

/-- **The expansion in `cos(ω_j x)`** for a square integrable function and a measure `ν` on
`(-b, b]` of bounded density, orthogonal to the functions `sin(ω_j x)`:
`∫ f dν = ∑_j (1/b) (∫_{-b}^b f(x) cos(ω_j x) dx) (∫ cos(ω_j x) dν)`. -/
lemma hasSum_cos_mul_cos_measure (hb : 0 < b) {ν : Measure ℝ} [IsFiniteMeasure ν] {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hν : ν ≤ volume.withDensity fun _ ↦ C) (hνs : ν (Ioc (-b) b)ᶜ = 0)
    (hsin : ∀ j, ∫ x, sin (tcFreq b j * x) ∂ν = 0) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-b) b))) :
    HasSum (fun j ↦ 1 / b * ((∫ x in Ioc (-b) b, f x * cos (tcFreq b j * x)) *
      ∫ x, cos (tcFreq b j * x) ∂ν)) (∫ x, f x ∂ν) := by
  have hac : ν ≪ volume :=
    (Measure.absolutelyContinuous_of_le hν).trans (withDensity_absolutelyContinuous _ _)
  set q : ℝ → ℝ := fun x ↦ (ν.rnDeriv volume x).toReal with hq
  have hqm : Measurable q := (ν.measurable_rnDeriv volume).ennreal_toReal
  have hqC : ∀ᵐ x, ‖q x‖ ≤ C.toReal := by
    filter_upwards [Measure.rnDeriv_le_of_le_withDensity hν] with x hx
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hC hx
  have hqL : MemLp q 2 (volume.restrict (Ioc (-b) b)) :=
    MemLp.of_bound hqm.aestronglyMeasurable C.toReal (ae_restrict_of_ae hqC)
  have hres : ν.restrict (Ioc (-b) b) = ν :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hνs)
  have hint : ∀ g : ℝ → ℝ, ∫ x, g x ∂ν = ∫ x in Ioc (-b) b, g x * q x := fun g ↦ by
    conv_lhs => rw [← hres]
    rw [← setIntegral_rnDeriv_smul hac measurableSet_Ioc]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [smul_eq_mul, hq, mul_comm])
  have h := hasSum_cos_mul_cos hb hf hqL fun j ↦ by
    rw [← hsin j, hint]
    simp_rw [mul_comm]
  simp_rw [hint]
  simpa only [mul_comm (q _)] using h

/-! ### The coefficients of `e^{μx}` -/

lemma cos_tcFreq_mul (hb : 0 < b) (j : ℕ) : cos (tcFreq b j * b) = 0 := by
  rw [Real.cos_eq_zero_iff]
  exact ⟨j, by unfold tcFreq; push_cast; field_simp⟩

lemma sin_tcFreq_mul (hb : 0 < b) (j : ℕ) : sin (tcFreq b j * b) = (-1) ^ j := by
  rw [show tcFreq b j * b = j * π + π / 2 by unfold tcFreq; field_simp, sin_add_pi_div_two,
    cos_nat_mul_pi]

/-- A primitive of `e^{μx} cos(ωx)`. -/
lemma hasDerivAt_exp_mul_cos {μ ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    HasDerivAt (fun x ↦ exp (μ * x) * (μ * cos (ω * x) + ω * sin (ω * x)) / (μ ^ 2 + ω ^ 2))
      (exp (μ * x) * cos (ω * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ μ * x) μ x := by simpa using (hasDerivAt_id x).const_mul μ
  have h2 : HasDerivAt (fun x : ℝ ↦ ω * x) ω x := by simpa using (hasDerivAt_id x).const_mul ω
  have := (h1.exp.mul ((h2.cos.const_mul μ).add (h2.sin.const_mul ω))).div_const (μ ^ 2 + ω ^ 2)
  refine this.congr_deriv ?_
  have : μ ^ 2 + ω ^ 2 ≠ 0 := by positivity
  simp only [Pi.add_apply]
  field_simp
  ring

/-- `∫_{-b}^b e^{μx} cos(ω_j x) dx = 2(-1)^j ω_j cosh(μb)/(μ² + ω_j²)`
[INC-P001, proof of Lemma `lem:K2-series`, Step 2]. -/
lemma integral_exp_mul_cos_tcFreq (hb : 0 < b) (μ : ℝ) (j : ℕ) :
    ∫ x in Ioc (-b) b, exp (μ * x) * cos (tcFreq b j * x) =
      2 * (-1) ^ j * tcFreq b j * cosh (μ * b) / (μ ^ 2 + tcFreq b j ^ 2) := by
  rw [← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_exp_mul_cos (tcFreq_pos hb j) x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [mul_neg, cos_neg, sin_neg, cos_tcFreq_mul hb, sin_tcFreq_mul hb, cosh_eq]
  ring

/-- `∫_{-b}^0 e^{μx} cos(ω_j x) dx = (μ + (-1)^j ω_j e^{-μb})/(μ² + ω_j²)`
[INC-P001, proof of Lemma `lem:K2-series`, Step 2]. -/
lemma integral_exp_mul_cos_tcFreq_neg (hb : 0 < b) (μ : ℝ) (j : ℕ) :
    ∫ x in Ioc (-b) 0, exp (μ * x) * cos (tcFreq b j * x) =
      (μ + (-1) ^ j * tcFreq b j * exp (-μ * b)) / (μ ^ 2 + tcFreq b j ^ 2) := by
  rw [← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_exp_mul_cos (tcFreq_pos hb j) x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [mul_neg, cos_neg, sin_neg, cos_tcFreq_mul hb, sin_tcFreq_mul hb, mul_zero, exp_zero,
    cos_zero, sin_zero, neg_mul]
  ring

end Incognita.P001
