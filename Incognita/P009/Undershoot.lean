/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LogInequalities
public import Incognita.P009.FejerMajorant
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.CharacteristicFunction

/-! # P009, `lem:mills`(b): the Laplace transform of the undershoot of a sum

`integral_exp_undershoot_le`: for `S_n` the sum of `n` i.i.d. variables of variance at least `v` and
of third absolute central moment at most `ρ`, for all `γ > 0` and `b`,

`E[e^{-γ (b - S_n)} 1{S_n < b}] ≤ e/(e-1) (1/(γ √(2π v n)) + 2 · 0.4748 ρ / (v^{3/2} √n))`.

The paper cuts `(-∞, b)` in intervals of length `1/γ` and uses the Berry–Esseen inequality with
Shevtsova's constant `0.4748` [INC-P009, proof of Lemma `lem:mills`(b)], which is in none of the
dependencies. The proof here does not use it: it bounds the exponential by a sum of translates of
the Fejér kernel `sinc²` whose transform vanishes outside `[-τ, τ]`, `τ = 2.4 v / ρ`
(`exp_mul_le_tsum_sinc_sq`), the mean of each kernel by the characteristic function
(`integral_sinc_sq_le`), and the characteristic function near the origin by the first moments
(`sq_norm_charFun_le`). The constants obtained, `3.6 / (1.82 π) = 0.6297` and `1.5`, are below those
of the statement, `0.6311` and `1.5022`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace Incognita.P009

section Kernel

/-- The Fejér kernel is the cosine transform of the triangle:
`∫_0^τ (1 - t/τ) cos (t y) dt = (τ/2) sinc² (τ y / 2)`. -/
lemma integral_triangle_mul_cos {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    ∫ t in (0 : ℝ)..τ, (1 - t / τ) * cos (t * y) = τ / 2 * sinc (τ * y / 2) ^ 2 := by
  have hint : IntervalIntegrable (fun t ↦ (1 - t / τ) * cos (t * y)) volume 0 τ :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rcases eq_or_ne y 0 with rfl | hy
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ)
      (f := fun t ↦ t - t ^ 2 / (2 * τ)) (f' := fun t ↦ (1 - t / τ) * cos (t * 0)) (fun t _ ↦ by
        convert! (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const (2 * τ)) using 1
        simp only [mul_zero, cos_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp) hint
    rw [h]
    simp only [mul_zero, zero_div, sinc_zero]
    field_simp
    ring
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ)
      (f := fun t ↦ (1 - t / τ) * (sin (t * y) / y) - cos (t * y) / (τ * y ^ 2))
      (f' := fun t ↦ (1 - t / τ) * cos (t * y)) (fun t _ ↦ by
        have h1 : HasDerivAt (fun t ↦ t * y) y t := by simpa using (hasDerivAt_id t).mul_const y
        convert! ((((hasDerivAt_id t).div_const τ).const_sub 1).mul (h1.sin.div_const y)).sub
          (h1.cos.div_const (τ * y ^ 2)) using 1
        simp only [id]
        field_simp
        ring) hint
    rw [h, sinc_of_ne_zero (by positivity)]
    have h2 : cos (τ * y) = 1 - 2 * sin (τ * y / 2) ^ 2 := by
      have := cos_two_mul (τ * y / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      rw [this, cos_sq']
      ring
    simp only [h2, div_self hτ.ne', zero_mul, sin_zero, cos_zero, zero_div]
    field_simp
    ring

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The real form of the characteristic function: with `C = ∫ cos (t x) dμ` and
`S = ∫ sin (t x) dμ`, `|φ_μ(t)|² = C² + S²` and
`∫ cos (t (x - c)) dμ = C cos (t c) + S sin (t c)`. -/
private lemma sq_norm_charFun_eq_and (t : ℝ) :
    ‖charFun μ t‖ ^ 2 = (∫ x, cos (t * x) ∂μ) ^ 2 + (∫ x, sin (t * x) ∂μ) ^ 2 ∧
      ∀ c, ∫ x, cos (t * (x - c)) ∂μ =
        (∫ x, cos (t * x) ∂μ) * cos (t * c) + (∫ x, sin (t * x) ∂μ) * sin (t * c) := by
  have hc : Integrable (fun x ↦ cos (t * x)) μ := (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ abs_cos_le_one _)
  have hs : Integrable (fun x ↦ sin (t * x)) μ := (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ abs_sin_le_one _)
  constructor
  · have hφ : charFun μ t = ((∫ x, cos (t * x) ∂μ : ℝ) : ℂ) +
        ((∫ x, sin (t * x) ∂μ : ℝ) : ℂ) * Complex.I := by
      rw [charFun_apply_real, ← integral_complex_ofReal, ← integral_complex_ofReal,
        ← integral_mul_const, ← integral_add hc.ofReal (hs.ofReal.mul_const _)]
      congr 1
      funext x
      rw [show (t : ℂ) * x * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hφ, Complex.sq_norm, Complex.normSq_add_mul_I]
  · intro c
    simp_rw [mul_sub, cos_sub]
    rw [integral_add (hc.mul_const _) (hs.mul_const _), integral_mul_const, integral_mul_const]

/-- `∫ cos (t (x - c)) dμ(x) ≤ |φ_μ(t)|`. -/
private lemma integral_cos_le_norm_charFun (t c : ℝ) :
    ∫ x, cos (t * (x - c)) ∂μ ≤ ‖charFun μ t‖ := by
  obtain ⟨h1, h2⟩ := sq_norm_charFun_eq_and (μ := μ) t
  rw [h2]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1]
  nlinarith [sq_nonneg ((∫ x, cos (t * x) ∂μ) * sin (t * c) - (∫ x, sin (t * x) ∂μ) * cos (t * c)),
    sin_sq_add_cos_sq (t * c)]

/-- **Fejér smoothing**: `∫ sinc² (τ (x - c) / 2) dμ(x) ≤ (2/τ) ∫_0^τ (1 - t/τ) |φ_μ(t)| dt`. -/
lemma integral_sinc_sq_le {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    ∫ x, sinc (τ * (x - c) / 2) ^ 2 ∂μ ≤
      2 / τ * ∫ t in (0 : ℝ)..τ, (1 - t / τ) * ‖charFun μ t‖ := by
  have h1 : ∀ x, sinc (τ * (x - c) / 2) ^ 2 =
      2 / τ * ∫ t in (0 : ℝ)..τ, (1 - t / τ) * cos (t * (x - c)) := fun x ↦ by
    rw [integral_triangle_mul_cos hτ]
    field_simp
  simp_rw [h1]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← intervalIntegral_integral_swap (f := fun t x ↦ (1 - t / τ) * cos (t * (x - c)))]
  · refine intervalIntegral.integral_mono_on hτ.le ?_ ?_ fun t ht ↦ ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      simp_rw [integral_const_mul]
      refine Continuous.mul (by fun_prop) ?_
      exact continuous_of_dominated (bound := fun _ ↦ 1) (fun t ↦ by fun_prop)
        (fun t ↦ Filter.Eventually.of_forall fun x ↦ abs_cos_le_one _) (integrable_const _)
        (Filter.Eventually.of_forall fun x ↦ by fun_prop)
    · exact Continuous.intervalIntegrable
        (Continuous.mul (by fun_prop) (continuous_charFun.norm)) _ _
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_cos_le_norm_charFun t c)
        (sub_nonneg.mpr ((div_le_one hτ).mpr ht.2))
  · have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc 0 τ)) := by
      rw [Set.uIoc_of_le hτ.le]; infer_instance
    have hae : ∀ᵐ t ∂volume.restrict (Set.uIoc 0 τ), t ∈ Set.Ioc 0 τ := by
      rw [Set.uIoc_of_le hτ.le]; exact ae_restrict_mem measurableSet_Ioc
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    have := Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.uIoc 0 τ)) (ν := μ)
      |>.ae hae
    filter_upwards [this] with p hp
    have h2 : p.1 / τ ≤ 1 := (div_le_one hτ).mpr hp.2
    have h3 : 0 ≤ p.1 / τ := div_nonneg hp.1.le hτ.le
    rw [Function.uncurry_def, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)).trans (by linarith)

/-- **The characteristic function near the origin**: for a law `μ` of mean `m`, variance `v` and
third absolute central moment `ρ`, `|φ_μ(t)|² ≤ 1 - v t² + (2/5) ρ |t|³`. The bound of the cosine
(`cos_le_one_sub_add_cube`) and `|x - y|³ ≤ (|x| + |y|) (x - y)²`, for the centred variables, are
integrated in `x`, then in `y`. -/
lemma sq_norm_charFun_le (h3 : MemLp id 3 μ) {m : ℝ} (hm : ∫ x, x ∂μ = m) (t : ℝ) :
    ‖charFun μ t‖ ^ 2 ≤ 1 - (∫ x, (x - m) ^ 2 ∂μ) * t ^ 2 +
      2 / 5 * (∫ x, |x - m| ^ 3 ∂μ) * |t| ^ 3 := by
  -- the moments
  have hc : MemLp (fun x ↦ x - m) 3 μ := h3.sub (memLp_const m)
  have i1 : Integrable (fun x ↦ x - m) μ := hc.integrable (by norm_num)
  have ia : Integrable (fun x ↦ |x - m|) μ := i1.abs
  have i2 : Integrable (fun x ↦ (x - m) ^ 2) μ := (hc.mono_exponent (by norm_num)).integrable_sq
  have is : Integrable (fun x ↦ (x - m) * |x - m|) μ := i2.mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ by simp [← sq])
  have i3 : Integrable (fun x ↦ |x - m| ^ 3) μ := by
    simpa using hc.integrable_norm_pow (p := 3) (by norm_num)
  have hz : ∫ x, (x - m) ∂μ = 0 := by
    have : Integrable (fun x : ℝ ↦ x) μ := h3.integrable (by norm_num)
    rw [integral_sub this (integrable_const _)]
    simp [hm]
  set v := ∫ x, (x - m) ^ 2 ∂μ with hv
  set ρ := ∫ x, |x - m| ^ 3 ∂μ with hρ
  set a := ∫ x, |x - m| ∂μ with ha
  set s := ∫ x, (x - m) * |x - m| ∂μ with hs
  have hL : ∀ c₀ c₁ c₂ c₃ c₄ c₅ : ℝ, Integrable (fun x ↦ c₀ + c₁ * (x - m) + c₂ * (x - m) ^ 2 +
      c₃ * |x - m| + c₄ * ((x - m) * |x - m|) + c₅ * |x - m| ^ 3) μ ∧
      ∫ x, (c₀ + c₁ * (x - m) + c₂ * (x - m) ^ 2 + c₃ * |x - m| + c₄ * ((x - m) * |x - m|) +
        c₅ * |x - m| ^ 3) ∂μ = c₀ + c₂ * v + c₃ * a + c₄ * s + c₅ * ρ := by
    intro c₀ c₁ c₂ c₃ c₄ c₅
    refine ⟨by fun_prop, ?_⟩
    rw [integral_add (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
      integral_add (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
      integral_add (by fun_prop) (by fun_prop)]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul, hz, mul_zero, add_zero,
      ← hv, ← hρ, ← ha, ← hs]
  -- `v a ≤ ρ`
  have hva : v * a ≤ ρ := by
    have h1 : ∀ y, 0 ≤ ρ + 0 * (y - m) + (-a) * (y - m) ^ 2 + (-v) * |y - m| +
        0 * ((y - m) * |y - m|) + 1 * |y - m| ^ 3 := fun y ↦ by
      have h2 := (hL (|y - m| ^ 3) 0 (-|y - m|) (-(y - m) ^ 2) 0 1).2 ▸ integral_nonneg fun x ↦ by
        have h3 : 0 ≤ (|x - m| + |y - m|) * (|x - m| - |y - m|) ^ 2 := by positivity
        simp only [Pi.zero_apply, ← sq_abs (x - m), ← sq_abs (y - m)]
        linarith
      linarith
    have h2 := (hL ρ 0 (-a) (-v) 0 1).2 ▸ integral_nonneg h1
    linarith
  set T := |t| ^ 3 / 10 with hT
  have hT0 : 0 ≤ T := by positivity
  -- the integral in `x`
  obtain ⟨e1, e2⟩ := sq_norm_charFun_eq_and (μ := μ) t
  have hx : ∀ y, (∫ x, cos (t * x) ∂μ) * cos (t * y) + (∫ x, sin (t * x) ∂μ) * sin (t * y) ≤
      (1 - t ^ 2 / 2 * v + T * ρ) + (-2 * T * s) * (y - m) + (T * a - t ^ 2 / 2) * (y - m) ^ 2 +
        T * v * |y - m| + 0 * ((y - m) * |y - m|) + T * |y - m| ^ 3 := fun y ↦ by
    obtain ⟨h1, h2⟩ := hL (1 - t ^ 2 / 2 * (y - m) ^ 2 + T * |y - m| ^ 3)
      (t ^ 2 * (y - m) - 2 * T * ((y - m) * |y - m|)) (T * |y - m| - t ^ 2 / 2) (T * (y - m) ^ 2)
      (-2 * T * (y - m)) T
    rw [← e2]
    refine (integral_mono ((integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ abs_cos_le_one _)) h1 fun x ↦ ?_).trans
        (le_of_eq (h2.trans (by ring)))
    refine (cos_le_one_sub_add_cube _).trans ?_
    have h3 : |x - y| ^ 3 ≤ (|x - m| + |y - m|) * (x - y) ^ 2 := by
      have := abs_sub (x - m) (y - m)
      rw [sub_sub_sub_cancel_right] at this
      rw [pow_succ', sq_abs]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h3 hT0
    rw [abs_mul, mul_pow, mul_pow, show |t| ^ 3 = 10 * T by rw [hT]; ring]
    linear_combination h4 + (-T * |x - m|) * sq_abs (x - m) + (-T * |y - m|) * sq_abs (y - m)
  -- the integral in `y`
  obtain ⟨h1, h2⟩ := hL (1 - t ^ 2 / 2 * v + T * ρ) (-2 * T * s) (T * a - t ^ 2 / 2) (T * v) 0 T
  have ic : Integrable (fun x ↦ cos (t * x)) μ := (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ abs_cos_le_one _)
  have iS : Integrable (fun x ↦ sin (t * x)) μ := (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ abs_sin_le_one _)
  have h5 := (integral_mono ((ic.const_mul _).add (iS.const_mul _)) h1 hx).trans_eq h2
  rw [integral_add' (ic.const_mul _) (iS.const_mul _), integral_const_mul, integral_const_mul] at h5
  rw [e1]
  have := mul_le_mul_of_nonneg_left hva hT0
  rw [show |t| ^ 3 = 10 * T by rw [hT]; ring]
  linarith

end Kernel

section Integral

/-- For `0 ≤ s ≤ S`, `S > 0`: `(1 - s/S) e^{-(s²/2) (1 - 0.96 s/S)} ≤ e^{-s²/50 - 1} / (0.48 s²)`
(from `y e^{-y} ≤ e^{-1}` at `y = 0.48 s² (1 - s/S)`). -/
private lemma triangle_mul_exp_le_tail {s x : ℝ} (hs : 0 < s) :
    (1 - x) * exp (-(s ^ 2 / 2 * (1 - 0.96 * x))) ≤
      exp (-(s ^ 2 / 50)) * (25 / (12 * exp 1)) * (1 / s ^ 2) := by
  set y := 0.48 * s ^ 2 * (1 - x) with hy
  have h2 : (1 - x) = y * (25 / 12) * (1 / s ^ 2) := by rw [hy]; field_simp; ring
  have h3 : exp (-(s ^ 2 / 2 * (1 - 0.96 * x))) = exp (-(s ^ 2 / 50)) * exp (-y) := by
    rw [← exp_add, hy]; congr 1; ring
  have h5 : y * exp (-y) ≤ (exp 1)⁻¹ := exp_neg 1 ▸ mul_exp_neg_le_exp_neg_one y
  calc (1 - x) * exp (-(s ^ 2 / 2 * (1 - 0.96 * x)))
      = exp (-(s ^ 2 / 50)) * (25 / 12) * (1 / s ^ 2) * (y * exp (-y)) := by
        rw [h3]; nth_rewrite 1 [h2]; ring
    _ ≤ exp (-(s ^ 2 / 50)) * (25 / 12) * (1 / s ^ 2) * (exp 1)⁻¹ := by gcongr
    _ = _ := by field_simp

/-- `e^{-u} ≤ 1 - u + u²/2 - u³/6 + u⁴/24` for `u ≥ 0`. -/
private lemma exp_neg_le_taylor_four {u : ℝ} (hu : 0 ≤ u) :
    exp (-u) ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y ↦ exp (-y)) (-exp (-y)) y := fun y ↦ by
    simpa using (hasDerivAt_neg y).exp
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ exp (-x) - (1 - x) := fun x _ ↦ by
    linarith [add_one_le_exp (-x)]
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - x + x ^ 2 / 2 - exp (-x) := fun x ↦
    nonneg_of_hasDerivAt (f := fun x ↦ 1 - x + x ^ 2 / 2 - exp (-x)) (by simp) (fun x ↦ by
      convert! (((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub (hd x)
        using 1
      norm_num; ring) h1
  have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6) := fun x ↦
    nonneg_of_hasDerivAt (f := fun x ↦ exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) (by simp)
      (fun x ↦ by
      convert! (hd x).sub ((((hasDerivAt_id x).const_sub 1).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)) using 1
      norm_num; ring) h2
  have h4 : 0 ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - exp (-u) :=
    nonneg_of_hasDerivAt (f := fun x ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - exp (-x))
      (by simp) (fun x ↦ by
        convert! ((((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub
          ((hasDerivAt_pow 3 x).div_const 6) |>.add ((hasDerivAt_pow 4 x).div_const 24)).sub
          (hd x) using 1
        norm_num; ring) h3 hu
  linarith

/-- `∫_a^b ds / s² = 1/a - 1/b` for `0 < a ≤ b`. -/
private lemma integral_one_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ 1 / s ^ 2) volume a b ∧
      ∫ s in a..b, 1 / s ^ 2 = 1 / a - 1 / b := by
  have hpos : ∀ s ∈ Set.uIcc a b, s ≠ 0 := fun s hs ↦ by
    rw [Set.uIcc_of_le hab] at hs; exact (ha.trans_le hs.1).ne'
  have hint : IntervalIntegrable (fun s : ℝ ↦ 1 / s ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop)
      fun s hs ↦ pow_ne_zero 2 (hpos s hs))
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -s⁻¹) (fun s hs ↦ by
    convert! (hasDerivAt_inv (hpos s hs)).neg using 1
    simp) hint]
  simp only [one_div]
  ring

/-- For every `S > 0`, `∫_0^S (1 - s/S) e^{-(s²/2) (1 - 0.96 s/S)} ds ≤ 3/2`: the integrand is at
most `e^{-s²/2}` on `[0, 1.44]`, where `0.48 s² ≤ 1`, and at most `e^{-s²/50 - 1} / (0.48 s²)`
everywhere. -/
lemma integral_triangle_mul_exp_le {S : ℝ} (hS : 0 < S) :
    ∫ s in (0 : ℝ)..S, (1 - s / S) * exp (-(s ^ 2 / 2 * (1 - 0.96 * (s / S)))) ≤ 3 / 2 := by
  set f : ℝ → ℝ := fun s ↦ (1 - s / S) * exp (-(s ^ 2 / 2 * (1 - 0.96 * (s / S)))) with hf
  have hfc : Continuous f := by fun_prop
  set F : ℝ → ℝ := (Set.Iic S).indicator f with hF
  have hFi : ∀ a b, IntervalIntegrable F volume a b := fun a b ↦ by
    rw [intervalIntegrable_iff]
    exact ((hfc.intervalIntegrable a b).def').indicator measurableSet_Iic
  have hF0 : ∀ s, 0 ≤ s → 0 ≤ F s := fun s hs ↦ by
    refine Set.indicator_nonneg (fun s hs ↦ ?_) s
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one hS).mpr hs)) (exp_pos _).le
  -- the two pointwise bounds
  have hA : ∀ s ∈ Set.Icc (0 : ℝ) 1.44, F s ≤
      1 - s ^ 2 / 2 + s ^ 4 / 8 - s ^ 6 / 48 + s ^ 8 / 384 := fun s hs ↦ by
    have hT := exp_neg_le_taylor_four (u := s ^ 2 / 2) (by positivity)
    have hT' : exp (-(s ^ 2 / 2)) ≤ 1 - s ^ 2 / 2 + s ^ 4 / 8 - s ^ 6 / 48 + s ^ 8 / 384 := by
      refine hT.trans (le_of_eq ?_); ring
    refine le_trans ?_ hT'
    by_cases h : s ∈ Set.Iic S
    · rw [hF, Set.indicator_of_mem h, hf]
      set x := s / S with hx
      have hx0 : 0 ≤ x := div_nonneg hs.1 hS.le
      have hs2 : 0.48 * s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      calc (1 - x) * exp (-(s ^ 2 / 2 * (1 - 0.96 * x)))
          ≤ exp (-x) * exp (-(s ^ 2 / 2 * (1 - 0.96 * x))) := by
            gcongr; linarith [add_one_le_exp (-x)]
        _ ≤ exp (-(s ^ 2 / 2)) := by
            rw [← exp_add, exp_le_exp]
            nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hs2)]
    · rw [hF, Set.indicator_of_notMem h]; exact (exp_pos _).le
  have hB : ∀ a b E, 0 < a → a ≤ b → exp (-(a ^ 2 / 50)) ≤ E → ∫ s in a..b, F s ≤
      E * 0.7665 * (1 / a - 1 / b) := fun a b E ha hab hE ↦ by
    obtain ⟨h1, h2⟩ := integral_one_div_sq ha hab
    have hE0 : 0 < E := (exp_pos _).trans_le hE
    have he : 25 / (12 * exp 1) ≤ 0.7665 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [exp_one_gt_d9]
    rw [← h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hFi _ _) (h1.const_mul _) fun s hs ↦ ?_
    have hs0 := ha.trans_le hs.1
    by_cases h : s ∈ Set.Iic S
    · rw [hF, Set.indicator_of_mem h]
      refine (triangle_mul_exp_le_tail hs0).trans ?_
      have h3 : exp (-(s ^ 2 / 50)) ≤ E := le_trans (by gcongr; exact hs.1) hE
      gcongr
    · rw [hF, Set.indicator_of_notMem h]; positivity
  -- extension to `[0, M]`
  set M := max S 7 with hM
  have hM7 : 7 ≤ M := le_max_right _ _
  have e1 : ∫ s in (0 : ℝ)..S, f s = ∫ s in (0 : ℝ)..S, F s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hS.le] at hs
    exact (Set.indicator_of_mem (show s ∈ Set.Iic S from hs.2) f).symm
  have e2 : ∫ s in (0 : ℝ)..S, F s ≤ ∫ s in (0 : ℝ)..M, F s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hFi 0 S) (hFi S M)]
    have := intervalIntegral.integral_nonneg (le_max_left S 7 : S ≤ M)
      (f := F) (μ := volume) fun s hs ↦ hF0 s (hS.le.trans hs.1)
    linarith
  have e3 : ∫ s in (0 : ℝ)..M, F s = (∫ s in (0 : ℝ)..1.44, F s) + (∫ s in (1.44 : ℝ)..3, F s) +
      (∫ s in (3 : ℝ)..7, F s) + ∫ s in (7 : ℝ)..M, F s := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFi _ _) (hFi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hFi _ _) (hFi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hFi _ _) (hFi _ _)]
  have b1 : ∫ s in (0 : ℝ)..1.44, F s ≤ 1.0668 := by
    refine (intervalIntegral.integral_mono_on (by norm_num) (hFi _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hA).trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 40 - s ^ 7 / 336 + s ^ 9 / 3456) (fun s _ ↦ by
        convert! ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 40)).sub ((hasDerivAt_pow 7 s).div_const 336)).add
          ((hasDerivAt_pow 9 s).div_const 3456) using 1
        norm_num; ring) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have b2 := hB 1.44 3 0.9595 (by norm_num) (by norm_num)
    ((exp_neg_le_taylor_four (by norm_num)).trans (by norm_num))
  have b3 := hB 3 7 0.8353 (by norm_num) (by norm_num)
    ((exp_neg_le_taylor_four (by norm_num)).trans (by norm_num))
  have b4 := hB 7 M 0.382 (by norm_num) hM7
    ((exp_neg_le_taylor_four (by norm_num)).trans (by norm_num))
  have hMi : 0 ≤ 1 / M := by positivity
  rw [e1]
  refine e2.trans ?_
  rw [e3]
  linarith

end Integral

variable {P : Measure ℝ} [IsProbabilityMeasure P] {m v ρ : ℝ} {Ω' : Type*} [MeasurableSpace Ω']
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ℕ → Ω' → ℝ}

/-- `|φ(t)|^n ≤ e^{-(κ t)² / 2 · (1 - 0.96 t / τ)}` for `t ≥ 0`, `κ = √(n v)` and
`τ = 2.4 v / ρ`. -/
private lemma norm_charFun_pow_le (h3 : MemLp id 3 P) (hm : ∫ x, x ∂P = m)
    (hv0 : 0 < v) (hv : v ≤ ∫ x, (x - m) ^ 2 ∂P) (hρ : ∫ x, |x - m| ^ 3 ∂P ≤ ρ)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖charFun P t‖ ^ n ≤ exp (-((√(n * v) * t) ^ 2 / 2 * (1 - 0.96 * (t / (2.4 * v / ρ))))) := by
  have h1 : ‖charFun P t‖ ^ 2 ≤ exp (-(v * t ^ 2 * (1 - 0.96 * (t / (2.4 * v / ρ))))) := by
    refine (sq_norm_charFun_le h3 hm t).trans (le_trans ?_ (add_one_le_exp _))
    have h2 : v * t ^ 2 ≤ (∫ x, (x - m) ^ 2 ∂P) * t ^ 2 := by gcongr
    have h4 : (∫ x, |x - m| ^ 3 ∂P) * |t| ^ 3 ≤ ρ * t ^ 3 := by rw [abs_of_nonneg ht]; gcongr
    have h5 : v * t ^ 2 * (1 - 0.96 * (t / (2.4 * v / ρ))) = v * t ^ 2 - 2 / 5 * (ρ * t ^ 3) := by
      field_simp; ring
    rw [h5]
    linarith
  refine (pow_le_pow_iff_left₀ (by positivity) (exp_pos _).le two_ne_zero).mp ?_
  rw [← pow_mul, mul_comm n 2, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h1 n).trans (le_of_eq ?_)
  rw [← exp_natCast_mul, ← exp_natCast_mul, mul_pow, sq_sqrt (by positivity)]
  congr 1
  push_cast
  ring

/-- The mean of a Fejér kernel at the sum of `n` i.i.d. variables: with `τ = 2.4 v / ρ`,
`E sinc² (τ (S_n - c) / 2) ≤ 3 / (τ √(n v))`. -/
private lemma integral_sinc_sq_sum_le (h3 : MemLp id 3 P) (hm : ∫ x, x ∂P = m)
    (hv0 : 0 < v) (hv : v ≤ ∫ x, (x - m) ^ 2 ∂P) (hρ0 : 0 < ρ) (hρ : ∫ x, |x - m| ^ 3 ∂P ≤ ρ)
    (hY : ∀ i, HasLaw (Y i) P P') (hYind : iIndepFun Y P') {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    ∫ x, sinc (2.4 * v / ρ * (x - c) / 2) ^ 2 ∂(P'.map fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) ≤
      3 / (2.4 * v / ρ * √(n * v)) := by
  have hYm : ∀ i, AEMeasurable (Y i) P' := fun i ↦ (hY i).aemeasurable
  have hSm : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) P' :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hYm i
  have := (Measure.isProbabilityMeasure_map_iff hSm).mpr ‹_›
  set τ := 2.4 * v / ρ with hτ
  have hτ0 : 0 < τ := by positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set κ := √(n * v) with hκ
  have hκ0 : 0 < κ := by positivity
  have hφ : ∀ t, ‖charFun (P'.map fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) t‖ = ‖charFun P t‖ ^ n := by
    intro t
    rw [(hYind.restrict _).charFun_map_fun_finsetSum_eq_prod fun i _ ↦ hYm i, Finset.prod_apply,
      norm_prod]
    simp [(hY _).map_eq]
  refine (integral_sinc_sq_le hτ0 c).trans ?_
  simp_rw [hφ]
  set G : ℝ → ℝ := fun s ↦ (1 - s / (κ * τ)) * exp (-(s ^ 2 / 2 * (1 - 0.96 * (s / (κ * τ)))))
    with hG
  have hle : ∫ t in (0 : ℝ)..τ, (1 - t / τ) * ‖charFun P t‖ ^ n ≤
      ∫ t in (0 : ℝ)..τ, G (κ * t) := by
    refine intervalIntegral.integral_mono_on hτ0.le ?_ ?_ fun t ht ↦ ?_
    · exact Continuous.intervalIntegrable
        (Continuous.mul (by fun_prop) (continuous_charFun.norm.pow n)) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · have h1 : κ * t / (κ * τ) = t / τ := by field_simp
      simp only [hG, h1]
      exact mul_le_mul_of_nonneg_left (norm_charFun_pow_le h3 hm hv0 hv hρ n ht.1)
        (sub_nonneg.mpr ((div_le_one hτ0).mpr ht.2))
  have hJ := integral_triangle_mul_exp_le (S := κ * τ) (by positivity)
  rw [intervalIntegral.integral_comp_mul_left _ hκ0.ne', mul_zero, smul_eq_mul] at hle
  calc 2 / τ * ∫ t in (0 : ℝ)..τ, (1 - t / τ) * ‖charFun P t‖ ^ n
      ≤ 2 / τ * (κ⁻¹ * (3 / 2)) := by
        gcongr
        exact hle.trans (by gcongr)
    _ = _ := by field_simp

/-- The numerical comparison of the constants: `3.6 / (1.82 π) ≤ e/(e-1) / √(2π)` and
`1.5 ≤ e/(e-1) · 2 · 0.4748`. -/
private lemma undershoot_constants :
    3.6 / (1.82 * π) ≤ exp 1 / (exp 1 - 1) * (1 / √(2 * π)) ∧
      1.5 ≤ exp 1 / (exp 1 - 1) * (2 * 0.4748) := by
  have he := exp_one_lt_d9
  have he' := exp_one_gt_d9
  have hE : 1.58197 ≤ exp 1 / (exp 1 - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  refine ⟨?_, by linarith⟩
  have hs : √(2 * π) ≤ 2.50664 := by
    rw [sqrt_le_left (by norm_num)]
    linarith [pi_lt_d6]
  calc 3.6 / (1.82 * π) ≤ 1.58197 * (1 / 2.50664) := by
        rw [div_le_iff₀ (by positivity)]
        linarith [pi_gt_d6]
    _ ≤ _ := by gcongr

/-- **The Laplace transform of the undershoot** of a sum of `n` i.i.d. variables of mean `m`, of
variance at least `v > 0` and of third absolute central moment at most `ρ`: for `γ > 0` and
`b ∈ ℝ`, `E[e^{-γ (b - S_n)} 1{S_n < b}] ≤ e/(e-1) (1/(γ √(2πv) √n) + 2 · 0.4748 ρ / (v √v √n))`. -/
lemma integral_exp_undershoot_le (h3 : MemLp id 3 P) (hm : ∫ x, x ∂P = m)
    (hv0 : 0 < v) (hv : v ≤ ∫ x, (x - m) ^ 2 ∂P) (hρ0 : 0 < ρ) (hρ : ∫ x, |x - m| ^ 3 ∂P ≤ ρ)
    (hY : ∀ i, HasLaw (Y i) P P') (hYind : iIndepFun Y P') {n : ℕ} (hn : 1 ≤ n) {γ : ℝ}
    (hγ : 0 < γ) (b : ℝ) :
    ∫ ω', (if ∑ i ∈ Finset.range n, Y i ω' < b then
        exp (-(γ * (b - ∑ i ∈ Finset.range n, Y i ω'))) else 0) ∂P' ≤
      exp 1 / (exp 1 - 1) * (1 / (γ * (√(2 * π * v) * √n)) +
        2 * 0.4748 * ρ / (v * √v * √n)) := by
  have hSm : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) P' :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hY i).aemeasurable
  have hSp := (Measure.isProbabilityMeasure_map_iff hSm).mpr ‹_›
  have hbd := fun c ↦ integral_sinc_sq_sum_le h3 hm hv0 hv hρ0 hρ hY hYind hn c
  set μ := P'.map fun ω ↦ ∑ i ∈ Finset.range n, Y i ω with hμ
  set τ := 2.4 * v / ρ with hτ
  have hτ0 : 0 < τ := by positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set κ := √(n * v) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ' : κ = √n * √v := sqrt_mul hn'.le v
  set h := 1.82 * π / τ with hh
  have hh0 : 0 < h := by positivity
  set r := exp (-(γ * h)) with hr
  have hr0 : 0 < r := exp_pos _
  have hr1 : r < 1 := by rw [hr, exp_lt_one_iff]; linarith [mul_pos hγ hh0]
  set F : ℕ → ℝ → ℝ := fun k s ↦ r ^ k * sinc (τ * (s - (b - k * h)) / 2) ^ 2 with hF
  have hsinc : ∀ x, sinc x ^ 2 ≤ 1 := fun x ↦ (sq_le_one_iff_abs_le_one _).mpr (abs_sinc_le_one x)
  have hF0 : ∀ k s, 0 ≤ F k s := fun k s ↦ by positivity
  have hFr : ∀ k s, F k s ≤ r ^ k := fun k s ↦
    mul_le_of_le_one_right (by positivity) (hsinc _)
  have hFn : ∀ k s, ‖F k s‖ ≤ r ^ k := fun k s ↦ by
    rw [Real.norm_of_nonneg (hF0 k s)]; exact hFr k s
  have hFc : ∀ k, Continuous (F k) := fun k ↦
    continuous_const.mul ((continuous_sinc.comp (by fun_prop)).pow 2)
  have hgeo := summable_geometric_of_lt_one hr0.le hr1
  have hFi : ∀ k, Integrable (F k) μ := fun k ↦
    (integrable_const (r ^ k)).mono' (hFc k).aestronglyMeasurable
      (Filter.Eventually.of_forall (hFn k))
  have hFint : ∀ k, ∫ s, F k s ∂μ ≤ r ^ k * (3 / (τ * κ)) := fun k ↦ by
    simp only [hF]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hbd _) (by positivity)
  have hFsum : Summable fun k ↦ ∫ s, ‖F k s‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun s ↦ norm_nonneg _) (fun k ↦ ?_)
      hgeo
    refine (integral_mono (hFi k).norm (integrable_const _) (hFn k)).trans ?_
    simp
  -- the majorant
  set g : ℝ → ℝ := fun s ↦ if s < b then exp (-(γ * (b - s))) else 0 with hg
  have hgm : Measurable g := Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  have hg0 : ∀ s, 0 ≤ g s := fun s ↦ by
    simp only [hg]; split_ifs
    exacts [(exp_pos _).le, le_rfl]
  have hgF : ∀ s, g s ≤ 1.2 * ∑' k, F k s := fun s ↦ by
    by_cases hs : s < b
    · have h1 := exp_mul_le_tsum_sinc_sq hτ0 hγ hh (y := s - b) (by linarith)
      have h2 : ∀ k : ℕ, s - (b - k * h) = s - b + k * h := fun k ↦ by ring
      simp only [hg, hs, ite_true, hF, h2]
      rwa [show -(γ * (b - s)) = γ * (s - b) by ring]
    · simp only [hg, hs, ite_false]
      exact mul_nonneg (by norm_num) (tsum_nonneg fun k ↦ hF0 k s)
  have hTi : Integrable (fun s ↦ ∑' k, F k s) μ :=
    (integrable_const (∑' k, r ^ k)).mono'
      (continuous_tsum hFc hgeo hFn).aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (tsum_nonneg fun k ↦ hF0 k s)]
        exact (Summable.of_nonneg_of_le (fun k ↦ hF0 k s) (fun k ↦ hFr k s) hgeo).tsum_le_tsum
          (fun k ↦ hFr k s) hgeo)
  have hmain : ∫ s, g s ∂μ ≤ 1.2 * ((1 - r)⁻¹ * (3 / (τ * κ))) := by
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall hg0) (hTi.const_mul 1.2)
      (Filter.Eventually.of_forall hgF)).trans ?_
    rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hFi hFsum,
      ← tsum_geometric_of_lt_one hr0.le hr1, ← tsum_mul_right]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Summable.tsum_le_tsum hFint (Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg (hF0 k)) hFint (hgeo.mul_right _)) (hgeo.mul_right _)
  have hchange : ∫ ω', (if ∑ i ∈ Finset.range n, Y i ω' < b then
      exp (-(γ * (b - ∑ i ∈ Finset.range n, Y i ω'))) else 0) ∂P' = ∫ s, g s ∂μ :=
    (integral_map hSm hgm.aestronglyMeasurable).symm
  rw [hchange]
  refine hmain.trans ?_
  -- the constants
  have hrle : (1 - r)⁻¹ ≤ 1 + 1 / (γ * h) := by
    rw [← one_div]
    exact Incognita.BatchedBandits.one_div_one_sub_exp_neg_le (mul_pos hγ hh0)
  obtain ⟨c1, c2⟩ := undershoot_constants
  have hs2 : √(2 * π * v) = √(2 * π) * √v := sqrt_mul (by positivity) v
  have hsv : 0 < √v := sqrt_pos.mpr hv0
  have hsn : 0 < √(n : ℝ) := sqrt_pos.mpr hn'
  calc 1.2 * ((1 - r)⁻¹ * (3 / (τ * κ))) ≤ 1.2 * ((1 + 1 / (γ * h)) * (3 / (τ * κ))) := by gcongr
    _ = 3.6 / (1.82 * π) * (1 / (γ * κ)) + 1.5 * (ρ / (v * κ)) := by
        rw [hh, hτ]; field_simp; ring
    _ ≤ exp 1 / (exp 1 - 1) * (1 / √(2 * π)) * (1 / (γ * κ)) +
          exp 1 / (exp 1 - 1) * (2 * 0.4748) * (ρ / (v * κ)) := by gcongr
    _ = _ := by rw [hs2, hκ']; field_simp

end Incognita.P009
