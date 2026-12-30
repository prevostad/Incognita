/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
public import LMLExplore.Probability.Moments.SubGaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF
public import TauCeti.Probability.Distributions.Gaussian.Moments

/-! # P017, `lem:virtual`: the density of a sum of rewards smoothed by a Gaussian noise

The analytic part of the proof of [INC-P017, Lemma `lem:virtual`(i)]. Let `S` be a sum of `B`
independent copies of a centred sub-Gaussian variable `Y`, with `s² = E[Y²]`, and let `v ≥ δ`. The
main lemma of this file, `exists_integral_gaussianPDFReal_sub_le`, bounds the density at `u` of
`S + √(Bv) g`, where `g` is a standard Gaussian variable independent of `S`: for every tilt `l` with
`|l| ≤ 1`, it is at most
`e^{B(v + s²)l²/2 - lu + KB|l|³} (2πB)^{-1/2} ((v + s²)^{-1/2} + K(B|l|³ + B^{-1/2}))`,
with a constant `K` that depends only on `δ` and on the variance proxy of `Y`.

The paper tilts the law of the rewards and replaces them one by one by Gaussian variables
(Lindeberg). Here the Gaussian density is written as an integral on the vertical line `Re ζ = l`
(`gaussianPDFReal_eq_integral`), so only the complex moment generating function of one reward has to
be compared with the Gaussian one, near `0` (`exists_norm_complexMGF_le`). This is for
convenience: the argument is shorter in Lean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped NNReal

namespace Incognita.P017

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ} {c : ℝ≥0}

/-- **Second-order expansion** of the complex moment generating function of a sub-Gaussian
variable near `0`. -/
lemma norm_complexMGF_sub_le [IsProbabilityMeasure P] (h : HasSubgaussianMGF Y c P) {z : ℂ}
    (hz : ‖z‖ ≤ 2) :
    ‖complexMGF Y P z - (1 + (∫ ω, Y ω ^ 2 ∂P : ℝ) * z ^ 2 / 2)‖ ≤
      12 * exp (9 * c / 2) * ‖z‖ ^ 3 := by
  have hY : AEMeasurable Y P := h.aemeasurable
  have hi0 : Integrable (fun ω ↦ Complex.exp (z * Y ω)) P := by
    rw [← integrable_norm_iff (by fun_prop)]
    simpa [Complex.norm_exp] using h.integrable_exp_mul z.re
  have hi1 : Integrable (fun ω ↦ (Y ω : ℂ)) P := h.integrable.ofReal
  have hi2 : Integrable (fun ω ↦ ((Y ω ^ 2 : ℝ) : ℂ)) P := (h.memLp 2).integrable_sq.ofReal
  have hi12 : Integrable (fun ω ↦ 1 + z * Y ω) P := (integrable_const _).add (hi1.const_mul z)
  have hi3 : Integrable (fun ω ↦ z ^ 2 / 2 * ((Y ω ^ 2 : ℝ) : ℂ)) P := hi2.const_mul _
  have hi123 : Integrable (fun ω ↦ 1 + z * Y ω + z ^ 2 / 2 * ((Y ω ^ 2 : ℝ) : ℂ)) P :=
    hi12.add hi3
  have hpoly : ∫ ω, (1 + z * Y ω + z ^ 2 / 2 * ((Y ω ^ 2 : ℝ) : ℂ)) ∂P =
      1 + (∫ ω, Y ω ^ 2 ∂P : ℝ) * z ^ 2 / 2 := by
    rw [integral_add hi12 hi3,
      integral_add (integrable_const _) (hi1.const_mul z), integral_const_mul, integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal,
      (h.hasSubexponentialMGF 0).integral_eq_zero]
    simp only [integral_const, probReal_univ, one_smul, Complex.ofReal_zero, mul_zero, add_zero]
    ring
  have hg : Integrable (fun ω ↦ 6 * ‖z‖ ^ 3 * (exp (3 * Y ω) + exp (-3 * Y ω))) P :=
    ((h.integrable_exp_mul 3).add (h.integrable_exp_mul (-3))).const_mul _
  rw [← hpoly, complexMGF, ← integral_sub hi0 hi123]
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ fun ω ↦ ?_)).trans ?_
  · have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (z * Y ω) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial,
      norm_mul, Complex.norm_real, norm_eq_abs] at h1
    have h2 : |Y ω| ^ 3 ≤ 6 * exp |Y ω| := by
      have := pow_div_factorial_le_exp |Y ω| (abs_nonneg _) 3
      norm_num [Nat.factorial] at this
      linarith
    have h3 : exp (‖z‖ * |Y ω|) ≤ exp (2 * |Y ω|) := by gcongr
    have h4 : exp |Y ω| * exp (2 * |Y ω|) ≤ exp (3 * Y ω) + exp (-3 * Y ω) := by
      rw [← exp_add, show |Y ω| + 2 * |Y ω| = 3 * |Y ω| by ring]
      simpa [abs_mul] using exp_abs_le (3 * Y ω)
    refine le_trans (le_of_eq ?_) (h1.trans ?_)
    · congr 1
      push_cast
      ring
    · calc (‖z‖ * |Y ω|) ^ 3 * exp (‖z‖ * |Y ω|)
          = ‖z‖ ^ 3 * (|Y ω| ^ 3 * exp (‖z‖ * |Y ω|)) := by ring
        _ ≤ ‖z‖ ^ 3 * (6 * exp |Y ω| * exp (2 * |Y ω|)) := by gcongr
        _ = 6 * ‖z‖ ^ 3 * (exp |Y ω| * exp (2 * |Y ω|)) := by ring
        _ ≤ _ := by gcongr
  · rw [integral_const_mul, integral_add (h.integrable_exp_mul 3) (h.integrable_exp_mul (-3))]
    have h1 := h.mgf_le 3
    have h2 := h.mgf_le (-3)
    rw [mgf] at h1 h2
    rw [show (c : ℝ) * 3 ^ 2 / 2 = 9 * c / 2 by ring] at h1
    rw [show (c : ℝ) * (-3) ^ 2 / 2 = 9 * c / 2 by ring] at h2
    calc _ ≤ 6 * ‖z‖ ^ 3 * (exp (9 * c / 2) + exp (9 * c / 2)) := by gcongr
      _ = _ := by ring

/-- **The complex moment generating function on a vertical line**: for a constant `K` that depends
only on the variance proxy `c`, for `|l| ≤ 1` and every real `t`, with `s² = E[Y²]`,
`|E e^{(l + it)Y}| ≤ e^{s²l²/2} (e^{-s²t²/2} + K(|l|³ + |t|³))`. For `|t| ≤ 1`, both `Y` and a
Gaussian variable of variance `s²` are compared with `1 + s²z²/2`. -/
lemma exists_norm_complexMGF_le (c : ℝ≥0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} {_mΩ : MeasurableSpace Ω} {P : Measure Ω}
      [IsProbabilityMeasure P] {Y : Ω → ℝ}, HasSubgaussianMGF Y c P → ∀ l : ℝ, |l| ≤ 1 →
      ∀ t : ℝ, ‖complexMGF Y P (l + t * Complex.I)‖ ≤
        exp ((∫ ω, Y ω ^ 2 ∂P) * l ^ 2 / 2) *
          (exp (-((∫ ω, Y ω ^ 2 ∂P) * t ^ 2 / 2)) + K * (|l| ^ 3 + |t| ^ 3)) := by
  set K₀ : ℝ := 12 * exp (9 * c / 2) with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  refine ⟨8 * K₀ + exp (c / 2), by positivity, ?_⟩
  intro Ω mΩ P _ Y h l hl t
  set s := ∫ ω, Y ω ^ 2 ∂P with hs
  have hs0 : 0 ≤ s := integral_nonneg fun ω ↦ sq_nonneg _
  have hl0 := abs_nonneg l
  have ht0 := abs_nonneg t
  have hE : 1 ≤ exp (s * l ^ 2 / 2) := one_le_exp (by positivity)
  set R := |l| ^ 3 + |t| ^ 3 with hR
  have hR0 : 0 ≤ R := by positivity
  -- It is enough to bound the error by a multiple of `R`, without the factor `e^{s²l²/2}`.
  suffices H : ‖complexMGF Y P (l + t * Complex.I)‖ ≤ exp (s * l ^ 2 / 2) *
      exp (-(s * t ^ 2 / 2)) + (8 * K₀ + exp (c / 2)) * R by
    rw [mul_add]
    exact H.trans (add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hE))
  rcases le_or_gt |t| 1 with ht | ht
  · set z : ℂ := l + t * Complex.I with hz
    have hz1 : ‖z‖ ≤ |l| + |t| := (norm_add_le _ _).trans (by simp)
    have hz3 : ‖z‖ ^ 3 ≤ 4 * R := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hz1 3).trans ?_
      nlinarith [mul_nonneg (add_nonneg hl0 ht0) (sq_nonneg (|l| - |t|))]
    have hz2 : ‖z‖ ≤ 2 := by linarith
    have h1 := norm_complexMGF_sub_le h hz2
    obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, (w : ℝ) = s := ⟨s.toNNReal, Real.coe_toNNReal _ hs0⟩
    have hG : HasSubgaussianMGF (fun x ↦ x) c (gaussianReal 0 w) := by
      simpa using (StochasticBandits.hasSubgaussianMGF_gaussianReal 0 w).mono
        (NNReal.coe_le_coe.1 (hw.trans_le h.integral_sq_le))
    have h2 := norm_complexMGF_sub_le hG hz2
    rw [TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero,
      show (fun x : ℝ ↦ x) = id from rfl,
      complexMGF_id_gaussianReal, hw, Complex.ofReal_zero, mul_zero, zero_add] at h2
    have h3 : ‖Complex.exp (s * z ^ 2 / 2)‖ = exp (s * l ^ 2 / 2) * exp (-(s * t ^ 2 / 2)) := by
      have : (s * z ^ 2 / 2 : ℂ) =
          ((s * l ^ 2 / 2 + -(s * t ^ 2 / 2) : ℝ) : ℂ) + (s * l * t : ℝ) * Complex.I := by
        rw [hz]
        push_cast
        linear_combination (s * t ^ 2 / 2 : ℂ) * Complex.I_sq
      rw [← exp_add, Complex.norm_exp, this, Complex.add_re, Complex.re_ofReal_mul,
        Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]
    rw [← h3]
    have h4 := norm_sub_le_norm_sub_add_norm_sub (complexMGF Y P z) (1 + (s : ℂ) * z ^ 2 / 2)
      (Complex.exp (s * z ^ 2 / 2))
    rw [norm_sub_rev (1 + (s : ℂ) * z ^ 2 / 2)] at h4
    have h5 := norm_le_norm_add_norm_sub' (complexMGF Y P z) (Complex.exp (s * z ^ 2 / 2))
    have h6 := mul_le_mul_of_nonneg_left hz3 hK₀0.le
    have h7 : 0 ≤ exp ((c : ℝ) / 2) * R := by positivity
    linarith
  · have h1 : ‖complexMGF Y P (l + t * Complex.I)‖ ≤ exp (c / 2) := by
      refine norm_complexMGF_le_mgf.trans ((le_of_eq (by simp)).trans ((h.mgf_le l).trans ?_))
      gcongr
      exact mul_le_of_le_one_right c.coe_nonneg (by rw [← sq_abs]; exact pow_le_one₀ hl0 hl)
    have h2 : 1 ≤ R := (one_le_pow₀ ht.le).trans (le_add_of_nonneg_left (by positivity))
    have h3 : exp ((c : ℝ) / 2) * 1 ≤ (8 * K₀ + exp (c / 2)) * R := by
      gcongr
      linarith
    linarith [mul_pos (exp_pos (s * l ^ 2 / 2)) (exp_pos (-(s * t ^ 2 / 2)))]

/-- If `0 ≤ a ≤ 1`, `0 ≤ b` and `a ≤ b + e`, then `a ^ n ≤ b ^ n + n e`. -/
private lemma pow_le_pow_add_mul {a b e : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (he : 0 ≤ e) (h : a ≤ b + e) (n : ℕ) : a ^ n ≤ b ^ n + n * e := by
  rcases le_total a b with hab | hab
  · exact (pow_le_pow_left₀ ha hab n).trans (le_add_of_nonneg_right (by positivity))
  have h1 := (le_abs_self _).trans (abs_pow_sub_pow_le a b n)
  rw [abs_of_nonneg (sub_nonneg.2 hab), abs_of_nonneg ha, abs_of_nonneg hb, max_eq_left hab] at h1
  have h2 : (a - b) * n * a ^ (n - 1) ≤ e * n * 1 := by
    gcongr
    exacts [by linarith, pow_le_one₀ ha ha1]
  linarith

/-- `|t|³ e^{-at²/2} ≤ 33 a^{-3/2} e^{-at²/4}`. -/
private lemma abs_pow_three_mul_exp_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    |t| ^ 3 * exp (-(a / 2) * t ^ 2) ≤ 33 / (a * √a) * exp (-(a / 4) * t ^ 2) := by
  set y := √a * |t| with hy
  have hsq : √a ^ 2 = a := sq_sqrt ha.le
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y ^ 2 = a * t ^ 2 := by rw [hy, mul_pow, hsq, sq_abs]
  have h1 := pow_div_factorial_le_exp (y ^ 2 / 4) (by positivity) 2
  norm_num [Nat.factorial] at h1
  have h2 : y ^ 3 ≤ 33 * exp (y ^ 2 / 4) := by
    have : y ^ 3 ≤ 1 + y ^ 4 := by nlinarith [sq_nonneg (y ^ 2 - y), sq_nonneg (y - 1), sq_nonneg y]
    nlinarith [one_le_exp (show 0 ≤ y ^ 2 / 4 by positivity)]
  have h3 : |t| ^ 3 = y ^ 3 / (a * √a) := by
    rw [hy, mul_pow, show √a ^ 3 = √a ^ 2 * √a by ring, hsq]
    field_simp
  rw [h3, show -(a / 2) * t ^ 2 = -(y ^ 2 / 4) + -(a / 4) * t ^ 2 by rw [hy2]; ring, exp_add]
  calc y ^ 3 / (a * √a) * (exp (-(y ^ 2 / 4)) * exp (-(a / 4) * t ^ 2))
      ≤ 33 * exp (y ^ 2 / 4) / (a * √a) * (exp (-(y ^ 2 / 4)) * exp (-(a / 4) * t ^ 2)) := by
        gcongr
    _ = 33 / (a * √a) * (exp (y ^ 2 / 4) * exp (-(y ^ 2 / 4))) * exp (-(a / 4) * t ^ 2) := by ring
    _ = _ := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- The real part of the exponent of `gaussianPDFReal_eq_integral`. -/
private lemma norm_cexp_vertical (w l t x : ℝ) :
    ‖Complex.exp (w * (l + t * Complex.I) ^ 2 / 2 - (l + t * Complex.I) * x)‖ =
      exp (-(w / 2) * t ^ 2 + (w * l ^ 2 / 2 - l * x)) := by
  have : (w * (l + t * Complex.I) ^ 2 / 2 - (l + t * Complex.I) * x : ℂ) =
      ((-(w / 2) * t ^ 2 + (w * l ^ 2 / 2 - l * x) : ℝ) : ℂ) +
        ((w * l * t - t * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (w * t ^ 2 / 2 : ℂ) * Complex.I_sq
  rw [Complex.norm_exp, this]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im]
  ring_nf

/-- **The Gaussian density as an integral on a vertical line** `Re ζ = l`:
`φ_w(x) = (2π)⁻¹ ∫ e^{wζ²/2 - ζx} dt`, with `ζ = l + it`. -/
lemma gaussianPDFReal_eq_integral {w : ℝ≥0} (hw : w ≠ 0) (l x : ℝ) :
    (gaussianPDFReal 0 w x : ℂ) = ((2 * π)⁻¹ : ℝ) * ∫ t : ℝ,
      Complex.exp ((w : ℝ) * (l + t * Complex.I) ^ 2 / 2 - (l + t * Complex.I) * x) := by
  have hw0 : (0 : ℝ) < w := by positivity
  have hwc : ((w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw
  have h1 : ∀ t : ℝ, Complex.exp ((w : ℝ) * (l + t * Complex.I) ^ 2 / 2 -
      (l + t * Complex.I) * x) = Complex.exp ((-((w : ℝ) / 2) : ℂ) * t ^ 2 +
        ((w : ℝ) * l - x) * Complex.I * t + ((w : ℝ) * l ^ 2 / 2 - l * x)) := by
    intro t
    congr 1
    linear_combination ((w : ℝ) * t ^ 2 / 2 : ℂ) * Complex.I_sq
  simp_rw [h1]
  rw [integral_cexp_quadratic (by simpa using hw0)]
  have h2 : (π / -(-((w : ℝ) / 2)) : ℂ) ^ (1 / 2 : ℂ) = (√(2 * π / w) : ℝ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    field_simp
  have h3 : ((w : ℝ) * l ^ 2 / 2 - l * x -
      (((w : ℝ) * l - x) * Complex.I) ^ 2 / (4 * -((w : ℝ) / 2)) : ℂ) =
      ((-(x - 0) ^ 2 / (2 * w) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    field_simp
    ring
  rw [h2, h3, gaussianPDFReal, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← mul_assoc]
  congr 2
  rw [sqrt_div (by positivity), sqrt_mul (by positivity) (w : ℝ)]
  have := mul_self_sqrt (show 0 ≤ 2 * π by positivity)
  field_simp
  nlinarith

/-- **The density of a variable smoothed by a Gaussian noise**, bounded by an integral of its
complex moment generating function on the line `Re ζ = l`. -/
lemma integral_gaussianPDFReal_sub_le [IsProbabilityMeasure P] {S : Ω → ℝ} (hSm : Measurable S)
    (hS : ∀ t, Integrable (fun ω ↦ exp (t * S ω)) P) {w : ℝ≥0} (hw : w ≠ 0) (l u : ℝ) :
    ∫ ω, gaussianPDFReal 0 w (u - S ω) ∂P ≤
      (2 * π)⁻¹ * ∫ t : ℝ, exp (-(w / 2) * t ^ 2 + (w * l ^ 2 / 2 - l * u)) *
        ‖complexMGF S P (l + t * Complex.I)‖ := by
  have hw0 : (0 : ℝ) < w := by positivity
  set F : Ω → ℝ → ℂ := fun ω t ↦ Complex.exp ((w : ℝ) * (l + t * Complex.I) ^ 2 / 2 -
    (l + t * Complex.I) * (u - S ω : ℝ)) with hF
  have hFn : ∀ ω t, ‖F ω t‖ =
      exp (l * S ω) * exp (-(w / 2) * t ^ 2 + (w * l ^ 2 / 2 - l * u)) := by
    intro ω t
    rw [hF, norm_cexp_vertical, ← exp_add]
    ring_nf
  have hgi : Integrable (fun t : ℝ ↦ exp (-(w / 2) * t ^ 2 + (w * l ^ 2 / 2 - l * u))) := by
    simp_rw [exp_add]
    exact (integrable_exp_neg_mul_sq (by positivity)).mul_const _
  have hFi : Integrable (Function.uncurry F) (P.prod volume) := by
    refine ((hS l).mul_prod hgi).mono' ?_ (ae_of_all _ fun p ↦ (hFn p.1 p.2).le)
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have h1 : ((∫ ω, gaussianPDFReal 0 w (u - S ω) ∂P : ℝ) : ℂ) =
      ((2 * π)⁻¹ : ℝ) * ∫ t : ℝ, ∫ ω, F ω t ∂P := by
    rw [← integral_complex_ofReal, ← integral_integral_swap hFi, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ gaussianPDFReal_eq_integral hw l (u - S ω))
  have h2 : ∀ t : ℝ, ‖∫ ω, F ω t ∂P‖ = exp (-(w / 2) * t ^ 2 + (w * l ^ 2 / 2 - l * u)) *
      ‖complexMGF S P (l + t * Complex.I)‖ := by
    intro t
    have e : ∀ ω, F ω t = Complex.exp ((w : ℝ) * (l + t * Complex.I) ^ 2 / 2 -
        (l + t * Complex.I) * u) * Complex.exp ((l + t * Complex.I) * S ω) := by
      intro ω
      rw [hF, ← Complex.exp_add]
      push_cast
      ring_nf
    simp_rw [e]
    rw [integral_const_mul, norm_mul, norm_cexp_vertical, complexMGF]
  have h3 : 0 ≤ ∫ ω, gaussianPDFReal 0 w (u - S ω) ∂P :=
    integral_nonneg fun ω ↦ gaussianPDFReal_nonneg _ _ _
  rw [← norm_of_nonneg h3, ← Complex.norm_real, h1, norm_mul, Complex.norm_real,
    norm_of_nonneg (by positivity)]
  simp_rw [← h2]
  gcongr
  exact norm_integral_le_integral_norm _

private lemma sqrt_pi_div_quarter_le {x : ℝ} (hx : 0 < x) :
    √(π / (x / 4)) ≤ 2 * √(2 * π) / √x := by
  rw [sqrt_le_left (by positivity), div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hx.le]
  have h : π / (x / 4) = 4 * π / x := by field_simp
  rw [h]
  exact div_le_div_of_nonneg_right (by linarith [pi_pos]) hx.le

/-- **The density of a sum of `B` independent copies of a sub-Gaussian variable `Y`, smoothed by a
Gaussian noise of variance `Bv`**, `v ≥ δ`: a bound at the tilt `l`, `|l| ≤ 1`, with a constant that
depends only on `δ` and on the variance proxy of `Y`. The sum `S` enters by its complex moment
generating function only. -/
lemma exists_integral_gaussianPDFReal_sub_le (c : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω Ω' : Type*} {_mΩ : MeasurableSpace Ω} {_mΩ' : MeasurableSpace Ω'}
      {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
      {S : Ω → ℝ} {Y : Ω' → ℝ}, HasSubgaussianMGF Y c P' → Measurable S →
      (∀ t, Integrable (fun ω ↦ exp (t * S ω)) P) → ∀ B : ℕ, 1 ≤ B →
      (∀ z, complexMGF S P z = complexMGF Y P' z ^ B) →
      ∀ v, δ ≤ v → ∀ l : ℝ, |l| ≤ 1 → ∀ u,
      ∫ ω, gaussianPDFReal 0 (B * v).toNNReal (u - S ω) ∂P ≤
        exp (B * (v + ∫ ω, Y ω ^ 2 ∂P') * l ^ 2 / 2 - l * u + K * (B * |l| ^ 3)) *
          ((√(2 * π))⁻¹ * (√B)⁻¹ *
            ((√(v + ∫ ω, Y ω ^ 2 ∂P'))⁻¹ + K * (B * |l| ^ 3 + (√B)⁻¹))) := by
  obtain ⟨K₀, hK₀, H⟩ := exists_norm_complexMGF_le c
  refine ⟨K₀ + 2 * K₀ / √δ + 66 * K₀ / δ ^ 2, by positivity, ?_⟩
  intro Ω Ω' _ _ P P' _ _ S Y hY hSm hSi B hB hS v hv l hl u
  have hz := H hY l hl
  set s := ∫ ω, Y ω ^ 2 ∂P' with hs
  set K := K₀ + 2 * K₀ / √δ + 66 * K₀ / δ ^ 2 with hK
  have hs0 : 0 ≤ s := integral_nonneg fun ω ↦ sq_nonneg _
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hv0 : 0 < v := hδ.trans_le hv
  set L := |l| ^ 3 with hL
  have hL0 : 0 ≤ L := by positivity
  set E := exp (s * l ^ 2 / 2 + K₀ * L) with hE
  have hE0 : 0 < E := exp_pos _
  have hm : mgf Y P' l ≤ E := by
    have h0 := hz 0
    rw [Complex.ofReal_zero, zero_mul, add_zero, complexMGF_ofReal, Complex.norm_real,
      norm_of_nonneg mgf_nonneg] at h0
    refine h0.trans ?_
    rw [hE, exp_add]
    gcongr
    simpa [add_comm] using add_one_le_exp (K₀ * L)
  have hM : ∀ t : ℝ, ‖complexMGF Y P' (l + t * Complex.I)‖ ^ B ≤
      E ^ B * (exp (-(s * t ^ 2 / 2)) ^ B + B * (K₀ * (L + |t| ^ 3))) := by
    intro t
    have ha1 : ‖complexMGF Y P' (l + t * Complex.I)‖ / E ≤ 1 :=
      (div_le_one hE0).2 ((norm_complexMGF_le_mgf.trans_eq (by simp)).trans hm)
    have ha2 : ‖complexMGF Y P' (l + t * Complex.I)‖ / E ≤
        exp (-(s * t ^ 2 / 2)) + K₀ * (L + |t| ^ 3) := by
      rw [div_le_iff₀ hE0, mul_comm _ E]
      refine (hz t).trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (by positivity))
      linarith [mul_nonneg hK₀.le hL0]
    have := pow_le_pow_add_mul (by positivity) ha1 (exp_pos _).le (by positivity) ha2 B
    rw [div_pow, div_le_iff₀ (by positivity)] at this
    linarith
  have hw : (B * v).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hwr : ((B * v).toNNReal : ℝ) = B * v := Real.coe_toNNReal _ (by positivity)
  set C₀ := exp (B * v * l ^ 2 / 2 - l * u) * E ^ B with hC₀
  set D := 33 / (B * δ * √(B * δ)) with hD
  have hb1 : 0 < B * (v + s) / 2 := by positivity
  have hb2 : 0 < B * δ / 4 := by positivity
  have hpt : ∀ t : ℝ, exp (-(B * v / 2) * t ^ 2 + (B * v * l ^ 2 / 2 - l * u)) *
      ‖complexMGF Y P' (l + t * Complex.I)‖ ^ B ≤
      C₀ * (exp (-(B * (v + s) / 2) * t ^ 2) +
        B * K₀ * (L + D) * exp (-(B * δ / 4) * t ^ 2)) := by
    intro t
    have e1 : exp (-(B * v / 2) * t ^ 2) * exp (-(s * t ^ 2 / 2)) ^ B =
        exp (-(B * (v + s) / 2) * t ^ 2) := by
      rw [← exp_natCast_mul, ← exp_add]
      ring_nf
    have e2 : exp (-(B * v / 2) * t ^ 2) ≤ exp (-(B * δ / 2) * t ^ 2) := by gcongr
    have e3 := abs_pow_three_mul_exp_le (show 0 < B * δ by positivity) t
    have e4 : exp (-(B * δ / 2) * t ^ 2) ≤ exp (-(B * δ / 4) * t ^ 2) := by gcongr; norm_num
    have e5 : (L + |t| ^ 3) * exp (-(B * v / 2) * t ^ 2) ≤
        (L + D) * exp (-(B * δ / 4) * t ^ 2) := by
      rw [add_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (e2.trans e4) hL0)
        ((mul_le_mul_of_nonneg_left e2 (by positivity)).trans e3)
    calc _ ≤ exp (-(B * v / 2) * t ^ 2 + (B * v * l ^ 2 / 2 - l * u)) *
          (E ^ B * (exp (-(s * t ^ 2 / 2)) ^ B + B * (K₀ * (L + |t| ^ 3)))) := by
          gcongr
          exact hM t
      _ = C₀ * (exp (-(B * (v + s) / 2) * t ^ 2) +
          B * K₀ * ((L + |t| ^ 3) * exp (-(B * v / 2) * t ^ 2))) := by
          rw [exp_add, hC₀, ← e1]
          ring
      _ ≤ _ := by rw [mul_assoc (B * K₀) (L + D)]; gcongr
  have hint : ∫ t : ℝ, exp (-(B * v / 2) * t ^ 2 + (B * v * l ^ 2 / 2 - l * u)) *
      ‖complexMGF Y P' (l + t * Complex.I)‖ ^ B ≤
      C₀ * (√(π / (B * (v + s) / 2)) + B * K₀ * (L + D) * √(π / (B * δ / 4))) := by
    have i1 := integrable_exp_neg_mul_sq hb1
    have i2 := (integrable_exp_neg_mul_sq hb2).const_mul (B * K₀ * (L + D))
    refine (integral_mono_of_nonneg (ae_of_all _ fun t ↦ by positivity)
      ((i1.add i2).const_mul C₀) (ae_of_all _ hpt)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add i1 i2, integral_const_mul, integral_gaussian,
      integral_gaussian]
  have h0 := integral_gaussianPDFReal_sub_le hSm hSi hw l u
  simp_rw [hwr, hS, norm_pow] at h0
  refine h0.trans ((mul_le_mul_of_nonneg_left hint (by positivity)).trans ?_)
  have hC : C₀ ≤ exp (B * (v + s) * l ^ 2 / 2 - l * u + K * (B * L)) := by
    rw [hC₀, hE, ← exp_natCast_mul, ← exp_add]
    refine exp_le_exp.2 ?_
    have : K₀ * (B * L) ≤ K * (B * L) := by
      gcongr
      rw [hK, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    linarith
  have h4 : B * K₀ * (L + D) * √(π / (B * δ / 4)) ≤
      √(2 * π) * (√B)⁻¹ * (2 * K₀ / √δ * (B * L) + 66 * K₀ / δ ^ 2 * (√B)⁻¹) := by
    refine (mul_le_mul_of_nonneg_left (sqrt_pi_div_quarter_le (by positivity))
      (by positivity)).trans_eq ?_
    have e2 := sq_sqrt hδ.le
    have e4 : 0 < √(B : ℝ) := sqrt_pos.2 hB0
    have e5 : 0 < √δ := sqrt_pos.2 hδ
    rw [hD, sqrt_mul hB0.le]
    field_simp
    linear_combination -66 * e2
  have h5 : √(π / (B * (v + s) / 2)) = √(2 * π) * (√B)⁻¹ * (√(v + s))⁻¹ := by
    rw [show π / (B * (v + s) / 2) = 2 * π / (B * (v + s)) by field_simp,
      sqrt_div (by positivity), sqrt_mul hB0.le]
    field_simp
  rw [h5]
  calc _ ≤ (2 * π)⁻¹ * (C₀ * (√(2 * π) * (√B)⁻¹ * (√(v + s))⁻¹ +
        √(2 * π) * (√B)⁻¹ * (2 * K₀ / √δ * (B * L) + 66 * K₀ / δ ^ 2 * (√B)⁻¹))) := by gcongr
    _ = C₀ * ((√(2 * π))⁻¹ * (√B)⁻¹ * ((√(v + s))⁻¹ + (2 * K₀ / √δ * (B * L) +
        66 * K₀ / δ ^ 2 * (√B)⁻¹))) := by
        rw [show (2 * π)⁻¹ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ by
          rw [← mul_inv, mul_self_sqrt (by positivity)]]
        field_simp
    _ ≤ _ := by
        have k1 : 2 * K₀ / √δ ≤ K := by
          rw [hK]; linarith [show 0 ≤ 66 * K₀ / δ ^ 2 by positivity]
        have k2 : 66 * K₀ / δ ^ 2 ≤ K := by
          rw [hK]; linarith [show 0 ≤ 2 * K₀ / √δ by positivity]
        rw [mul_add K]
        gcongr

end Incognita.P017
