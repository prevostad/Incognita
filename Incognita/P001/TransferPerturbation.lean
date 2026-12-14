/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
public import Incognita.P001.TimeChange

/-! # P001, `prop:lowtilt`: the bounded perturbations `(1 + t g) ν₀`

Steps of the proof of the frozen statement `Incognita.Statements.P001.transfer_perturbation`
[INC-P001, Proposition `prop:lowtilt`] that do not need the embedding of the proof of
`thm:lowEF` (Steps 1–3 and 7, not proved yet). The law `ν^g_t = (1 + t g) ν₀` is written
`ν₀.withDensity (x ↦ ofReal (1 + t g(x)))`, as in the frozen statement.

* The first and the last claims of the proposition:
  `isProbabilityMeasure_withDensity_one_add` (`ν^g_t` is a probability measure for `|t| ≤ 1/G`,
  `G = sup |g|`) and `ofReal_div_sqrt_le` (`c_g = ṁ/√I ≤ (∫ (x - μ₀)² dν₀)^{1/2}`, in `[0, ∞]`,
  by Cauchy–Schwarz).
* Setting: `abs_div_sqrt_mul_le_half` (`|δ_k g| ≤ 1/2` for `T ≥ 4 H² Ḡ²`).
* Step 4: `integral_id_withDensity_one_add` (the mean of `ν^g_t` is `μ₀ + t ṁ`) and
  `gap_perturbation` (the gaps are `c_g (max_j h_j - h_k)/√T`).
* Step 6: `integral_one_add_mul_sq` and `prod_integral_one_add_sq_pow_le`
  (`E[L_h²] = ∏_k (1 + δ_k² I)^T ≤ e^{K H²}`); `abs_log_one_add_sub_le` (the remainder
  `|q(u)| ≤ (2/3)|u|³` of the logarithm for `|u| ≤ 1/2`) and `sum_abs_log_one_add_sub_le` (the
  third bullet); `integral_sq_mean_sub_one_le` (the second bullet, `‖Q_k - 1‖²_{L²} ≤ m₄/T`);
  `lintegral_abs_exp_sub_exp_le` (`E|e^a - e^b| ≤ 2 √C ‖a - b‖_{L²}` when `E e^{2a}, E e^{2b} ≤ C`,
  the last sentence of Step 6).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace Incognita.P001

variable {ν₀ : Measure ℝ} {g : ℝ → ℝ}

/-- A bounded `g` is bounded by `G = sup |g|`. -/
lemma abs_le_iSup_abs (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) (x : ℝ) : |g x| ≤ ⨆ y, |g y| := by
  obtain ⟨B, hB⟩ := hgb
  exact le_ciSup ⟨B, Set.forall_mem_range.2 hB⟩ x

/-- For `|t| ≤ 1/G`, `G = sup |g|`, `|t g(x)| ≤ 1` everywhere. -/
lemma abs_mul_le_one_of_abs_le (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) {t : ℝ}
    (ht : |t| ≤ 1 / ⨆ x, |g x|) (x : ℝ) : |t * g x| ≤ 1 := by
  have hx := abs_le_iSup_abs hgb x
  have hG : 0 ≤ ⨆ y, |g y| := (abs_nonneg _).trans hx
  rw [abs_mul]
  calc |t| * |g x| ≤ (1 / ⨆ y, |g y|) * ⨆ y, |g y| :=
        mul_le_mul ht hx (abs_nonneg _) (by positivity)
    _ ≤ 1 := by
        rcases hG.eq_or_lt with h | h
        · rw [← h]; simp
        · rw [one_div_mul_cancel h.ne']

/-- For `|t| ≤ 1/G`, the density `1 + t g` is nonnegative. -/
lemma one_add_mul_nonneg_of_abs_le (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) {t : ℝ}
    (ht : |t| ≤ 1 / ⨆ x, |g x|) (x : ℝ) : 0 ≤ 1 + t * g x := by
  have := neg_abs_le (t * g x)
  linarith [abs_mul_le_one_of_abs_le hgb ht x]

/-- A bounded measurable `g` is integrable against a finite measure. -/
lemma integrable_of_abs_le [IsFiniteMeasure ν₀] (hg : Measurable g)
    (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) : Integrable g ν₀ := by
  obtain ⟨B, hB⟩ := hgb
  exact Integrable.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

/-- `(1 + t g) ν₀` is a probability measure when `1 + t g ≥ 0` and `∫ g dν₀ = 0`. -/
lemma isProbabilityMeasure_withDensity_one_add_of_nonneg [IsProbabilityMeasure ν₀]
    (hg : Measurable g) (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) (hg0 : ∫ x, g x ∂ν₀ = 0) {t : ℝ}
    (hpos : ∀ x, 0 ≤ 1 + t * g x) :
    IsProbabilityMeasure (ν₀.withDensity fun x ↦ ENNReal.ofReal (1 + t * g x)) := by
  constructor
  have hi : Integrable (fun x ↦ 1 + t * g x) ν₀ :=
    (integrable_const 1).add ((integrable_of_abs_le hg hgb).const_mul t)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hpos),
    integral_add (integrable_const 1) ((integrable_of_abs_le hg hgb).const_mul t),
    integral_const_mul, hg0]
  simp

/-- [INC-P001, Proposition `prop:lowtilt`, parenthetical claim] For `|t| ≤ 1/G`, `G = sup |g|`,
`(1 + t g) ν₀` is a probability measure, when `∫ g dν₀ = 0`. -/
lemma isProbabilityMeasure_withDensity_one_add [IsProbabilityMeasure ν₀] (hg : Measurable g)
    (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) (hg0 : ∫ x, g x ∂ν₀ = 0) {t : ℝ}
    (ht : |t| ≤ 1 / ⨆ x, |g x|) :
    IsProbabilityMeasure (ν₀.withDensity fun x ↦ ENNReal.ofReal (1 + t * g x)) :=
  isProbabilityMeasure_withDensity_one_add_of_nonneg hg hgb hg0
    (one_add_mul_nonneg_of_abs_le hgb ht)

/-- [INC-P001, proof of Proposition `prop:lowtilt`, Setting] For `|h_k| ≤ H` and
`T ≥ 4 H² Ḡ²`, `Ḡ = G/√I`, the perturbation `δ_k = h_k/√(I T)` satisfies `|δ_k g| ≤ 1/2`. -/
lemma abs_div_sqrt_mul_le_half (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) {I H T a : ℝ} (hI0 : 0 < I)
    (hT0 : 0 ≤ T) (hT : 4 * H ^ 2 * ((⨆ y, |g y|) / Real.sqrt I) ^ 2 ≤ T) (ha : |a| ≤ H)
    (x : ℝ) : |a / Real.sqrt (I * T) * g x| ≤ 1 / 2 := by
  rcases hT0.eq_or_lt with rfl | hTpos
  · simp
  have hG := abs_le_iSup_abs hgb x
  set G := ⨆ y, |g y|
  have hsI := Real.sqrt_pos.2 hI0
  have hsT := Real.sqrt_pos.2 hTpos
  have hH : 0 ≤ H := (abs_nonneg a).trans ha
  have hkey : 2 * H * (G / Real.sqrt I) ≤ Real.sqrt T :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  rw [Real.sqrt_mul hI0.le, abs_mul, abs_div, abs_of_pos (mul_pos hsI hsT)]
  calc |a| / (Real.sqrt I * Real.sqrt T) * |g x|
      ≤ H / (Real.sqrt I * Real.sqrt T) * G := by gcongr
    _ = H * (G / Real.sqrt I) / Real.sqrt T := by field_simp
    _ ≤ 1 / 2 := by
        rw [div_le_iff₀ hsT]
        linarith

/-- [INC-P001, proof of Proposition `prop:lowtilt`, Step 6] `∫ (1 + t g)² dν₀ = 1 + t² I`,
`I = ∫ g² dν₀`, since `∫ g dν₀ = 0`: the second moment of one factor of the likelihood ratio. -/
lemma integral_one_add_mul_sq [IsProbabilityMeasure ν₀] (hg : Measurable g)
    (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) (hg0 : ∫ x, g x ∂ν₀ = 0) (t : ℝ) :
    ∫ x, (1 + t * g x) ^ 2 ∂ν₀ = 1 + t ^ 2 * ∫ x, g x ^ 2 ∂ν₀ := by
  have hgi := integrable_of_abs_le (ν₀ := ν₀) hg hgb
  have hgg : Integrable (fun x ↦ g x ^ 2) ν₀ := by
    simpa [sq] using hgi.mul_bdd hg.aestronglyMeasurable
      (Filter.Eventually.of_forall hgb.choose_spec)
  have h : ∀ x, (1 + t * g x) ^ 2 = (1 + 2 * t * g x) + t ^ 2 * g x ^ 2 := fun x ↦ by ring
  simp_rw [h]
  have h1 : Integrable (fun x ↦ 1 + 2 * t * g x) ν₀ :=
    (integrable_const 1).add (hgi.const_mul (2 * t))
  rw [integral_add h1 (hgg.const_mul _),
    integral_add (integrable_const 1) (hgi.const_mul _), integral_const_mul,
    integral_const_mul, hg0]
  simp

/-- [INC-P001, proof of Proposition `prop:lowtilt`, Step 6] The second moment of the likelihood
ratio of the `T` rounds: `∏_k (∫ (1 + δ_k g)² dν₀)^T = ∏_k (1 + δ_k² I)^T ≤ e^{|h|²} ≤ e^{K H²}`,
`δ_k = h_k/√(I T)`, for `|h_k| ≤ H`. -/
lemma prod_integral_one_add_sq_pow_le {α : Type*} [Fintype α] [IsProbabilityMeasure ν₀]
    (hg : Measurable g) (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) (hg0 : ∫ x, g x ∂ν₀ = 0) {T : ℕ}
    (hT : 0 < T) (hI0 : 0 < ∫ x, g x ^ 2 ∂ν₀) {h : α → ℝ} {H : ℝ} (hh : ∀ k, |h k| ≤ H) :
    ∏ k, (∫ x, (1 + h k / Real.sqrt ((∫ y, g y ^ 2 ∂ν₀) * T) * g x) ^ 2 ∂ν₀) ^ T ≤
      Real.exp (Fintype.card α * H ^ 2) := by
  set I := ∫ y, g y ^ 2 ∂ν₀
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hterm : ∀ k, (∫ x, (1 + h k / Real.sqrt (I * T) * g x) ^ 2 ∂ν₀) ^ T ≤
      Real.exp (H ^ 2) := fun k ↦ by
    rw [integral_one_add_mul_sq hg hgb hg0, div_pow, Real.sq_sqrt (by positivity)]
    have h1 : h k ^ 2 / (I * T) * I = h k ^ 2 / T := by field_simp
    rw [h1]
    calc (1 + h k ^ 2 / T) ^ T ≤ Real.exp (h k ^ 2 / T) ^ T :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h k ^ 2 / T)]) T
      _ = Real.exp (h k ^ 2) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          field_simp
      _ ≤ Real.exp (H ^ 2) := Real.exp_le_exp.2 (by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hh k) 2)
  calc ∏ k, (∫ x, (1 + h k / Real.sqrt (I * T) * g x) ^ 2 ∂ν₀) ^ T
      ≤ ∏ _k : α, Real.exp (H ^ 2) :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _) fun k _ ↦ hterm k
    _ = Real.exp (Fintype.card α * H ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul]

/-- `x ↦ (x - μ₀) g(x)` is integrable when `ν₀` has a finite mean and `g` is bounded. -/
lemma integrable_sub_mul [IsFiniteMeasure ν₀] (hν₀ : Integrable id ν₀) (μ₀ : ℝ)
    (hg : Measurable g) (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    Integrable (fun x ↦ (x - μ₀) * g x) ν₀ := by
  obtain ⟨B, hB⟩ := hgb
  exact (hν₀.sub (integrable_const μ₀)).mul_bdd hg.aestronglyMeasurable
    (Filter.Eventually.of_forall hB)

/-- [INC-P001, Proposition `prop:lowtilt`, last claim] Cauchy–Schwarz:
`c_g = ṁ/√I ≤ (∫ (x - μ₀)² dν₀)^{1/2}`, with `ṁ = ∫ (x - μ₀) g dν₀` and `I = ∫ g² dν₀ > 0`, in
`[0, ∞]` (the second moment may be infinite). Any `μ₀` will do. -/
lemma ofReal_div_sqrt_le [IsFiniteMeasure ν₀] (hν₀ : Integrable id ν₀) (μ₀ : ℝ)
    (hg : Measurable g) (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) (hI0 : 0 < ∫ x, g x ^ 2 ∂ν₀) :
    ENNReal.ofReal ((∫ x, (x - μ₀) * g x ∂ν₀) / Real.sqrt (∫ x, g x ^ 2 ∂ν₀)) ≤
      (∫⁻ x, ENNReal.ofReal ((x - μ₀) ^ 2) ∂ν₀) ^ (1 / 2 : ℝ) := by
  have hsI : 0 < Real.sqrt (∫ x, g x ^ 2 ∂ν₀) := Real.sqrt_pos.2 hI0
  have hint := integrable_sub_mul hν₀ μ₀ hg hgb
  have hgg : Integrable (fun x ↦ g x ^ 2) ν₀ := by
    simpa [sq] using (integrable_of_abs_le hg hgb).mul_bdd hg.aestronglyMeasurable
      (Filter.Eventually.of_forall hgb.choose_spec)
  rw [ENNReal.ofReal_div_of_pos hsI]
  refine ENNReal.div_le_of_le_mul ?_
  calc ENNReal.ofReal (∫ x, (x - μ₀) * g x ∂ν₀)
      ≤ ENNReal.ofReal (∫ x, |x - μ₀| * |g x| ∂ν₀) := by
        have habs : Integrable (fun x ↦ |x - μ₀| * |g x|) ν₀ := by
          simpa only [abs_mul] using hint.abs
        refine ENNReal.ofReal_le_ofReal (integral_mono hint habs fun x ↦ ?_)
        rw [← abs_mul]
        exact le_abs_self _
    _ = ∫⁻ x, ENNReal.ofReal |x - μ₀| * ENNReal.ofReal |g x| ∂ν₀ := by
        rw [ofReal_integral_eq_lintegral_ofReal (by simpa [abs_mul] using hint.abs)
          (Filter.Eventually.of_forall fun x ↦ by positivity)]
        simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
    _ ≤ (∫⁻ x, ENNReal.ofReal |x - μ₀| ^ (2 : ℝ) ∂ν₀) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ENNReal.ofReal |g x| ^ (2 : ℝ) ∂ν₀) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq ν₀ Real.HolderConjugate.two_two
          (by fun_prop) (by fun_prop)
    _ = (∫⁻ x, ENNReal.ofReal ((x - μ₀) ^ 2) ∂ν₀) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (Real.sqrt (∫ x, g x ^ 2 ∂ν₀)) := by
        have hsq : ∀ y : ℝ, ENNReal.ofReal |y| ^ (2 : ℝ) = ENNReal.ofReal (y ^ 2) := fun y ↦ by
          rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
        simp_rw [hsq]
        rw [← ofReal_integral_eq_lintegral_ofReal hgg
          (Filter.Eventually.of_forall fun x ↦ sq_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg hI0.le (by norm_num), Real.sqrt_eq_rpow]

/-- `∫ φ d((1 + t g) ν₀) = ∫ (1 + t g) φ dν₀` when `1 + t g ≥ 0`. -/
lemma integral_withDensity_one_add (hg : Measurable g) {t : ℝ}
    (hpos : ∀ x, 0 ≤ 1 + t * g x) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂(ν₀.withDensity fun x ↦ ENNReal.ofReal (1 + t * g x)) =
      ∫ x, (1 + t * g x) * φ x ∂ν₀ := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hpos _), smul_eq_mul]

/-- [INC-P001, proof of Proposition `prop:lowtilt`, Step 4] The mean of `ν^g_t = (1 + t g) ν₀` is
`μ₀ + t ṁ`, `ṁ = ∫ (x - μ₀) g dν₀`, since `∫ g dν₀ = 0`. -/
lemma integral_id_withDensity_one_add [IsProbabilityMeasure ν₀] (hν₀ : Integrable id ν₀)
    (hg : Measurable g) (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) (hg0 : ∫ x, g x ∂ν₀ = 0) {t : ℝ}
    (hpos : ∀ x, 0 ≤ 1 + t * g x) :
    ∫ x, x ∂(ν₀.withDensity fun x ↦ ENNReal.ofReal (1 + t * g x)) =
      ∫ x, x ∂ν₀ + t * ∫ x, (x - ∫ y, y ∂ν₀) * g x ∂ν₀ := by
  have hint := integrable_sub_mul hν₀ (∫ y, y ∂ν₀) hg hgb
  have hgi := integrable_of_abs_le (ν₀ := ν₀) hg hgb
  have hxg : Integrable (fun x ↦ x * g x) ν₀ := by
    refine (hint.add (hgi.const_mul (∫ y, y ∂ν₀))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]
    ring
  rw [integral_withDensity_one_add hg hpos]
  have h1 : ∀ x, (1 + t * g x) * x = x + t * (x * g x) := fun x ↦ by ring
  have h2 : ∀ x, (x - ∫ y, y ∂ν₀) * g x = x * g x - (∫ y, y ∂ν₀) * g x := fun x ↦ by ring
  simp_rw [h1, h2]
  rw [integral_add (f := fun x ↦ x) hν₀ (hxg.const_mul t), integral_const_mul,
    integral_sub hxg (hgi.const_mul _), integral_const_mul, hg0]
  simp

/-- [INC-P001, proof of Proposition `prop:lowtilt`, Step 4] The gaps of the instance
`ν^{g,T,h} = ((1 + δ_k g) ν₀)_k`, `δ_k = h_k/√(I T)`, are exactly
`Δ_k = ṁ (max_j h_j - h_k)/√(I T) = c_g (max_j h_j - h_k)/√T`, when `1 + δ_k g ≥ 0` and `ṁ ≥ 0`
(the mean of `(1 + t g) ν₀` is `μ₀ + t ṁ`, nondecreasing in `t`). -/
lemma gap_perturbation {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [IsProbabilityMeasure ν₀] (hν₀ : Integrable id ν₀)
    (hg : Measurable g) (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) (hg0 : ∫ x, g x ∂ν₀ = 0)
    (hI0 : 0 < ∫ x, g x ^ 2 ∂ν₀) (hmdot : 0 ≤ ∫ x, (x - ∫ y, y ∂ν₀) * g x ∂ν₀) {T : ℝ}
    (hT : 0 < T) {h : α → ℝ}
    (hpos : ∀ k x, 0 ≤ 1 + h k / Real.sqrt ((∫ y, g y ^ 2 ∂ν₀) * T) * g x) (k : α) :
    Bandits.gap (Kernel.ofFunOfCountable fun k ↦ ν₀.withDensity fun x ↦
        ENNReal.ofReal (1 + h k / Real.sqrt ((∫ y, g y ^ 2 ∂ν₀) * T) * g x)) k =
      (∫ x, (x - ∫ y, y ∂ν₀) * g x ∂ν₀) / Real.sqrt (∫ x, g x ^ 2 ∂ν₀) *
        ((⨆ j, h j) - h k) / Real.sqrt T := by
  set I := ∫ y, g y ^ 2 ∂ν₀
  set m := ∫ x, (x - ∫ y, y ∂ν₀) * g x ∂ν₀
  set μ₀ := ∫ y, y ∂ν₀
  have hsI := Real.sqrt_pos.2 hI0
  have hsT := Real.sqrt_pos.2 hT
  have hmean : ∀ j, ∫ x, id x ∂(ν₀.withDensity fun x ↦
      ENNReal.ofReal (1 + h j / Real.sqrt (I * T) * g x)) =
        m / Real.sqrt (I * T) * h j + μ₀ := fun j ↦ by
    rw [show (fun x : ℝ ↦ id x) = fun x ↦ x from rfl,
      integral_id_withDensity_one_add hν₀ hg hgb hg0 (hpos j)]
    ring
  have hc : 0 ≤ m / Real.sqrt (I * T) := div_nonneg hmdot (Real.sqrt_nonneg _)
  have hsup : (⨆ j, m / Real.sqrt (I * T) * h j + μ₀) =
      m / Real.sqrt (I * T) * (⨆ j, h j) + μ₀ :=
    (Monotone.map_ciSup_of_continuousAt (f := fun y ↦ m / Real.sqrt (I * T) * y + μ₀)
      (by fun_prop) (fun _ _ hxy ↦ by dsimp only; gcongr)
      (Set.finite_range _).bddAbove).symm
  simp only [Bandits.gap, Kernel.ofFunOfCountable, Kernel.coe_mk, hmean]
  rw [hsup, Real.sqrt_mul hI0.le]
  field_simp
  ring

/-- [INC-P001, proof of Proposition `prop:lowtilt`, Step 6] The remainder
`q(u) = log(1 + u) - u + u²/2` of the logarithm: `|q(u)| ≤ ∑_{n ≥ 3} |u|ⁿ/3 = |u|³/(3(1 - |u|))
≤ (2/3)|u|³` for `|u| ≤ 1/2`. -/
lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 / 3 * |u| ^ 3 := by
  have hu1 : |-u| < 1 := by rw [abs_neg]; linarith
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one hu1
  rw [sub_neg_eq_add] at hs
  have htail := (hasSum_nat_add_iff' 2).2 hs
  have hg : HasSum (fun n : ℕ ↦ |u| ^ 3 / 3 * |u| ^ n) (|u| ^ 3 / 3 * (1 - |u|)⁻¹) :=
    (hasSum_geometric_of_lt_one (abs_nonneg u) (by linarith)).mul_left _
  have hle := htail.norm_le_of_bounded hg fun n ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) + 1)]
    calc |u| ^ (n + 2 + 1) / ((n + 2 : ℕ) + 1 : ℝ) ≤ |u| ^ (n + 2 + 1) / 3 := by
          gcongr
          push_cast
          linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      _ = |u| ^ 3 / 3 * |u| ^ n := by ring
  have hsum : -Real.log (1 + u) - ∑ i ∈ Finset.range 2, (-u) ^ (i + 1) / (i + 1 : ℝ) =
      -(Real.log (1 + u) - (u - u ^ 2 / 2)) := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum, norm_neg, Real.norm_eq_abs] at hle
  refine hle.trans ?_
  have h1 : 1 / 2 ≤ 1 - |u| := by linarith
  have h2 : (1 - |u|)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  calc |u| ^ 3 / 3 * (1 - |u|)⁻¹ ≤ |u| ^ 3 / 3 * 2 := by gcongr
    _ = 2 / 3 * |u| ^ 3 := by ring

/-- [INC-P001, proof of Proposition `prop:lowtilt`, Step 6, third bullet] For `|h_k| ≤ H`,
`T ≥ 4 H² Ḡ²` and any points `z_j`, the remainders of the logarithm in `log L_h` satisfy
`∑_{j < T} |q(δ_k g(z_j))| ≤ T (2/3) (H Ḡ/√T)³ = (2/3) H³ Ḡ³/√T`, `δ_k = h_k/√(I T)`,
`Ḡ = G/√I`. -/
lemma sum_abs_log_one_add_sub_le (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) {I H a : ℝ} {T : ℕ}
    (hI0 : 0 < I) (hT : 4 * H ^ 2 * ((⨆ y, |g y|) / Real.sqrt I) ^ 2 ≤ T) (ha : |a| ≤ H)
    (z : ℕ → ℝ) :
    ∑ j ∈ Finset.range T, |Real.log (1 + a / Real.sqrt (I * T) * g (z j)) -
        (a / Real.sqrt (I * T) * g (z j) - (a / Real.sqrt (I * T) * g (z j)) ^ 2 / 2)| ≤
      2 / 3 * (H ^ 3 * ((⨆ y, |g y|) / Real.sqrt I) ^ 3) / Real.sqrt T := by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp
  set G := ⨆ y, |g y|
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hTpos
  have hsI := Real.sqrt_pos.2 hI0
  have hsT := Real.sqrt_pos.2 hT'
  have hH : 0 ≤ H := (abs_nonneg a).trans ha
  have hG : 0 ≤ G := (abs_nonneg _).trans (abs_le_iSup_abs hgb 0)
  -- `|δ_k g(z)| ≤ H Ḡ/√T`
  have hδ : ∀ x, |a / Real.sqrt (I * T) * g x| ≤ H * (G / Real.sqrt I) / Real.sqrt T :=
    fun x ↦ by
      rw [Real.sqrt_mul hI0.le, abs_mul, abs_div, abs_of_pos (mul_pos hsI hsT)]
      calc |a| / (Real.sqrt I * Real.sqrt T) * |g x|
          ≤ H / (Real.sqrt I * Real.sqrt T) * G := by gcongr; exact abs_le_iSup_abs hgb x
        _ = H * (G / Real.sqrt I) / Real.sqrt T := by field_simp
  calc ∑ j ∈ Finset.range T, |Real.log (1 + a / Real.sqrt (I * T) * g (z j)) -
        (a / Real.sqrt (I * T) * g (z j) - (a / Real.sqrt (I * T) * g (z j)) ^ 2 / 2)|
      ≤ ∑ _j ∈ Finset.range T, 2 / 3 * (H * (G / Real.sqrt I) / Real.sqrt T) ^ 3 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine (abs_log_one_add_sub_le
          (abs_div_sqrt_mul_le_half hgb hI0 hT'.le hT ha (z j))).trans ?_
        gcongr
        exact hδ (z j)
    _ = 2 / 3 * (H ^ 3 * (G / Real.sqrt I) ^ 3) / Real.sqrt T := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h3 : Real.sqrt T ^ 3 = T * Real.sqrt T := by
          rw [pow_succ, Real.sq_sqrt hT'.le]
        rw [div_pow, mul_pow, h3]
        field_simp

/-- [INC-P001, proof of Proposition `prop:lowtilt`, Step 6, second bullet] For i.i.d. `D_j`
(here `ḡ(Z_{k,j})²`) of mean `1` and finite second moment,
`E[(T⁻¹ ∑_{j < T} D_j - 1)²] = Var(D_0)/T ≤ E[D_0²]/T` (with `E[D_0²] = m₄`, the paper's
`‖Q_k - 1‖_{L²} ≤ (m₄/T)^{1/2}`). -/
lemma integral_sq_mean_sub_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : ℕ → Ω → ℝ} (hDm : ∀ j, Measurable (D j))
    (hDi : iIndepFun D P) (hDd : ∀ j, IdentDistrib (D j) (D 0) P P) (hD2 : MemLp (D 0) 2 P)
    (hDmean : ∫ ω, D 0 ω ∂P = 1) {T : ℕ} (hT : 0 < T) :
    ∫ ω, ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, D j ω - 1) ^ 2 ∂P ≤
      (∫ ω, D 0 ω ^ 2 ∂P) / T := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have h : ∀ ω, ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, D j ω - 1) ^ 2 =
      ((T : ℝ) ^ 2)⁻¹ * (∑ j ∈ Finset.range T, (D j ω - 1)) ^ 2 := fun ω ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  simp_rw [h]
  rw [integral_const_mul, integral_sq_sum_sub hDm hDi hDd hD2 hDmean T]
  have hv := variance_le_expectation_sq (hDm 0).aestronglyMeasurable (μ := P)
  calc ((T : ℝ) ^ 2)⁻¹ * (T * variance (D 0) P) = variance (D 0) P / T := by
        field_simp
    _ ≤ (∫ ω, D 0 ω ^ 2 ∂P) / T := by
        gcongr
        simpa using hv

/-- `|e^a - e^b| ≤ |a - b| (e^a + e^b)`, from Tau Ceti's `Real.abs_exp_sub_exp_le` with
`M = max a b`. -/
lemma abs_exp_sub_exp_le_mul_add (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  refine (Real.abs_exp_sub_exp_le (le_max_left a b) (le_max_right a b)).trans ?_
  rw [mul_comm]
  gcongr
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith [Real.exp_pos a]
  · rw [max_eq_left h]; linarith [Real.exp_pos b]

/-- [INC-P001, proof of Proposition `prop:lowtilt`, Step 6, last sentence] If
`‖a - b‖_{L²} ≤ λ` and `E[e^{2a}], E[e^{2b}] ≤ C`, then `E|e^a - e^b| ≤ 2 √C λ`: from
`|e^a - e^b| ≤ |a - b| (e^a + e^b)` and Cauchy–Schwarz. With `a = log L_h`, `b = log M_h` and
`C = e^{K H²}` it is the paper's `E|L_h - M_h| ≤ 2 e^{K H²/2} λ'_T`. All in `[0, ∞]`. -/
lemma lintegral_abs_exp_sub_exp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : Ω → ℝ} (ha : AEMeasurable a P) (hb : AEMeasurable b P) {lam C : ℝ} (hlam : 0 ≤ lam)
    (hab : ∫⁻ ω, ENNReal.ofReal ((a ω - b ω) ^ 2) ∂P ≤ ENNReal.ofReal (lam ^ 2))
    (hA : ∫⁻ ω, ENNReal.ofReal (Real.exp (a ω) ^ 2) ∂P ≤ ENNReal.ofReal C)
    (hB : ∫⁻ ω, ENNReal.ofReal (Real.exp (b ω) ^ 2) ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ENNReal.ofReal |Real.exp (a ω) - Real.exp (b ω)| ∂P ≤
      ENNReal.ofReal (2 * Real.sqrt C * lam) := by
  have hsq : ∀ y : ℝ, ENNReal.ofReal |y| ^ (2 : ℝ) = ENNReal.ofReal (y ^ 2) := fun y ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  have hf : AEMeasurable (fun ω ↦ ENNReal.ofReal |a ω - b ω|) P := by fun_prop
  -- Cauchy–Schwarz for one of the two terms
  have hCS : ∀ c : Ω → ℝ, AEMeasurable c P →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c ω) ^ 2) ∂P ≤ ENNReal.ofReal C →
      ∫⁻ ω, ENNReal.ofReal |a ω - b ω| * ENNReal.ofReal |Real.exp (c ω)| ∂P ≤
        ENNReal.ofReal lam * ENNReal.ofReal (Real.sqrt C) := fun c hc hcC ↦ by
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf
      (by fun_prop)).trans ?_
    simp_rw [hsq]
    have h1 : (∫⁻ ω, ENNReal.ofReal ((a ω - b ω) ^ 2) ∂P) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal lam := by
      refine (ENNReal.rpow_le_rpow hab (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hlam]
    have h2 : (∫⁻ ω, ENNReal.ofReal (Real.exp (c ω) ^ 2) ∂P) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt C) := by
      refine (ENNReal.rpow_le_rpow hcC (by norm_num)).trans_eq ?_
      rcases le_or_gt 0 C with hC | hC
      · rw [ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), ← Real.sqrt_eq_rpow]
      · rw [ENNReal.ofReal_of_nonpos hC.le, Real.sqrt_eq_zero'.2 hC.le,
          ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.ofReal_zero]
    exact mul_le_mul' h1 h2
  calc ∫⁻ ω, ENNReal.ofReal |Real.exp (a ω) - Real.exp (b ω)| ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal |a ω - b ω| * ENNReal.ofReal |Real.exp (a ω)| +
          ENNReal.ofReal |a ω - b ω| * ENNReal.ofReal |Real.exp (b ω)|) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity), abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _), ← mul_add]
        exact ENNReal.ofReal_le_ofReal (abs_exp_sub_exp_le_mul_add _ _)
    _ = ∫⁻ ω, ENNReal.ofReal |a ω - b ω| * ENNReal.ofReal |Real.exp (a ω)| ∂P +
          ∫⁻ ω, ENNReal.ofReal |a ω - b ω| * ENNReal.ofReal |Real.exp (b ω)| ∂P :=
        lintegral_add_left' (by fun_prop) _
    _ ≤ ENNReal.ofReal lam * ENNReal.ofReal (Real.sqrt C) +
          ENNReal.ofReal lam * ENNReal.ofReal (Real.sqrt C) :=
        add_le_add (hCS a ha hA) (hCS b hb hB)
    _ = ENNReal.ofReal (2 * Real.sqrt C * lam) := by
        rw [← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Incognita.P001
