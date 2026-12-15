/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P007.Kurtosis
public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `prop:kinfty`(i): the largest atom of a law of kurtosis at most `κ`

Proof of the frozen statement `Incognita.Statements.P005.largest_atom` ([INC-P005, Proposition
`prop:kinfty`(i)], which is [INC-P005, Lemma `lem:atom`] with the mass of the two-point law).

The bound `Q({y}) ≤ q_κ` follows the paper's proof, with its Jensen step written as two
Cauchy–Schwarz inequalities on `Q` restricted to `{y}ᶜ`: with `Z = X - m(Q)`, `d = y - m(Q)`,
`q = Q({y})` and `I_k = ∫_{{y}ᶜ} Z^k dQ`, `I₁² ≤ (1 - q) I₂` and `I₂² ≤ (1 - q) I₄`
(`le_kurtLargestAtom_of_moments`, the algebra, then `measure_singleton_le_kurtLargestAtom`).
The two-point law is Mathlib's Bernoulli law `Ber(y, y', q)` (`twoPoint_eq_bernoulliMeasure`);
its integrals come from `integral_bernoulliMeasure` (`integral_twoPoint`, `kurtosis_twoPoint`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-! ### The bound on the atoms -/

/-- The algebra of [INC-P005, proof of Lemma `lem:atom`]: let `q ∈ [0, 1]`, `s > 0`, `d`, `I₁`,
`I₂`, `I₄` be reals with `q d + I₁ = 0`, `q d² + I₂ = s`, `q d⁴ + I₄ ≤ κ s²`, and such that the
quadratic forms `a ↦ I₂ - 2 a I₁ + a² (1 - q)` and `b ↦ I₄ - 2 b I₂ + b² (1 - q)` are nonnegative
(Cauchy–Schwarz on `{y}ᶜ`). Then `q ≤ q_κ`. With `A = q d²`: `A ≤ (1 - q) s` and
`q (1 - q) κ s² ≥ q (s - A)² + (1 - q) A² ≥ s² (q³ + (1 - q)³)`, so `q (1 - q) (κ + 3) ≥ 1`. -/
lemma le_kurtLargestAtom_of_moments {κ : ℝ} (hκ : 1 < κ) {q s d I₁ I₂ I₄ : ℝ} (hq1 : q ≤ 1)
    (hs : 0 < s) (h1 : q * d + I₁ = 0) (h2 : q * d ^ 2 + I₂ = s) (h4 : q * d ^ 4 + I₄ ≤ κ * s ^ 2)
    (ha : ∀ a, 0 ≤ I₂ - 2 * a * I₁ + a ^ 2 * (1 - q))
    (hb : ∀ b, 0 ≤ I₄ - 2 * b * I₂ + b ^ 2 * (1 - q)) :
    q ≤ kurtLargestAtom κ := by
  obtain ⟨hk1, hk2⟩ := kurtLargestAtom_mem_Ioo hκ
  have hkq := kurtLargestAtom_mul_one_sub hκ
  rcases le_or_gt q (1 / 2) with hq | hq
  · linarith
  rcases eq_or_lt_of_le hq1 with rfl | hq1'
  · -- `q = 1`: then `d = 0` and `I₂ = s > 0`, against the second form
    exfalso
    simp only [sub_self, mul_zero, add_zero, one_mul] at ha hb h1 h2
    have hI₁ : I₁ = 0 := by
      by_contra hI₁
      have := ha ((I₂ + 1) / (2 * I₁))
      have e : 2 * ((I₂ + 1) / (2 * I₁)) * I₁ = I₂ + 1 := by field_simp
      linarith
    have hI₂ : I₂ = s := by
      have hd : d = 0 := by linarith
      rw [hd] at h2
      linarith
    have := hb ((I₄ + 1) / (2 * I₂))
    have e : 2 * ((I₄ + 1) / (2 * I₂)) * I₂ = I₄ + 1 := by field_simp [hI₂ ▸ hs.ne']
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - q := ⟨_, rfl⟩
  rw [← hw] at ha hb
  have hw0 : 0 < w := by linarith
  have hqw : q = 1 - w := by linarith
  -- the two Cauchy–Schwarz inequalities
  have hcs1 : I₁ ^ 2 ≤ w * I₂ := by
    have := ha (I₁ / w)
    have e : I₂ - 2 * (I₁ / w) * I₁ + (I₁ / w) ^ 2 * w = (w * I₂ - I₁ ^ 2) / w := by
      field_simp
      ring
    rw [e, le_div_iff₀ hw0] at this
    linarith
  have hcs2 : I₂ ^ 2 ≤ w * I₄ := by
    have := hb (I₂ / w)
    have e : I₄ - 2 * (I₂ / w) * I₂ + (I₂ / w) ^ 2 * w = (w * I₄ - I₂ ^ 2) / w := by
      field_simp
      ring
    rw [e, le_div_iff₀ hw0] at this
    linarith
  obtain ⟨A, hA⟩ : ∃ A, A = q * d ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by linarith
  have hI₂ : I₂ = s - A := by linarith
  have hI₁ : I₁ ^ 2 = q * A := by
    have : I₁ = -(q * d) := by linarith
    rw [this, hA]
    ring
  have hAle : A ≤ w * s := by
    have h : q * A ≤ w * (s - A) := by rw [← hI₁, ← hI₂]; exact hcs1
    have e : A = q * A + w * A := by rw [hqw]; ring
    linarith
  have hd4 : q * (q * d ^ 4) = A ^ 2 := by rw [hA]; ring
  -- `q (s - A)² ≤ w (q κ s² - A²)`
  have hmain : q * (s - A) ^ 2 ≤ w * (q * κ * s ^ 2 - A ^ 2) := by
    have h4' : q * I₄ ≤ q * κ * s ^ 2 - A ^ 2 := by
      have := mul_le_mul_of_nonneg_left h4 hq0.le
      nlinarith
    have h2' : (s - A) ^ 2 ≤ w * I₄ := by rw [← hI₂]; exact hcs2
    have := mul_le_mul_of_nonneg_left h2' hq0.le
    have := mul_le_mul_of_nonneg_left h4' hw0.le
    nlinarith
  -- `F(A) ≥ F(w s)`, `F(A) = q (s - A)² + w A²`
  have hF : s ^ 2 * (q ^ 3 + w ^ 3) ≤ q * (s - A) ^ 2 + w * A ^ 2 := by
    have e : q * (s - A) ^ 2 + w * A ^ 2 - s ^ 2 * (q ^ 3 + w ^ 3) =
        (w * s - A) * (2 * q * s - A - w * s) := by
      rw [hqw]
      ring
    have h1' : 0 ≤ w * s - A := by linarith
    have h2' : 0 ≤ 2 * q * s - A - w * s := by nlinarith
    nlinarith [mul_nonneg h1' h2']
  have hkey : 1 ≤ q * w * (κ + 3) := by
    have h3 : q ^ 3 + w ^ 3 = 1 - 3 * (q * w) := by rw [hqw]; ring
    have h5 : s ^ 2 * (1 - 3 * (q * w)) ≤ s ^ 2 * (q * w * κ) := by
      rw [← h3]
      have e : s ^ 2 * (q * w * κ) = w * (q * κ * s ^ 2 - A ^ 2) + w * A ^ 2 := by ring
      linarith
    have := le_of_mul_le_mul_left h5 (by positivity)
    linarith
  by_contra hlt
  rw [not_le] at hlt
  have hlt' : q * w < kurtLargestAtom κ * (1 - kurtLargestAtom κ) := by
    rw [hqw]
    nlinarith
  rw [hkq] at hlt'
  have h3 : 0 < κ + 3 := by linarith
  rw [lt_div_iff₀ h3] at hlt'
  linarith

/-- The central moments of a law with a finite fourth moment are integrable: `(x - m)^k` for
`k ≤ 4`, from `|z|^k ≤ 1 + z⁴` and P007's `integrable_pow_four_affine`. -/
lemma integrable_sub_pow {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (h4 : Integrable (fun x ↦ x ^ 4) Q) (m : ℝ) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun x ↦ (x - m) ^ k) Q := by
  have h4' : Integrable (fun x ↦ (x - m) ^ 4) Q := by
    simpa [sub_eq_neg_add] using Incognita.P007.integrable_pow_four_affine h4 (-m) 1
  refine Integrable.mono' ((integrable_const 1).add h4') (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, Pi.add_apply]
  rcases le_total |x - m| 1 with h | h
  · have : |x - m| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) h
    linarith [show 0 ≤ (x - m) ^ 4 by positivity]
  · have : |x - m| ^ k ≤ |x - m| ^ 4 := pow_le_pow_right₀ h hk
    rw [show (x - m) ^ 4 = |x - m| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
    linarith

/-- [INC-P005, Lemma `lem:atom`, first claim] For `κ > 1`, every `Q ∈ 𝓗_κ` and every `y`,
`Q({y}) ≤ q_κ`: the integrals of `(x - m)^k` over `ℝ` split into the atom and `{y}ᶜ`, and
`∫_{{y}ᶜ} ((x - m) - a)² dQ ≥ 0`, `∫_{{y}ᶜ} ((x - m)² - b)² dQ ≥ 0` give the hypotheses of
`le_kurtLargestAtom_of_moments`. -/
lemma measure_singleton_le_kurtLargestAtom {κ : ℝ} (hκ : 1 < κ) {Q : Measure ℝ}
    (hQ : Q ∈ kurtosisLaws κ) (y : ℝ) :
    Q {y} ≤ ENNReal.ofReal (kurtLargestAtom κ) := by
  obtain ⟨hprob, h4, hvar, hkurt⟩ := hQ
  set m := ∫ x, id x ∂Q with hm
  have hi : ∀ k ≤ 4, Integrable (fun x ↦ (x - m) ^ k) Q := fun k hk ↦ integrable_sub_pow h4 m hk
  have hys : MeasurableSet ({y} : Set ℝ) := measurableSet_singleton y
  -- the integral of `(x - m)^k` is the atom plus the integral over `{y}ᶜ`
  have hsplit : ∀ k ≤ 4, ∫ x, (x - m) ^ k ∂Q =
      Q.real {y} * (y - m) ^ k + ∫ x in {y}ᶜ, (x - m) ^ k ∂Q := fun k hk ↦ by
    rw [← integral_add_compl hys (hi k hk), integral_singleton, smul_eq_mul]
  have hc : Q.real ({y}ᶜ) = 1 - Q.real {y} := probReal_compl_eq_one_sub hys
  have h1 : ∫ x, (x - m) ^ 1 ∂Q = 0 := by
    simp only [pow_one]
    have hid : Integrable (fun x : ℝ ↦ x) Q :=
      Incognita.P007.integrable_id_of_integrable_pow_four h4
    rw [integral_sub hid (integrable_const m)]
    simp [hm]
  have h2 : ∫ x, (x - m) ^ 2 ∂Q = variance id Q := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    rfl
  have h4' : ∫ x, (x - m) ^ 4 ∂Q ≤ κ * variance id Q ^ 2 := by
    have hc4 : centralMoment id 4 Q = ∫ x, (x - m) ^ 4 ∂Q := rfl
    rw [kurtosis, div_le_iff₀ (by positivity), hc4] at hkurt
    exact hkurt
  rw [← ofReal_measureReal (measure_ne_top Q {y})]
  refine ENNReal.ofReal_le_ofReal (le_kurtLargestAtom_of_moments hκ (I₁ :=
    ∫ x in {y}ᶜ, (x - m) ^ 1 ∂Q) (I₂ := ∫ x in {y}ᶜ, (x - m) ^ 2 ∂Q)
    (I₄ := ∫ x in {y}ᶜ, (x - m) ^ 4 ∂Q) (d := y - m)
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ prob_le_one)) hvar
    ?_ ?_ ?_ ?_ ?_)
  · have := hsplit 1 (by norm_num)
    rw [h1, pow_one] at this
    linarith
  · have := hsplit 2 (by norm_num)
    rw [h2] at this
    linarith
  · have := hsplit 4 (by norm_num)
    linarith
  · intro a
    have e : ∫ x in {y}ᶜ, ((x - m) - a) ^ 2 ∂Q = ∫ x in {y}ᶜ, (x - m) ^ 2 ∂Q -
        2 * a * ∫ x in {y}ᶜ, (x - m) ^ 1 ∂Q + a ^ 2 * Q.real ({y}ᶜ) := by
      have hf : (fun x ↦ ((x - m) - a) ^ 2) =
          fun x ↦ ((x - m) ^ 2 - 2 * a * (x - m) ^ 1) + a ^ 2 := by
        ext x
        ring
      have hA : Integrable (fun x ↦ (x - m) ^ 2 - 2 * a * (x - m) ^ 1) (Q.restrict {y}ᶜ) :=
        ((hi 2 (by norm_num)).sub ((hi 1 (by norm_num)).const_mul _)).restrict
      have hB : Integrable (fun x ↦ 2 * a * (x - m) ^ 1) (Q.restrict {y}ᶜ) :=
        ((hi 1 (by norm_num)).const_mul _).restrict
      rw [hf, integral_add hA (integrable_const _), integral_sub (hi 2 (by norm_num)).restrict hB,
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (Q.real _)]
    rw [← hc, ← e]
    exact setIntegral_nonneg hys.compl fun x _ ↦ sq_nonneg _
  · intro b
    have e : ∫ x in {y}ᶜ, ((x - m) ^ 2 - b) ^ 2 ∂Q = ∫ x in {y}ᶜ, (x - m) ^ 4 ∂Q -
        2 * b * ∫ x in {y}ᶜ, (x - m) ^ 2 ∂Q + b ^ 2 * Q.real ({y}ᶜ) := by
      have hf : (fun x ↦ ((x - m) ^ 2 - b) ^ 2) =
          fun x ↦ ((x - m) ^ 4 - 2 * b * (x - m) ^ 2) + b ^ 2 := by
        ext x
        ring
      have hA : Integrable (fun x ↦ (x - m) ^ 4 - 2 * b * (x - m) ^ 2) (Q.restrict {y}ᶜ) :=
        ((hi 4 le_rfl).sub ((hi 2 (by norm_num)).const_mul _)).restrict
      have hB : Integrable (fun x ↦ 2 * b * (x - m) ^ 2) (Q.restrict {y}ᶜ) :=
        ((hi 2 (by norm_num)).const_mul _).restrict
      rw [hf, integral_add hA (integrable_const _), integral_sub (hi 4 le_rfl).restrict hB,
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (Q.real _)]
    rw [← hc, ← e]
    exact setIntegral_nonneg hys.compl fun x _ ↦ sq_nonneg _

/-! ### The two-point law -/

/-- The two-point law `q δ_y + (1 - q) δ_{y'}`, `q ∈ [0, 1]`, is Mathlib's Bernoulli law
`Ber(y, y', q)`. -/
lemma twoPoint_eq_bernoulliMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y y' : ℝ) :
    ENNReal.ofReal q • Measure.dirac y + ENNReal.ofReal (1 - q) • Measure.dirac y' =
      bernoulliMeasure y y' ⟨q, hq0, hq1⟩ := by
  rw [bernoulliMeasure_def, ENNReal.smul_def (unitInterval.toNNReal _),
    ENNReal.smul_def (unitInterval.toNNReal _)]
  congr 3 <;>
    simp [ENNReal.ofReal, unitInterval.toNNReal, Real.toNNReal_of_nonneg, hq0, hq1] <;> rfl

/-- The integral against the two-point law `q δ_y + (1 - q) δ_{y'}`, `q ∈ [0, 1]`: Mathlib's
`integral_bernoulliMeasure` through `twoPoint_eq_bernoulliMeasure`. -/
lemma integral_twoPoint {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y y' : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal q • Measure.dirac y + ENNReal.ofReal (1 - q) • Measure.dirac y') =
      q * f y + (1 - q) * f y' := by
  rw [twoPoint_eq_bernoulliMeasure hq0 hq1, integral_bernoulliMeasure]; rfl

/-- The two-point law is a probability measure: Mathlib's instance on `bernoulliMeasure`. -/
lemma isProbabilityMeasure_twoPoint {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y y' : ℝ) :
    IsProbabilityMeasure
      (ENNReal.ofReal q • Measure.dirac y + ENNReal.ofReal (1 - q) • Measure.dirac y') := by
  rw [twoPoint_eq_bernoulliMeasure hq0 hq1]; infer_instance

/-- [INC-P005, Lemma `lem:atom`, Step 4] The two-point law `q δ_y + (1 - q) δ_{y'}`, `q ∈ (0, 1)`,
`y' ≠ y`, has a finite fourth moment, the variance `q (1 - q) (y - y')²` and the kurtosis
`(q³ + (1 - q)³) / (q (1 - q))`. -/
lemma kurtosis_twoPoint {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {y y' : ℝ} (hy : y' ≠ y) :
    Integrable (fun x ↦ x ^ 4)
        (ENNReal.ofReal q • Measure.dirac y + ENNReal.ofReal (1 - q) • Measure.dirac y') ∧
      variance id
          (ENNReal.ofReal q • Measure.dirac y + ENNReal.ofReal (1 - q) • Measure.dirac y') =
        q * (1 - q) * (y - y') ^ 2 ∧
      kurtosis (ENNReal.ofReal q • Measure.dirac y + ENNReal.ofReal (1 - q) • Measure.dirac y') =
        (q ^ 3 + (1 - q) ^ 3) / (q * (1 - q)) := by
  have hint : ∀ (c : ℝ≥0∞) (z : ℝ), c ≠ ∞ →
      Integrable (fun x : ℝ ↦ x ^ 4) (c • Measure.dirac z) :=
    fun c z hc ↦ (integrable_dirac (by simp)).smul_measure hc
  have hmean := integral_twoPoint hq0.le hq1.le y y' id
  have hvar : variance id
      (ENNReal.ofReal q • Measure.dirac y + ENNReal.ofReal (1 - q) • Measure.dirac y') =
        q * (1 - q) * (y - y') ^ 2 := by
    rw [variance_eq_integral measurable_id.aemeasurable, hmean, integral_twoPoint hq0.le hq1.le]
    simp only [id_eq]
    ring
  refine ⟨(hint _ _ ENNReal.ofReal_ne_top).add_measure (hint _ _ ENNReal.ofReal_ne_top), hvar, ?_⟩
  have hc4 : centralMoment id 4
      (ENNReal.ofReal q • Measure.dirac y + ENNReal.ofReal (1 - q) • Measure.dirac y') =
        q * (1 - q) * (q ^ 3 + (1 - q) ^ 3) * (y - y') ^ 4 := by
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq]
    simp only [integral_twoPoint hq0.le hq1.le]
    ring
  have hD : (y - y') ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hy.symm)
  have h1q : 1 - q ≠ 0 := by linarith
  rw [kurtosis, hc4, hvar]
  field_simp

/-- [INC-P005, Lemma `lem:atom`, second claim] For `κ > 1` and `y' ≠ y`, the two-point law
`q_κ δ_y + (1 - q_κ) δ_{y'}` lies in `𝓗_κ`, gives the mass `q_κ` to `y` and has kurtosis `κ`:
`(q³ + (1 - q)³) / (q (1 - q)) = 1 / (q (1 - q)) - 3 = κ` at `q = q_κ`. -/
lemma twoPoint_kurtLargestAtom {κ : ℝ} (hκ : 1 < κ) {y y' : ℝ} (hy : y' ≠ y) :
    ENNReal.ofReal (kurtLargestAtom κ) • Measure.dirac y +
          ENNReal.ofReal (1 - kurtLargestAtom κ) • Measure.dirac y' ∈ kurtosisLaws κ ∧
      (ENNReal.ofReal (kurtLargestAtom κ) • Measure.dirac y +
          ENNReal.ofReal (1 - kurtLargestAtom κ) • Measure.dirac y') {y} =
        ENNReal.ofReal (kurtLargestAtom κ) ∧
      kurtosis (ENNReal.ofReal (kurtLargestAtom κ) • Measure.dirac y +
          ENNReal.ofReal (1 - kurtLargestAtom κ) • Measure.dirac y') = κ := by
  obtain ⟨hk1, hk2⟩ := kurtLargestAtom_mem_Ioo hκ
  have hq0 : 0 < kurtLargestAtom κ := by linarith
  obtain ⟨h4, hvar, hkurt⟩ := kurtosis_twoPoint hq0 hk2 hy
  have hkurt' : kurtosis (ENNReal.ofReal (kurtLargestAtom κ) • Measure.dirac y +
      ENNReal.ofReal (1 - kurtLargestAtom κ) • Measure.dirac y') = κ := by
    have hkq := kurtLargestAtom_mul_one_sub hκ
    have h3 : (kurtLargestAtom κ) ^ 3 + (1 - kurtLargestAtom κ) ^ 3 =
        1 - 3 * (kurtLargestAtom κ * (1 - kurtLargestAtom κ)) := by ring
    rw [hkurt, h3, hkq]
    have : κ + 3 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨⟨isProbabilityMeasure_twoPoint hq0.le hk2.le y y', h4, ?_, hkurt'.le⟩, ?_, hkurt'⟩
  · rw [hvar]
    have : 0 < (y - y') ^ 2 := by
      have : y - y' ≠ 0 := sub_ne_zero.mpr hy.symm
      positivity
    have : 0 < 1 - kurtLargestAtom κ := by linarith
    positivity
  · simp [hy.symm]

/-- [INC-P005, Proposition `prop:kinfty`(i)] Let `κ > 1`. For every `Q ∈ 𝓗_κ` and every `y ∈ ℝ`,
`Q({y}) ≤ q_κ`, with equality for the two-point law `q_κ δ_y + (1 - q_κ) δ_{y'}`, `y' ≠ y`, whose
kurtosis is `κ`. -/
theorem largest_atom {κ : ℝ} (hκ : 1 < κ) :
    (∀ Q ∈ Incognita.StochasticBandits.kurtosisLaws κ, ∀ y : ℝ,
      Q {y} ≤ ENNReal.ofReal (Incognita.StochasticBandits.kurtLargestAtom κ)) ∧
      ∀ y y' : ℝ, y' ≠ y →
        ENNReal.ofReal (Incognita.StochasticBandits.kurtLargestAtom κ) •
              MeasureTheory.Measure.dirac y +
            ENNReal.ofReal (1 - Incognita.StochasticBandits.kurtLargestAtom κ) •
              MeasureTheory.Measure.dirac y' ∈ Incognita.StochasticBandits.kurtosisLaws κ ∧
          (ENNReal.ofReal (Incognita.StochasticBandits.kurtLargestAtom κ) •
                MeasureTheory.Measure.dirac y +
              ENNReal.ofReal (1 - Incognita.StochasticBandits.kurtLargestAtom κ) •
                MeasureTheory.Measure.dirac y') {y} =
            ENNReal.ofReal (Incognita.StochasticBandits.kurtLargestAtom κ) ∧
          Incognita.StochasticBandits.kurtosis
              (ENNReal.ofReal (Incognita.StochasticBandits.kurtLargestAtom κ) •
                  MeasureTheory.Measure.dirac y +
                ENNReal.ofReal (1 - Incognita.StochasticBandits.kurtLargestAtom κ) •
                  MeasureTheory.Measure.dirac y') = κ :=
  ⟨fun _ hQ y ↦ measure_singleton_le_kurtLargestAtom hκ hQ y,
    fun _ _ hy ↦ twoPoint_kurtLargestAtom hκ hy⟩

/-- [INC-P005, Lemma `lem:atom`] Let `κ > 1`. For every `Q ∈ 𝓗_κ` and `y ∈ ℝ`, `Q({y}) ≤ q_κ`; for
`y' ≠ y`, the law `q_κ δ_y + (1 - q_κ) δ_{y'}` has kurtosis `κ`. -/
theorem atom_le {κ : ℝ} (hκ : 1 < κ) :
    (∀ Q ∈ Incognita.StochasticBandits.kurtosisLaws κ, ∀ y : ℝ,
      Q {y} ≤ ENNReal.ofReal (Incognita.StochasticBandits.kurtLargestAtom κ)) ∧
      ∀ y y' : ℝ, y' ≠ y →
        Incognita.StochasticBandits.kurtosis
            (ENNReal.ofReal (Incognita.StochasticBandits.kurtLargestAtom κ) •
                MeasureTheory.Measure.dirac y +
              ENNReal.ofReal (1 - Incognita.StochasticBandits.kurtLargestAtom κ) •
                MeasureTheory.Measure.dirac y') = κ :=
  ⟨(largest_atom hκ).1, fun _ _ hy ↦ (twoPoint_kurtLargestAtom hκ hy).2.2⟩

end Incognita.P005
