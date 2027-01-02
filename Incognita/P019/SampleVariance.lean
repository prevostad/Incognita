/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Distributions.Gaussian.SampleVariance
public import Incognita.P019.GuardGaussian
public import LMLExplore.Probability.Distributions.Gaussian.Real
public import TauCeti.Algebra.BigOperators.Finset.SquaredDeviation

/-! # P019, `cor:families`(c): the mean and the variance of a Gaussian sample

Let `y_1, …, y_n` be independent of law `𝒩(m, v)`, with mean `ȳ` and sum of squared deviations
`V = ∑ (y_i - ȳ)²`. These are the tools for the policy of [CHK18] (`ChkGaussian.lean`).

* `indepFun_mean_sum_sq_sub_mean`: `ȳ` is independent of `V` (Fisher).
* `integral_exp_neg_mul_sum_sq_sub_mean`: `E e^{-λ V} = (1 + 2 λ v)^{-(n-1)/2}` for `λ ≥ 0`, by
  division: `∑ (y_i - m)² = V + n (ȳ - m)²`, and the two terms are independent.
* `measureReal_student_le`: `P(ε + x √(V/n) ≤ m - ȳ) ≤ e^{-n ε² / (2v)} (1 + x²)^{-(n-1)/2}`, by the
  Gaussian tail of `ȳ` given `V`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal NNReal

namespace Incognita.P019

section Sample

variable {m : ℝ} {v : ℝ≥0} {n : ℕ}

/-- The coordinates of a sample are independent. -/
lemma iIndepFun_eval_pi_gaussianReal :
    iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i)
      (Measure.pi fun _ : Fin n ↦ gaussianReal m v) :=
  iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal m v) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- The coordinates of a sample have the law `𝒩(m, v)`. -/
lemma hasLaw_eval_pi_gaussianReal (i : Fin n) :
    HasLaw (fun y : Fin n → ℝ ↦ y i) (gaussianReal m v)
      (Measure.pi fun _ : Fin n ↦ gaussianReal m v) :=
  (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal m v) i).hasLaw

/-- The mean of a Gaussian sample is independent of the sum of the squared deviations from it. -/
lemma indepFun_mean_sum_sq_sub_mean :
    IndepFun (fun y : Fin n → ℝ ↦ (∑ i, y i) / n) (fun y ↦ ∑ i, (y i - (∑ j, y j) / n) ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal m v) := by
  have h := iIndepFun_eval_pi_gaussianReal.indepFun_sum_sum_sub_sq_gaussianReal
    (hasLaw_eval_pi_gaussianReal (m := m) (v := v) (n := n))
  rw [Fintype.card_fin] at h
  have hφ : Measurable fun a : ℝ ↦ a / n := by fun_prop
  exact IndepFun.comp h hφ measurable_id

/-- `E e^{-λ V} = (1 + 2 λ v)^{-(n-1)/2}` for the sum `V` of the squared deviations of a sample of
size `n ≥ 1` from its mean, and `λ ≥ 0`. -/
lemma integral_exp_neg_mul_sum_sq_sub_mean (m : ℝ) (v : ℝ≥0) (hn : n ≠ 0) {l : ℝ} (hl : 0 ≤ l) :
    ∫ y : Fin n → ℝ, Real.exp (-l * ∑ i, (y i - (∑ j, y j) / n) ^ 2)
      ∂(Measure.pi fun _ : Fin n ↦ gaussianReal m v) = (√(1 + 2 * l * v))⁻¹ ^ (n - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : 0 < 1 + 2 * l * v := by positivity
  have hmgf (a : ℝ) (w : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
      ∫ y, Real.exp (-c * (y - a) ^ 2) ∂gaussianReal a w = (√(1 + 2 * c * w))⁻¹ := by
    have hcw : 0 ≤ c * w := by positivity
    have h := LMLExplore.mgf_sub_sq_gaussianReal a w (t := -c) (by linarith)
    rw [mgf] at h
    rw [h]
    congr 2
    ring
  set μ := Measure.pi fun _ : Fin n ↦ gaussianReal m v
  have hsq (y : Fin n → ℝ) : ∑ i, (y i - m) ^ 2 =
      ∑ i, (y i - (∑ j, y j) / n) ^ 2 + n * (m - (∑ j, y j) / n) ^ 2 := by
    simpa using sum_sq_sub_mean univ y m
  -- the total, by independence of the coordinates
  have htot : ∫ y : Fin n → ℝ, Real.exp (-l * ∑ i, (y i - m) ^ 2) ∂μ =
      (√(1 + 2 * l * v))⁻¹ ^ n := by
    simp_rw [mul_sum, Real.exp_sum]
    rw [integral_fintype_prod_eq_pow (fun x ↦ Real.exp (-l * (x - m) ^ 2)), Fintype.card_fin,
      hmgf m v hl]
  -- the term of the mean
  have hlaw : HasLaw (fun y : Fin n → ℝ ↦ ∑ i, y i) (gaussianReal (n * m) (n * v)) μ := by
    simpa using iIndepFun_eval_pi_gaussianReal.hasLaw_sum_gaussianReal (m := fun _ ↦ m)
      (v := fun _ ↦ v) hasLaw_eval_pi_gaussianReal univ
  have hmean : ∫ y : Fin n → ℝ, Real.exp (-l * (n * (m - (∑ j, y j) / n) ^ 2)) ∂μ =
      (√(1 + 2 * l * v))⁻¹ := by
    have h2 : 1 + 2 * (l / n) * ((n * v : ℝ≥0) : ℝ) = 1 + 2 * l * v := by
      push_cast
      field_simp
    have h := hmgf (n * m) (n * v) (c := l / n) (by positivity)
    rw [h2, ← hlaw.integral_comp (by fun_prop)] at h
    rw [← h]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Function.comp_apply]
    congr 1
    field_simp
    ring
  have hind := (indepFun_mean_sum_sq_sub_mean (m := m) (v := v) (n := n)).comp
    (φ := fun a ↦ Real.exp (-l * (n * (m - a) ^ 2))) (ψ := fun w ↦ Real.exp (-l * w))
    (by fun_prop) (by fun_prop)
  have hprod := hind.integral_fun_mul_eq_mul_integral
    (Continuous.aestronglyMeasurable (by fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop))
  simp only [Function.comp_apply, ← Real.exp_add, ← mul_add] at hprod
  simp_rw [add_comm ((n : ℝ) * _), ← hsq] at hprod
  rw [htot, hmean] at hprod
  have hs : (√(1 + 2 * l * v))⁻¹ ≠ 0 := by positivity
  refine mul_left_cancel₀ hs (hprod.symm.trans ?_)
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn)]

/-- **The lower deviation of a Gaussian index with an unknown variance** [CHK18]: for a sample of
size `n ≥ 1`, of mean `ȳ` and variance `V / n`, and `ε, x ≥ 0`,
`P(ε + x √(V / n) ≤ m - ȳ) ≤ e^{-n ε² / (2v)} (1 + x²)^{-(n-1)/2}`. -/
lemma measureReal_student_le (m : ℝ) (hv : v ≠ 0) (hn : n ≠ 0) {ε x : ℝ} (hε : 0 ≤ ε)
    (hx : 0 ≤ x) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal m v).real
      {y | ε + x * √((∑ i, (y i - (∑ j, y j) / n) ^ 2) / n) ≤ m - (∑ i, y i) / n} ≤
      Real.exp (-(ε ^ 2 / (2 * v) * n)) * (√(1 + x ^ 2))⁻¹ ^ (n - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  set μ := Measure.pi fun _ : Fin n ↦ gaussianReal m v
  let A : (Fin n → ℝ) → ℝ := fun y ↦ (∑ i, y i) / n
  let W : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i, (y i - (∑ j, y j) / n) ^ 2
  have hA : Measurable A := by fun_prop
  have hW : Measurable W := by fun_prop
  have hind : IndepFun A W μ := indepFun_mean_sum_sq_sub_mean
  have hE : MeasurableSet {p : ℝ × ℝ | ε + x * √(p.2 / n) ≤ m - p.1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hl : (0 : ℝ) ≤ x ^ 2 / (2 * v) := by positivity
  have hlv : 1 + 2 * (x ^ 2 / (2 * v)) * v = 1 + x ^ 2 := by field_simp
  have hint := integral_exp_neg_mul_sum_sq_sub_mean m v hn hl
  rw [hlv] at hint
  have hmeas : Measurable fun y : Fin n → ℝ ↦ Real.exp (-(x ^ 2 / (2 * v)) * W y) := by fun_prop
  have key : μ {y | ε + x * √(W y / n) ≤ m - A y} ≤ ENNReal.ofReal
      (Real.exp (-(ε ^ 2 / (2 * v) * n)) * (√(1 + x ^ 2))⁻¹ ^ (n - 1)) := by
    calc μ {y | ε + x * √(W y / n) ≤ m - A y}
        = (μ.map fun y ↦ (A y, W y)) {p : ℝ × ℝ | ε + x * √(p.2 / n) ≤ m - p.1} :=
          (Measure.map_apply (hA.prodMk hW) hE).symm
      _ = ∫⁻ w, μ.map A {a | ε + x * √(w / n) ≤ m - a} ∂(μ.map W) := by
          rw [(indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hW.aemeasurable).1 hind,
            Measure.prod_apply_symm hE]
          rfl
      _ = ∫⁻ y, μ.map A {a | ε + x * √(W y / n) ≤ m - a} ∂μ :=
          lintegral_map (measurable_measure_prodMk_right hE) hW
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-(ε ^ 2 / (2 * v) * n))) *
            ENNReal.ofReal (Real.exp (-(x ^ 2 / (2 * v)) * W y)) ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          have hW0 : 0 ≤ W y := sum_nonneg fun _ _ ↦ sq_nonneg _
          have hδ : 0 ≤ ε + x * √(W y / n) := by positivity
          rw [Measure.map_apply hA (measurableSet_le measurable_const (by fun_prop)),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ofReal_measureReal]
          refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
            ((measureReal_pi_gaussian_le m v (Nat.one_le_iff_ne_zero.2 hn) hδ
              (Or.inr rfl)).trans ?_))
          · congr 1
            ext z
            simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, neg_mul, one_mul, neg_sub]
          · rw [← Real.exp_add, Real.exp_le_exp]
            have hsq : √(W y / n) ^ 2 = W y / n := Real.sq_sqrt (by positivity)
            have h3 : (ε ^ 2 + x ^ 2 * (W y / n)) / (2 * v) * n ≤
                (ε + x * √(W y / n)) ^ 2 / (2 * v) * n := by
              gcongr
              nlinarith [mul_nonneg hε (mul_nonneg hx (Real.sqrt_nonneg (W y / n)))]
            have h4 : (ε ^ 2 + x ^ 2 * (W y / n)) / (2 * v) * n =
                ε ^ 2 / (2 * v) * n + x ^ 2 / (2 * v) * W y := by field_simp
            linarith
      _ = _ := by
          have hi : Integrable (fun y : Fin n → ℝ ↦ Real.exp (-(x ^ 2 / (2 * v)) * W y)) μ := by
            refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun y ↦ ?_)
            have hW0 : 0 ≤ W y := sum_nonneg fun _ _ ↦ sq_nonneg _
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hl) hW0
          rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hi
            (.of_forall fun _ ↦ (Real.exp_pos _).le), hint,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) key

end Sample

end Incognita.P019
