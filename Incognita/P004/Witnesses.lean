/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.Witnesses
public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED
public import Incognita.StochasticBandits.UCB
public import Mathlib.Analysis.Complex.ExponentialBounds
public import TauCeti.Probability.Distributions.Pareto.Basic

/-! # Joint satisfiability of the hypotheses of the frozen statements of P004

For each frozen statement `Incognita.Statements.P004.<name>`, the lemma
`Incognita.P004.<name>_satisfiable` exhibits an explicit instance that satisfies all its
hypotheses at once. The arms are `Bool` (two arms); IMED is `imed` (IMED with the tie rule of
LML's `argmax`, `isIMED_imed`).

* `thm:main`, `cor:optimal`: the instance `diracInst = (δ_{1/2}, δ_0)` (the arm `true` is optimal,
  the arm `false` has the gap `1/2` and `𝒦_inf(δ_0, 1/2) = log 2`), with `δ = 1/10` and `r = 2`.
  The lower bound for the learners uniformly fast convergent on `ℳ_r` (`ufc_lower_bound`) needs
  such a learner: its witness takes as hypothesis that `imed` is one, the claim of the frozen
  statement `imed_isConsistent`, since the library has no other learner proved uniformly fast
  convergent on a class of laws unbounded below.
* `thm:counter`, `cor:pareto`: the instance `paretoInst q ϖ = (P_{q,ϖ}, δ_0)`, with
  `(q, ϖ) = (3/2, 1/10)` for the tails of order `y^(-q)`, `1 < q < 2`, and `(2, 1/10)` for the
  tails of order `y^(-2)`; the tail of `P_{q,ϖ}` is `P(X ≤ -y) = ϖ y^(-q)` for `y ≥ 1`
  (`paretoLowerLaw_real_Iic_neg`), and its mean is `1 - ϖ (2q - 1)/(q - 1)`
  (`integral_id_paretoLowerLaw`).
* the properties of `𝒦_inf` (Appendix `sec:dual`: `lem:dualfacts`, `lem:optimizer`, `lem:shift`,
  `lem:subopt`, `lem:class`, `lem:pa-assumptions`): the law `δ_0` at the level `1/2`, its dual
  maximiser `λ⋆ = 2`, and the coordinates of `ℕ → ℝ` under `Measure.infinitePi fun _ ↦ δ_0` as
  an i.i.d. sequence (P000's `Incognita.P000.iid_coord`).
* the run lemmas (`lem:sup`, `lem:decomp`, `lem:termA`, `lem:termB`, `lem:termC`): `diracInst`,
  `imed`, `δ = 1/10` and `T = 1`; `lem:explore`: `diracInst` with `a₁ = true` (mean `1/2`).
* `prop:key` and `lem:moments`: `δ_0` at the level `-1` (with `γ = 2` and `γ₀ = 2`);
  `lem:three-moments`: `P_{2, 1/10}` at the level `0`, whose negative part has an infinite third
  moment (`lintegral_negPart_cube_paretoLowerLaw`); `lem:jump` and `lem:pairs`: one point.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits LMLExplore.Bandits

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

/-! ### The instance `(δ_{1/2}, δ_0)` -/

/-- The instance `(δ_{1/2}, δ_0)` on `Bool`: the arm `true` is optimal and the arm `false` has the
gap `1/2`. -/
noncomputable def diracInst : Kernel Bool ℝ :=
  Kernel.ofFunOfCountable fun b ↦ if b then Measure.dirac (1 / 2) else Measure.dirac 0

lemma diracInst_apply (b : Bool) :
    diracInst b = if b then Measure.dirac (1 / 2) else Measure.dirac 0 := rfl

instance : IsMarkovKernel diracInst :=
  ⟨fun b ↦ by cases b <;> simp only [diracInst_apply] <;> infer_instance⟩

lemma bestMean_diracInst : (⨆ a, ∫ x, id x ∂(diracInst a)) = 1 / 2 := by
  rw [iSup_bool_real]
  simp only [diracInst_apply, ↓reduceIte, Bool.false_eq_true, integral_dirac, id]
  norm_num

lemma gap_diracInst_true : gap diracInst true = 0 := by
  unfold gap
  rw [bestMean_diracInst]
  simp [diracInst_apply]

lemma gap_diracInst_false : gap diracInst false = 1 / 2 := by
  unfold gap
  rw [bestMean_diracInst]
  simp [diracInst_apply]

/-- `(δ_{1/2}, δ_0) ∈ ℳ_r^α` for every `r`. -/
lemma diracInst_mem (r : ℝ) :
    diracInst ∈ productClass fun _ : Bool ↦ semiBoundedMomentLaws r \ {Measure.dirac 1} :=
  fun b ↦ by
    cases b
    · exact ⟨dirac_mem_semiBoundedMomentLaws (by norm_num) r,
        dirac_ne_dirac (by norm_num : (0 : ℝ) ≠ 1)⟩
    · exact ⟨dirac_mem_semiBoundedMomentLaws (by norm_num) r,
        dirac_ne_dirac (by norm_num : (1 / 2 : ℝ) ≠ 1)⟩

lemma diracInst_mem_semiBoundedLaws :
    diracInst ∈ productClass fun _ : Bool ↦ semiBoundedLaws :=
  fun b ↦ semiBoundedMomentLaws_subset 1 (diracInst_mem 1 b).1

lemma kinf_diracInst_false :
    (dInf semiBoundedLaws (diracInst false) (⨆ a, ∫ x, id x ∂(diracInst a))).toReal =
      Real.log 2 := by
  rw [bestMean_diracInst, diracInst_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [dInf_semiBoundedLaws_dirac_zero (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  norm_num

lemma one_tenth_lt_kinf_diracInst :
    (1 / 10 : ℝ) < (1 - ⨆ a, ∫ x, id x ∂(diracInst a)) *
      (dInf semiBoundedLaws (diracInst false) (⨆ a, ∫ x, id x ∂(diracInst a))).toReal / 2 := by
  rw [kinf_diracInst_false, bestMean_diracInst]
  linarith [Real.log_two_gt_d9]

/-! ### `thm:main` and `cor:optimal` -/

/-- `thm:main`, the constants: `diracInst`, the optimal arm `true`, the suboptimal arm `false`, and
`δ = 1/10` in the range `(0, (1 - m⋆) 𝒦_i / 2)` of the inner claim. -/
lemma main_constants_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (j i : Bool) (δ : ℝ), IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ semiBoundedLaws) ∧ (⨆ a, ∫ x, id x ∂(ν a)) < 1 ∧
      gap ν j = 0 ∧ ν j ∈ semiBoundedMomentLaws 2 ∧ 0 < gap ν i ∧ 0 < δ ∧
      δ < (1 - ⨆ a, ∫ x, id x ∂(ν a)) *
        (dInf semiBoundedLaws (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal / 2 :=
  ⟨diracInst, true, false, 1 / 10, inferInstance, diracInst_mem_semiBoundedLaws,
    by rw [bestMean_diracInst]; norm_num, gap_diracInst_true, (diracInst_mem 2 true).1,
    by rw [gap_diracInst_false]; norm_num, by norm_num, one_tenth_lt_kinf_diracInst⟩

/-- `thm:main`, the finite-time bound: the data of `main_constants_satisfiable`, `imed` and
`T = 1`. -/
lemma imed_pullCount_le_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (j i : Bool) (δ : ℝ) (alg : Algorithm Unit Bool ℝ) (T : ℕ),
      IsMarkovKernel ν ∧ ν ∈ productClass (fun _ : Bool ↦ semiBoundedLaws) ∧
      (⨆ a, ∫ x, id x ∂(ν a)) < 1 ∧ gap ν j = 0 ∧ ν j ∈ semiBoundedMomentLaws 2 ∧
      0 < gap ν i ∧ 0 < δ ∧
      δ < (1 - ⨆ a, ∫ x, id x ∂(ν a)) *
        (dInf semiBoundedLaws (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal / 2 ∧
      IsIMED alg ∧ 1 ≤ T := by
  obtain ⟨ν, j, i, δ, h⟩ := main_constants_satisfiable
  exact ⟨ν, j, i, δ, imed, 1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, isIMED_imed, le_rfl⟩

/-- `cor:optimal`(a): `diracInst`, its arms `true` (optimal) and `false` (suboptimal), `imed`, and
`c = 2 > 1 / log 2`. -/
lemma imed_limsup_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (j i : Bool) (alg : Algorithm Unit Bool ℝ) (c : ℝ),
      IsMarkovKernel ν ∧ ν ∈ productClass (fun _ : Bool ↦ semiBoundedLaws) ∧
      (⨆ a, ∫ x, id x ∂(ν a)) < 1 ∧ gap ν j = 0 ∧ ν j ∈ semiBoundedMomentLaws 2 ∧
      0 < gap ν i ∧ IsIMED alg ∧
      1 / (dInf semiBoundedLaws (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal < c := by
  refine ⟨diracInst, true, false, imed, 2, inferInstance, diracInst_mem_semiBoundedLaws,
    by rw [bestMean_diracInst]; norm_num, gap_diracInst_true, (diracInst_mem 2 true).1,
    by rw [gap_diracInst_false]; norm_num, isIMED_imed, ?_⟩
  rw [kinf_diracInst_false, div_lt_iff₀ (Real.log_pos one_lt_two)]
  linarith [Real.log_two_gt_d9]

/-- `cor:optimal`(b), `m⋆ < 1`: `r = 2` and `diracInst`. -/
lemma best_mean_lt_one_satisfiable :
    ∃ (r : ℝ) (ν : Kernel Bool ℝ), 2 ≤ r ∧
      ν ∈ productClass fun _ : Bool ↦ semiBoundedMomentLaws r \ {Measure.dirac 1} :=
  ⟨2, diracInst, le_rfl, diracInst_mem 2⟩

/-- `cor:optimal`(b), consistency: `r = 2` and `imed`. -/
lemma imed_isConsistent_satisfiable :
    ∃ (r : ℝ) (alg : Algorithm Unit Bool ℝ), 2 ≤ r ∧ IsIMED alg :=
  ⟨2, imed, le_rfl, isIMED_imed⟩

/-- `cor:optimal`(b), the limit of `E N_i(T) / log T`: `r = 2`, `diracInst`, its suboptimal arm
`false` and `imed`. -/
lemma imed_tendsto_pullCount_satisfiable :
    ∃ (r : ℝ) (ν : Kernel Bool ℝ) (i : Bool) (alg : Algorithm Unit Bool ℝ), 2 ≤ r ∧
      IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ semiBoundedMomentLaws r \ {Measure.dirac 1}) ∧
      0 < gap ν i ∧ IsIMED alg :=
  ⟨2, diracInst, false, imed, le_rfl, inferInstance, diracInst_mem 2,
    by rw [gap_diracInst_false]; norm_num, isIMED_imed⟩

/-- `cor:optimal`(b), the limit of `R_T / log T`: `r = 2`, `diracInst` and `imed`. -/
lemma imed_tendsto_regret_satisfiable :
    ∃ (r : ℝ) (ν : Kernel Bool ℝ) (alg : Algorithm Unit Bool ℝ), 2 ≤ r ∧ IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ semiBoundedMomentLaws r \ {Measure.dirac 1}) ∧
      IsIMED alg :=
  ⟨2, diracInst, imed, le_rfl, inferInstance, diracInst_mem 2, isIMED_imed⟩

/-- `cor:optimal`(b), the lower bounds, **conditional**: if `imed` is uniformly fast convergent on
`ℳ_2` (a claim of the frozen statement `imed_isConsistent`), then `r = 2`, `imed` and `diracInst`,
with its suboptimal arm `false`, satisfy the hypotheses of `ufc_lower_bound` at once. The library
has no learner proved uniformly fast convergent on a class of laws unbounded below, so the
hypothesis cannot be discharged before `imed_isConsistent` is proved. -/
lemma ufc_lower_bound_satisfiable
    (h : IsUniformlyFastConvergent (imed (α := Bool))
      (productClass fun _ : Bool ↦ semiBoundedMomentLaws 2 \ {Measure.dirac 1})) :
    ∃ (r : ℝ) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ), 2 ≤ r ∧
      IsUniformlyFastConvergent alg
        (productClass fun _ : Bool ↦ semiBoundedMomentLaws r \ {Measure.dirac 1}) ∧
      IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ semiBoundedMomentLaws r \ {Measure.dirac 1}) ∧
      ∃ i, 0 < gap ν i :=
  ⟨2, imed, diracInst, le_rfl, h, inferInstance, diracInst_mem 2, false,
    by rw [gap_diracInst_false]; norm_num⟩

/-! ### The law `P_{q,ϖ}` -/

section Pareto

variable {q ϖ : ℝ}

/-- `P_{q,ϖ}` is carried by `(-∞, 1]`: the atom is at `1` and `-V ≤ -1`. -/
lemma paretoLowerLaw_ae_le_one : ∀ᵐ x ∂(paretoLowerLaw q ϖ), x ≤ 1 := by
  rw [paretoLowerLaw, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Iic).2 le_rfl) _,
    Measure.ae_smul_measure ?_ _⟩
  rw [ae_map_iff measurable_neg.aemeasurable measurableSet_Iic]
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 q] with v hv
  linarith

lemma integrable_id_paretoLowerLaw (hq : 1 < q) : Integrable id (paretoLowerLaw q ϖ) := by
  have := isProbabilityMeasure_paretoMeasure one_pos (by linarith : 0 < q)
  refine (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top |>.add_measure
    (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
  rw [integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable]
  exact ((TauCeti.Probability.integrable_id_paretoMeasure_iff one_pos (by linarith)).2 hq).neg

/-- For `q > 1` and `ϖ ∈ [0, 1]`, `P_{q,ϖ} ∈ 𝒮`. -/
lemma paretoLowerLaw_mem_semiBoundedLaws (hq : 1 < q) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1) :
    paretoLowerLaw q ϖ ∈ semiBoundedLaws :=
  ⟨isProbabilityMeasure_paretoLowerLaw (by linarith) hϖ0 hϖ1, paretoLowerLaw_ae_le_one,
    integrable_id_paretoLowerLaw hq⟩

/-- The mean of `P_{q,ϖ}` is `(1 - ϖ) - ϖ q/(q - 1) = 1 - ϖ (2q - 1)/(q - 1)`. -/
lemma integral_id_paretoLowerLaw (hq : 1 < q) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1) :
    ∫ x, id x ∂(paretoLowerLaw q ϖ) = 1 - ϖ * (2 * q - 1) / (q - 1) := by
  have := isProbabilityMeasure_paretoMeasure one_pos (by linarith : 0 < q)
  have hmap : Integrable id ((paretoMeasure 1 q).map fun v ↦ -v) := by
    rw [integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable]
    exact ((TauCeti.Probability.integrable_id_paretoMeasure_iff one_pos (by linarith)).2 hq).neg
  rw [paretoLowerLaw, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      (hmap.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_map measurable_neg.aemeasurable aestronglyMeasurable_id]
  have hV : ∫ x, -x ∂(paretoMeasure 1 q) = -(q * 1 / (q - 1)) := by
    rw [integral_neg (fun x : ℝ ↦ x), TauCeti.Probability.integral_id_paretoMeasure one_pos hq]
  simp only [id, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - ϖ),
    ENNReal.toReal_ofReal hϖ0, smul_eq_mul]
  rw [hV]
  have : q - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The lower tail of `P_{q,ϖ}`: `P(X ≤ -y) = ϖ y^(-q)` for `y ≥ 1`. -/
lemma paretoLowerLaw_real_Iic_neg {y : ℝ} (hq : 0 < q) (hϖ0 : 0 ≤ ϖ) (hy : 1 ≤ y) :
    (paretoLowerLaw q ϖ).real (Set.Iic (-y)) = ϖ * y ^ (-q) := by
  have := isProbabilityMeasure_paretoMeasure one_pos hq
  have hd : Measure.dirac (1 : ℝ) (Set.Iic (-y)) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem]
    simp only [Set.mem_Iic, not_le]
    linarith
  have hpre : (fun v : ℝ ↦ -v) ⁻¹' Set.Iic (-y) = Set.Ici y := by
    ext v
    simp
  have hna : paretoMeasure 1 q {y} = 0 :=
    withDensity_absolutelyContinuous _ _ Real.volume_singleton
  have hle : (1 / y) ^ q ≤ 1 := Real.rpow_le_one (by positivity)
    ((div_le_one (by linarith)).2 hy) hq.le
  have hV : paretoMeasure 1 q (Set.Ici y) = ENNReal.ofReal (y ^ (-q)) := by
    rw [← measure_congr (Ioi_ae_eq_Ici' hna), ← Set.compl_Iic,
      prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
      TauCeti.Probability.cdf_paretoMeasure_eq one_pos hq]
    simp only [show ¬ y < 1 from not_lt.2 hy, ↓reduceIte]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    congr 1
    rw [Real.rpow_neg (by linarith), one_div, Real.inv_rpow (by linarith)]
    ring
  rw [measureReal_def, paretoLowerLaw, add_apply, smul_apply, smul_apply, hd,
    Measure.map_apply measurable_neg measurableSet_Iic, hpre, hV, smul_eq_mul, smul_eq_mul,
    mul_zero, zero_add, ← ENNReal.ofReal_mul hϖ0,
    ENNReal.toReal_ofReal (mul_nonneg hϖ0 (Real.rpow_nonneg (by linarith) _))]

end Pareto

/-! ### `thm:counter` and `cor:pareto` -/

/-- The instance `(P_{q,ϖ}, δ_0)` on `Bool`: the arm `true` has the law `P_{q,ϖ}`, the arm `false`
the law `δ_0`. -/
noncomputable def paretoInst (q ϖ : ℝ) : Kernel Bool ℝ :=
  Kernel.ofFunOfCountable fun b ↦ if b then paretoLowerLaw q ϖ else Measure.dirac 0

lemma paretoInst_apply (q ϖ : ℝ) (b : Bool) :
    paretoInst q ϖ b = if b then paretoLowerLaw q ϖ else Measure.dirac 0 := rfl

lemma isMarkovKernel_paretoInst {q ϖ : ℝ} (hq : 0 < q) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1) :
    IsMarkovKernel (paretoInst q ϖ) :=
  ⟨fun b ↦ by
    cases b
    · simp only [paretoInst_apply, Bool.false_eq_true, ↓reduceIte]
      infer_instance
    · simp only [paretoInst_apply, ↓reduceIte]
      exact isProbabilityMeasure_paretoLowerLaw hq hϖ0 hϖ1⟩

lemma bool_eq_true_or_false (a : Bool) : a = true ∨ a = false := by
  cases a <;> simp

/-- `thm:counter`(i): `P = P_{3/2, 1/10}` (mean `3/5`), `q = 3/2`, `κ = 1/10` and `y₀ = 1`. -/
lemma counter_power_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (a₁ a₂ : Bool) (q κ y₀ : ℝ), a₁ ≠ a₂ ∧ (∀ a, a = a₁ ∨ a = a₂) ∧
      IsMarkovKernel ν ∧ ν a₁ ∈ semiBoundedLaws ∧ 0 < ∫ x, id x ∂(ν a₁) ∧
      ∫ x, id x ∂(ν a₁) < 1 ∧ ν a₂ = Measure.dirac 0 ∧ 1 < q ∧ q < 2 ∧ 0 < κ ∧ 0 < y₀ ∧
      ∀ y, y₀ ≤ y → κ * y ^ (-q) ≤ (ν a₁).real (Set.Iic (-y)) := by
  have hm := integral_id_paretoLowerLaw (q := 3 / 2) (ϖ := 1 / 10) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨paretoInst (3 / 2) (1 / 10), true, false, 3 / 2, 1 / 10, 1, by decide,
    bool_eq_true_or_false, isMarkovKernel_paretoInst (by norm_num) (by norm_num)
    (by norm_num), paretoLowerLaw_mem_semiBoundedLaws (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, rfl, by norm_num, by norm_num, by norm_num, by norm_num, fun y hy ↦ ?_⟩
  · simp only [paretoInst_apply, ↓reduceIte, hm]
    norm_num
  · simp only [paretoInst_apply, ↓reduceIte, hm]
    norm_num
  · simp only [paretoInst_apply, ↓reduceIte]
    rw [paretoLowerLaw_real_Iic_neg (by norm_num) (by norm_num) hy]

/-- `thm:counter`(ii): `P = P_{2, 1/10}` (mean `7/10`), `κ = κ' = 1/10` and `y₀ = 1`: the tail is
exactly `y^(-2)/10` for `y ≥ 1`. -/
lemma counter_square_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (a₁ a₂ : Bool) (κ κ' y₀ : ℝ), a₁ ≠ a₂ ∧ (∀ a, a = a₁ ∨ a = a₂) ∧
      IsMarkovKernel ν ∧ ν a₁ ∈ semiBoundedLaws ∧ 0 < ∫ x, id x ∂(ν a₁) ∧
      ∫ x, id x ∂(ν a₁) < 1 ∧ ν a₂ = Measure.dirac 0 ∧ 0 < κ ∧ κ ≤ κ' ∧ 0 < y₀ ∧
      ∀ y, y₀ ≤ y → κ * y ^ (-2 : ℝ) ≤ (ν a₁).real (Set.Iic (-y)) ∧
        (ν a₁).real (Set.Iic (-y)) ≤ κ' * y ^ (-2 : ℝ) := by
  have hm := integral_id_paretoLowerLaw (q := 2) (ϖ := 1 / 10) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨paretoInst 2 (1 / 10), true, false, 1 / 10, 1 / 10, 1, by decide,
    bool_eq_true_or_false, isMarkovKernel_paretoInst (by norm_num) (by norm_num) (by norm_num),
    paretoLowerLaw_mem_semiBoundedLaws (by norm_num) (by norm_num) (by norm_num), ?_, ?_, rfl,
    by norm_num, le_rfl, by norm_num, fun y hy ↦ ?_⟩
  · simp only [paretoInst_apply, ↓reduceIte, hm]
    norm_num
  · simp only [paretoInst_apply, ↓reduceIte, hm]
    norm_num
  · simp only [paretoInst_apply, ↓reduceIte]
    rw [paretoLowerLaw_real_Iic_neg (by norm_num) (by norm_num) hy]
    exact ⟨le_rfl, le_rfl⟩

/-- `cor:pareto`, the law: `q = 2` and `ϖ = 1/10 < 1/3`. -/
lemma pareto_law_satisfiable :
    ∃ q ϖ : ℝ, 1 < q ∧ 0 < ϖ ∧ ϖ < (q - 1) / (2 * q - 1) :=
  ⟨2, 1 / 10, by norm_num, by norm_num, by norm_num⟩

/-- `cor:pareto`(a), the regret: `(P_{3/2, 1/10}, δ_0)` and `imed`. -/
lemma pareto_regret_power_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (a₁ a₂ : Bool) (q ϖ : ℝ) (alg : Algorithm Unit Bool ℝ), a₁ ≠ a₂ ∧
      (∀ a, a = a₁ ∨ a = a₂) ∧ 1 < q ∧ q < 2 ∧ 0 < ϖ ∧ ϖ < (q - 1) / (2 * q - 1) ∧
      IsMarkovKernel ν ∧ ν a₁ = paretoLowerLaw q ϖ ∧ ν a₂ = Measure.dirac 0 ∧ IsIMED alg :=
  ⟨paretoInst (3 / 2) (1 / 10), true, false, 3 / 2, 1 / 10, imed, by decide,
    bool_eq_true_or_false, by norm_num, by norm_num, by norm_num, by norm_num,
    isMarkovKernel_paretoInst (by norm_num) (by norm_num) (by norm_num), rfl, rfl, isIMED_imed⟩

/-- `cor:pareto`(a), not consistent: the arms of `Bool`, `p = 1/2` and `imed`. -/
lemma imed_not_isConsistent_satisfiable :
    ∃ (a₁ a₂ : Bool) (p : ℝ) (alg : Algorithm Unit Bool ℝ), a₁ ≠ a₂ ∧
      (∀ a, a = a₁ ∨ a = a₂) ∧ 0 < p ∧ p < 1 ∧ IsIMED alg :=
  ⟨true, false, 1 / 2, imed, by decide, bool_eq_true_or_false, by norm_num,
    by norm_num, isIMED_imed⟩

/-- A probability law supported by `{0, 1}` is a law on `[0, 1]`, hence semi-bounded. -/
lemma mem_semiBoundedLaws_of_support {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : Q ({0, 1} : Set ℝ)ᶜ = 0) : Q ∈ semiBoundedLaws := by
  refine unitLaws_subset_semiBoundedLaws ⟨inferInstance, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hQ] with x hx
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hx
  rcases hx with rfl | rfl <;> norm_num

/-- `cor:pareto`(b): `(P_{2, 1/10}, δ_0)` and `imed`; the class `𝒞 = 𝒮` satisfies the hypotheses
of the inner claim. -/
lemma pareto_square_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (a₁ a₂ : Bool) (ϖ : ℝ) (alg : Algorithm Unit Bool ℝ)
      (C : Set (Measure ℝ)), a₁ ≠ a₂ ∧ (∀ a, a = a₁ ∨ a = a₂) ∧ 0 < ϖ ∧ ϖ < 1 / 3 ∧
      IsMarkovKernel ν ∧ ν a₁ = paretoLowerLaw 2 ϖ ∧ ν a₂ = Measure.dirac 0 ∧ IsIMED alg ∧
      C ⊆ semiBoundedLaws ∧ paretoLowerLaw 2 ϖ ∈ C ∧
      ∀ Q : Measure ℝ, IsProbabilityMeasure Q → Q ({0, 1} : Set ℝ)ᶜ = 0 → Q ∈ C :=
  ⟨paretoInst 2 (1 / 10), true, false, 1 / 10, imed, semiBoundedLaws,
    by decide, bool_eq_true_or_false, by norm_num, by norm_num,
    isMarkovKernel_paretoInst (by norm_num) (by norm_num) (by norm_num), rfl, rfl, isIMED_imed,
    subset_rfl, paretoLowerLaw_mem_semiBoundedLaws (by norm_num) (by norm_num) (by norm_num),
    fun _ _ hQ ↦ mem_semiBoundedLaws_of_support hQ⟩

/-- `cor:pareto`(b), the example class: `ϖ = 1/10`. -/
lemma pareto_example_class_satisfiable : ∃ ϖ : ℝ, 0 < ϖ ∧ ϖ < 1 / 3 :=
  ⟨1 / 10, by norm_num, by norm_num⟩

/-! ### The properties of `𝒦_inf` (Appendix `sec:dual`)

The law is `δ_0` (mean `0`), the level `μ = 1/2`; the i.i.d. sequences are the coordinates of
`ℕ → ℝ` under the product measure `Measure.infinitePi fun _ ↦ P`. -/

lemma dirac_zero_mem_moment_one :
    Measure.dirac (0 : ℝ) ∈ semiBoundedMomentLaws 1 \ {Measure.dirac 1} :=
  ⟨dirac_mem_semiBoundedMomentLaws (by norm_num) 1, dirac_ne_dirac (by norm_num)⟩

lemma integral_id_dirac_zero_lt_half : ∫ x, id x ∂(Measure.dirac (0 : ℝ)) < 1 / 2 := by
  simp

/-- `λ = 2 = 1/(1 - 1/2)` maximises the dual function of `δ_0` at the level `1/2`. -/
lemma dualObjective_dirac_zero_le_two :
    (2 : ℝ) ∈ Set.Icc 0 (1 / (1 - 1 / 2)) ∧ ∀ lam ∈ Set.Icc (0 : ℝ) (1 / (1 - 1 / 2)),
      dualObjective (Measure.dirac 0) (1 / 2) lam ≤ dualObjective (Measure.dirac 0) (1 / 2) 2 := by
  have h2 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [h2]
  refine ⟨⟨by norm_num, le_rfl⟩, fun lam hl ↦ ?_⟩
  rw [dualObjective_dirac_zero (by norm_num) hl.1, dualObjective_dirac_zero (by norm_num)
    (by norm_num), EReal.coe_ennreal_le_coe_ennreal_iff]
  exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by nlinarith [hl.1]) (by nlinarith [hl.2]))

/-- `lem:dualfacts`(a): `δ_0` and `μ' = μ = 0`. -/
lemma kinf_mono_satisfiable :
    ∃ (P : Measure ℝ) (μ' μ : ℝ), P ∈ semiBoundedLaws ∧ μ' ≤ μ :=
  ⟨_, 0, 0, dirac_mem_semiBoundedLaws (x := 0) (by norm_num), le_rfl⟩

/-- `lem:dualfacts`(b): `δ_0`. -/
lemma kinf_eq_zero_or_top_satisfiable : ∃ P : Measure ℝ, P ∈ semiBoundedLaws :=
  ⟨_, dirac_mem_semiBoundedLaws (x := 0) (by norm_num)⟩

/-- `lem:dualfacts`(c), the identity: `μ = 0`, `s = 1` and the points `0`. -/
lemma kinf_empirical_dual_satisfiable :
    ∃ (μ : ℝ) (s : ℕ) (x : ℕ → ℝ), μ < 1 ∧ 1 ≤ s ∧ ∀ l < s, x l ≤ 1 :=
  ⟨0, 1, fun _ ↦ 0, by norm_num, le_rfl, fun _ _ ↦ by norm_num⟩

/-- `lem:dualfacts`(c), measurability: `s = 1`. -/
lemma kinf_empirical_measurable_satisfiable : ∃ s : ℕ, 1 ≤ s := ⟨1, le_rfl⟩

/-- `lem:dualfacts`(d): `μ = 1/2`. -/
lemma kinf_dirac_zero_satisfiable : ∃ μ : ℝ, 0 ≤ μ ∧ μ < 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- `lem:optimizer`(a): `δ_0` and `μ = 1/2`. -/
lemma dual_max_satisfiable :
    ∃ (P : Measure ℝ) (μ : ℝ), P ∈ semiBoundedLaws ∧ ∫ x, id x ∂P < μ ∧ μ < 1 :=
  ⟨_, 1 / 2, dirac_mem_semiBoundedLaws (x := 0) (by norm_num), integral_id_dirac_zero_lt_half,
    by norm_num⟩

/-- `lem:optimizer`(b): `δ_0`, `μ = 1/2` and its maximiser `λ⋆ = 2`. -/
lemma dual_maximiser_satisfiable :
    ∃ (P : Measure ℝ) (μ lamStar : ℝ), P ∈ semiBoundedLaws ∧ ∫ x, id x ∂P < μ ∧ μ < 1 ∧
      lamStar ∈ Set.Icc 0 (1 / (1 - μ)) ∧
      ∀ lam ∈ Set.Icc 0 (1 / (1 - μ)), dualObjective P μ lam ≤ dualObjective P μ lamStar :=
  ⟨_, 1 / 2, 2, dirac_mem_semiBoundedLaws (x := 0) (by norm_num), integral_id_dirac_zero_lt_half,
    by norm_num, dualObjective_dirac_zero_le_two.1, dualObjective_dirac_zero_le_two.2⟩

/-- `lem:optimizer`(c): the data of `dual_maximiser_satisfiable`. -/
lemma dual_log_integrable_satisfiable :
    ∃ (P : Measure ℝ) (μ lamStar : ℝ), P ∈ semiBoundedLaws ∧ ∫ x, id x ∂P < μ ∧ μ < 1 ∧
      lamStar ∈ Set.Icc 0 (1 / (1 - μ)) ∧
      ∀ lam ∈ Set.Icc 0 (1 / (1 - μ)), dualObjective P μ lam ≤ dualObjective P μ lamStar :=
  dual_maximiser_satisfiable

/-- `lem:shift`: `δ_0`, `μ' = 0` and `μ = 1/2`. -/
lemma kinf_shift_satisfiable :
    ∃ (Q : Measure ℝ) (μ' μ : ℝ), Q ∈ semiBoundedLaws ∧ μ' < μ ∧ μ < 1 :=
  ⟨_, 0, 1 / 2, dirac_mem_semiBoundedLaws (x := 0) (by norm_num), by norm_num, by norm_num⟩

/-- `lem:subopt`: the coordinates of `ℕ → ℝ`, i.i.d. of law `δ_0`, `μ = 1/2` and `s = 1`. -/
lemma subopt_chernoff_satisfiable :
    ∃ (Pr : Measure (ℕ → ℝ)) (P : Measure ℝ) (X : ℕ → (ℕ → ℝ) → ℝ) (μ : ℝ) (s : ℕ),
      IsProbabilityMeasure Pr ∧ P ∈ semiBoundedLaws ∧ (∀ n, HasLaw (X n) P Pr) ∧
      iIndepFun X Pr ∧ ∫ x, id x ∂P < μ ∧ μ < 1 ∧ 1 ≤ s :=
  ⟨_, _, _, 1 / 2, 1, inferInstance, dirac_mem_semiBoundedLaws (x := 0) (by norm_num),
    (P000.iid_coord _).2, (P000.iid_coord _).1,
    integral_id_dirac_zero_lt_half, by norm_num, le_rfl⟩

/-- `lem:class`: `r = 1`, `δ_0 ∈ ℳ_1` and `μ = 0`. -/
lemma kinf_moment_class_satisfiable :
    ∃ (r : ℝ) (P : Measure ℝ) (μ : ℝ), 1 ≤ r ∧
      P ∈ semiBoundedMomentLaws r \ {Measure.dirac 1} ∧ μ < 1 :=
  ⟨1, _, 0, le_rfl, dirac_zero_mem_moment_one, by norm_num⟩

/-- `lem:pa-assumptions`(a): the coordinates of `ℕ → ℝ`, i.i.d. of law `δ_0 ∈ ℳ_1`. -/
lemma kinf_time_uniform_satisfiable :
    ∃ (Pr : Measure (ℕ → ℝ)) (P : Measure ℝ) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure Pr ∧ P ∈ semiBoundedMomentLaws 1 \ {Measure.dirac 1} ∧
      (∀ n, HasLaw (X n) P Pr) ∧ iIndepFun X Pr :=
  ⟨_, _, _, inferInstance, dirac_zero_mem_moment_one, (P000.iid_coord _).2,
    (P000.iid_coord _).1⟩

/-- `lem:pa-assumptions`(b): the data of (a), `μ = 1/2`, and `C` its defining integral. -/
lemma kinf_lower_deviation_satisfiable :
    ∃ (Pr : Measure (ℕ → ℝ)) (P : Measure ℝ) (X : ℕ → (ℕ → ℝ) → ℝ) (μ : ℝ) (C : ℝ≥0∞),
      IsProbabilityMeasure Pr ∧ P ∈ semiBoundedMomentLaws 1 \ {Measure.dirac 1} ∧
      (∀ n, HasLaw (X n) P Pr) ∧ iIndepFun X Pr ∧ ∫ x, id x ∂P < μ ∧ μ < 1 ∧
      C = ∫⁻ x, ENNReal.ofReal (Real.log (1 - dualMaximiser P μ * (x - μ)) ^ 2 *
        Real.exp (max (-Real.log (1 - dualMaximiser P μ * (x - μ))) 0 / 2)) ∂P :=
  ⟨_, _, _, 1 / 2, _, inferInstance, dirac_zero_mem_moment_one,
    (P000.iid_coord _).2, (P000.iid_coord _).1,
    integral_id_dirac_zero_lt_half, by norm_num, rfl⟩

/-- `lem:pa-assumptions`(c): `δ_0`. -/
lemma kinf_eq_inf_ge_satisfiable : ∃ Q : Measure ℝ, Q ∈ semiBoundedLaws :=
  kinf_eq_zero_or_top_satisfiable

/-! ### The tools of the proof of `prop:key` (Appendix `sec:proof-key`) -/

/-- `lem:bennett`: one variable `ξ = 0` under `δ_0`, `b = V = x = 1`. -/
lemma bennett_satisfiable :
    ∃ (Pr : Measure ℝ) (s : ℕ) (ξ : Fin s → ℝ → ℝ) (b V x : ℝ), IsProbabilityMeasure Pr ∧
      (∀ l, Measurable (ξ l)) ∧ iIndepFun ξ Pr ∧ (∀ l, ∫ ω, ξ l ω ∂Pr = 0) ∧ 0 < b ∧
      (∀ l, ∀ᵐ ω ∂Pr, ξ l ω ≤ b) ∧ 0 < V ∧
      ∑ l, ∫⁻ ω, ENNReal.ofReal (ξ l ω ^ 2) ∂Pr ≤ ENNReal.ofReal V ∧ 0 < x :=
  ⟨Measure.dirac 0, 1, fun _ _ ↦ 0, 1, 1, 1, inferInstance, fun _ ↦ measurable_const,
    iIndepFun.of_subsingleton, fun _ ↦ by simp, one_pos,
    fun _ ↦ .of_forall fun _ ↦ zero_le_one, one_pos, by simp, one_pos⟩

/-- `lem:grid`: `c = 1`, `s = 1` and `z = 0`. -/
lemma grid_max_le_satisfiable :
    ∃ (c : ℝ) (s : ℕ) (z : Fin s → ℝ), 0 < c ∧ 1 ≤ s ∧ ∀ l, z l ≤ c :=
  ⟨1, 1, fun _ ↦ 0, one_pos, le_rfl, fun _ ↦ zero_le_one⟩

/-- `lem:goodpart`: `c = 1`, `s = 2`, `z = (-1, 1)`, `B = {0}` (the negative point) and `h = 1`,
the good part `z 1 = 1`. -/
lemma goodpart_prod_le_satisfiable :
    ∃ (c : ℝ) (s : ℕ) (z : Fin s → ℝ) (B : Finset (Fin s)) (h : ℝ), 0 < c ∧ 1 ≤ s ∧
      (∀ l, z l ≤ c) ∧ B.Nonempty ∧ (∀ l ∈ B, z l < 0) ∧ 0 < h ∧ h ≤ ∑ l ∈ Bᶜ, z l := by
  refine ⟨1, 2, ![-1, 1], {0}, 1, one_pos, by norm_num, fun l ↦ ?_, Finset.singleton_nonempty _,
    fun l hl ↦ ?_, one_pos, ?_⟩
  · fin_cases l <;> simp
  · rw [Finset.mem_singleton.mp hl]
    simp
  · rw [show ({0}ᶜ : Finset (Fin 2)) = {1} from by decide]
    simp

/-! ### The run lemmas of Appendix `sec:proof-main` and `lem:sup` -/

/-- `lem:sup`(a): `diracInst ∈ 𝒮^Bool` and `imed`. -/
lemma imed_count_index_le_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (alg : Algorithm Unit Bool ℝ), IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ semiBoundedLaws) ∧ IsIMED alg :=
  ⟨diracInst, imed, inferInstance, diracInst_mem_semiBoundedLaws, isIMED_imed⟩

/-- `lem:sup`(b): the data of (a). -/
lemma imed_count_bestMean_le_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (alg : Algorithm Unit Bool ℝ), IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ semiBoundedLaws) ∧ IsIMED alg :=
  imed_count_index_le_satisfiable

/-- `lem:decomp`: the data of `lem:sup`(a) and `T = 1`. -/
lemma imed_decomp_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (alg : Algorithm Unit Bool ℝ) (T : ℕ), IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ semiBoundedLaws) ∧ 1 ≤ T ∧ IsIMED alg :=
  ⟨diracInst, imed, 1, inferInstance, diracInst_mem_semiBoundedLaws, le_rfl, isIMED_imed⟩

/-- `lem:termA`: the data of `lem:decomp`. -/
lemma imed_termA_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (alg : Algorithm Unit Bool ℝ) (T : ℕ), IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ semiBoundedLaws) ∧ 1 ≤ T ∧ IsIMED alg :=
  imed_decomp_satisfiable

/-- `lem:termC`: `diracInst`, its suboptimal arm `false` and `δ = 1/10`. -/
lemma imed_termC_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (i : Bool) (δ : ℝ), IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ semiBoundedLaws) ∧ (⨆ a, ∫ x, id x ∂(ν a)) < 1 ∧
      0 < gap ν i ∧ 0 < δ ∧
      δ < (1 - ⨆ a, ∫ x, id x ∂(ν a)) *
        (dInf semiBoundedLaws (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal / 2 :=
  ⟨diracInst, false, 1 / 10, inferInstance, diracInst_mem_semiBoundedLaws,
    by rw [bestMean_diracInst]; norm_num, by rw [gap_diracInst_false]; norm_num, by norm_num,
    one_tenth_lt_kinf_diracInst⟩

/-- `lem:termB`: the data of `lem:termC`, `imed` and `T = 1`. -/
lemma imed_termB_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (i : Bool) (δ : ℝ) (T : ℕ) (alg : Algorithm Unit Bool ℝ),
      IsMarkovKernel ν ∧ ν ∈ productClass (fun _ : Bool ↦ semiBoundedLaws) ∧
      (⨆ a, ∫ x, id x ∂(ν a)) < 1 ∧ 0 < gap ν i ∧ 0 < δ ∧
      δ < (1 - ⨆ a, ∫ x, id x ∂(ν a)) *
        (dInf semiBoundedLaws (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal / 2 ∧
      1 ≤ T ∧ IsIMED alg := by
  obtain ⟨ν, i, δ, h⟩ := imed_termC_satisfiable
  exact ⟨ν, i, δ, 1, imed, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, le_rfl,
    isIMED_imed⟩

/-! ### `prop:key`, `lem:moments` and `lem:three-moments` -/

/-- `δ_0 ∈ 𝒮_r` for every `r`, and its mean `0` is above the level `-1`. -/
lemma dirac_zero_mem_moment (r : ℝ) : Measure.dirac (0 : ℝ) ∈ semiBoundedMomentLaws r :=
  dirac_mem_semiBoundedMomentLaws (by norm_num) r

lemma neg_one_lt_integral_id_dirac_zero : (-1 : ℝ) < ∫ x, id x ∂(Measure.dirac (0 : ℝ)) := by
  simp

/-- `prop:key`, finiteness: `δ_0 ∈ 𝒮_2` and `μ = -1`. -/
lemma gamma_lt_top_satisfiable :
    ∃ (P : Measure ℝ) (μ : ℝ), P ∈ semiBoundedMomentLaws 2 ∧ μ < ∫ x, id x ∂P :=
  ⟨_, -1, dirac_zero_mem_moment 2, neg_one_lt_integral_id_dirac_zero⟩

/-- `prop:key`, the explicit bound: `δ_0`, `μ = -1` and `γ = 2`, where
`E[((1 - X)/2)^2] = 1/4 ≤ 1`; the constants are their defining expressions. -/
lemma gamma_le_bound_satisfiable :
    ∃ (P : Measure ℝ) (μ γ δ c v w y₁ β C₁ C₂ s₁ s₃ : ℝ) (k₀ : ℕ),
      P ∈ semiBoundedMomentLaws 2 ∧ μ < ∫ x, id x ∂P ∧ 1 < γ ∧ γ ≤ 2 ∧
      ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P ≤ 1 ∧
      δ = ∫ x, id x ∂P - μ ∧ c = 1 - μ ∧ v = ∫ x, (x - μ) ^ 2 ∂P ∧
      w = ∫ x, max (μ - x) 0 ^ 2 ∂P ∧ y₁ = ∫ x, max (μ - x) 0 ∂P ∧
      k₀ = ⌈4 * γ / (γ - 1)⌉₊ ∧ β = min 1 (δ / (4 * k₀)) ∧ C₁ = 1 / β + 2 * k₀ / δ ∧
      C₂ = C₁ ^ 2 / 2 + ∑ k ∈ Finset.Ico 3 k₀, C₁ ^ k * y₁ ^ (k - 2) / k.factorial ∧
      s₁ = max (c / β) (2 * Real.exp 1 * v / (δ * β)) ∧ s₃ = w / β ^ 2 := by
  refine ⟨Measure.dirac 0, -1, 2, _, _, _, _, _, _, _, _, _, _, _, dirac_zero_mem_moment 2,
    neg_one_lt_integral_id_dirac_zero, one_lt_two, le_rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  rw [lintegral_dirac]
  refine ENNReal.rpow_le_one ?_ (by norm_num)
  rw [ENNReal.ofReal_le_one]
  norm_num

/-- `lem:moments`(a): the coordinates of `ℕ → ℝ`, i.i.d. of law `δ_0`, and `μ = -1`. -/
lemma moments_exp_kinf_satisfiable :
    ∃ (Pr : Measure (ℕ → ℝ)) (P : Measure ℝ) (X : ℕ → (ℕ → ℝ) → ℝ) (μ : ℝ),
      IsProbabilityMeasure Pr ∧ P ∈ semiBoundedLaws ∧ μ < ∫ x, id x ∂P ∧
      (∀ n, HasLaw (X n) P Pr) ∧ iIndepFun X Pr :=
  ⟨_, _, _, -1, inferInstance, semiBoundedMomentLaws_subset 1 (dirac_zero_mem_moment 1),
    neg_one_lt_integral_id_dirac_zero, (P000.iid_coord _).2, (P000.iid_coord _).1⟩

/-- `lem:moments`(b): the data of (a) and `γ₀ = 2`. -/
lemma moments_holder_satisfiable :
    ∃ (Pr : Measure (ℕ → ℝ)) (P : Measure ℝ) (X : ℕ → (ℕ → ℝ) → ℝ) (μ γ₀ : ℝ),
      IsProbabilityMeasure Pr ∧ P ∈ semiBoundedLaws ∧ μ < ∫ x, id x ∂P ∧
      (∀ n, HasLaw (X n) P Pr) ∧ iIndepFun X Pr ∧ 1 < γ₀ ∧
      Integrable (fun x ↦ |x| ^ γ₀) P :=
  ⟨_, _, _, -1, 2, inferInstance, semiBoundedMomentLaws_subset 1 (dirac_zero_mem_moment 1),
    neg_one_lt_integral_id_dirac_zero, (P000.iid_coord _).2, (P000.iid_coord _).1, one_lt_two,
    (dirac_zero_mem_moment 2).2⟩

/-- `P_{2, 1/10}` has an infinite third moment of its negative part: `E[(X⁻)³] = (1/10) E V³` with
`V` of Pareto law of index `2`, and `V³` is not integrable. -/
lemma lintegral_negPart_cube_paretoLowerLaw :
    ∫⁻ x, ENNReal.ofReal (max (-x) 0) ^ 3 ∂(paretoLowerLaw 2 (1 / 10)) = ⊤ := by
  have := isProbabilityMeasure_paretoMeasure one_pos (by norm_num : (0 : ℝ) < 2)
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (max (-x) 0) ^ 3 :=
    (ENNReal.measurable_ofReal.comp (measurable_neg.max measurable_const)).pow_const 3
  have hnot : ¬ Integrable (fun v : ℝ ↦ v ^ (3 : ℝ)) (paretoMeasure 1 2) := by
    rw [TauCeti.Probability.integrable_rpow_paretoMeasure_iff one_pos (by norm_num) 3]
    norm_num
  rw [paretoLowerLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hmeas measurable_neg]
  refine ENNReal.add_eq_top.2 (Or.inr (ENNReal.mul_eq_top.2 (Or.inl
    ⟨(ENNReal.ofReal_pos.2 (by norm_num)).ne', ?_⟩)))
  by_contra h
  refine hnot ((lintegral_ofReal_ne_top_iff_integrable
    (by fun_prop) ?_).1 ?_)
  · filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 2] with v hv
    exact Real.rpow_nonneg (by linarith) _
  · refine ne_of_eq_of_ne (lintegral_congr_ae ?_) h
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 2] with v hv
    rw [neg_neg, max_eq_left (by linarith), ← ENNReal.ofReal_pow (by linarith)]
    norm_cast

/-- `lem:three-moments`: the coordinates of `ℕ → ℝ`, i.i.d. of law `P_{2, 1/10}` (mean `7/10`),
and `μ = 0`. -/
lemma three_moments_satisfiable :
    ∃ (Pr : Measure (ℕ → ℝ)) (P : Measure ℝ) (X : ℕ → (ℕ → ℝ) → ℝ) (μ : ℝ),
      IsProbabilityMeasure Pr ∧ P ∈ semiBoundedLaws ∧ μ < ∫ x, id x ∂P ∧
      (∀ n, HasLaw (X n) P Pr) ∧ iIndepFun X Pr ∧
      ∫⁻ x, ENNReal.ofReal (max (-x) 0) ^ 3 ∂P = ⊤ := by
  have hP := paretoLowerLaw_mem_semiBoundedLaws (q := 2) (ϖ := 1 / 10) (by norm_num) (by norm_num)
    (by norm_num)
  have := hP.1
  refine ⟨_, _, _, 0, inferInstance, hP, ?_, (P000.iid_coord _).2, (P000.iid_coord _).1,
    lintegral_negPart_cube_paretoLowerLaw⟩
  rw [integral_id_paretoLowerLaw (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-! ### The lemmas of Appendix `sec:proofs-counter` -/

/-- `lem:jump`: `s = 1` and `y = 0`. -/
lemma jump_index_ge_satisfiable :
    ∃ (s : ℕ) (x : ℕ → ℝ) (y : ℝ), 1 ≤ s ∧ (∀ l < s - 1, x l ≤ 1) ∧ 0 ≤ y :=
  ⟨1, fun _ ↦ 0, 0, le_rfl, fun _ _ ↦ zero_le_one, le_rfl⟩

/-- `lem:explore`: `diracInst = (δ_{1/2}, δ_0)` with `a₁ = true` (mean `1/2`), `a₂ = false`, and
`imed`. -/
lemma imed_explore_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (a₁ a₂ : Bool) (alg : Algorithm Unit Bool ℝ), a₁ ≠ a₂ ∧
      (∀ a, a = a₁ ∨ a = a₂) ∧ IsMarkovKernel ν ∧ ν a₁ ∈ semiBoundedLaws ∧
      0 < ∫ x, id x ∂(ν a₁) ∧ ∫ x, id x ∂(ν a₁) < 1 ∧ ν a₂ = Measure.dirac 0 ∧ IsIMED alg :=
  ⟨diracInst, true, false, imed, by decide, bool_eq_true_or_false, inferInstance,
    diracInst_mem_semiBoundedLaws true, by simp [diracInst_apply],
    by simp only [diracInst_apply, ↓reduceIte, integral_dirac, id]; norm_num, rfl, isIMED_imed⟩

/-- `lem:pairs`: `n = 1` and `u = 0`. -/
lemma max_ge_sum_sub_pairs_satisfiable :
    ∃ (n : ℕ) (u : Fin n → ℝ), 1 ≤ n ∧ ∀ k, 0 ≤ u k :=
  ⟨1, fun _ ↦ 0, le_rfl, fun _ ↦ le_rfl⟩

end Incognita.P004
