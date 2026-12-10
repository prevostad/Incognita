/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.Witnesses

/-! # P004: the law `P_{q,ϖ}`, the example class, and `m⋆ < 1` on `ℳ_r`

The elementary results of [INC-P004, Corollaries `cor:optimal` and `cor:pareto`] about the model:

* `Incognita.P004.pareto_law` ([INC-P004, Corollary `cor:pareto`, the law]): `P_{q,ϖ} ∈ 𝒮`, its
  mean `1 - ϖ (2q - 1)/(q - 1) ∈ (0, 1)`, and `E|X|^r < ∞` if and only if `r < q`;
* `Incognita.P004.pareto_example_class` ([INC-P004, Corollary `cor:pareto`(b)]): the class
  `⋂_{r<2} 𝒮_r` is contained in `𝒮` and contains `P_{2,ϖ}` and the laws on `{0, 1}`;
* `Incognita.P004.best_mean_lt_one` ([INC-P004, Corollary `cor:optimal`(b)]): every instance of
  `ℳ_r^α` has `m⋆ < 1`, since a law of `𝒮` other than `δ_1` has a mean below `1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

/-! ### The moments of `P_{q,ϖ}` -/

/-- The moments of `P_{q,ϖ}` [INC-P004, Corollary `cor:pareto`]: for `q > 0` and `ϖ > 0`,
`E|X|^r < ∞` if and only if `r < q`. The atom at `1` has every moment, and on the Pareto part
`|-V|^r = V^r` since `V ≥ 1`. -/
lemma integrable_abs_rpow_paretoLowerLaw_iff {q ϖ : ℝ} (hq : 0 < q) (hϖ : 0 < ϖ) (r : ℝ) :
    Integrable (fun x ↦ |x| ^ r) (paretoLowerLaw q ϖ) ↔ r < q := by
  have hmeas : Measurable fun x : ℝ ↦ |x| ^ r := measurable_abs.pow_const r
  rw [paretoLowerLaw, integrable_add_measure,
    integrable_smul_measure (ENNReal.ofReal_pos.2 hϖ).ne' ENNReal.ofReal_ne_top,
    integrable_map_measure hmeas.aestronglyMeasurable measurable_neg.aemeasurable,
    ← TauCeti.Probability.integrable_rpow_paretoMeasure_iff one_pos hq r]
  have hd : Integrable (fun x : ℝ ↦ |x| ^ r) (ENNReal.ofReal (1 - ϖ) • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine (and_iff_right hd).trans (integrable_congr ?_)
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 q] with v hv
  simp [Function.comp, abs_of_pos (zero_lt_one.trans_le hv)]

/-- [INC-P004, Corollary `cor:pareto`, the law] For `q > 1` and `0 < ϖ < (q - 1)/(2q - 1)`:
`P_{q,ϖ} ∈ 𝒮`, its mean is `1 - ϖ (2q - 1)/(q - 1) ∈ (0, 1)`, and `E|X|^r < ∞` if and only if
`r < q`. -/
theorem pareto_law {q ϖ : ℝ} (hq : 1 < q) (hϖ0 : 0 < ϖ)
    (hϖ1 : ϖ < (q - 1) / (2 * q - 1)) :
    Incognita.StochasticBandits.paretoLowerLaw q ϖ ∈ Incognita.StochasticBandits.semiBoundedLaws ∧
      ∫ x, id x ∂(Incognita.StochasticBandits.paretoLowerLaw q ϖ) =
        1 - ϖ * (2 * q - 1) / (q - 1) ∧
      0 < 1 - ϖ * (2 * q - 1) / (q - 1) ∧ 1 - ϖ * (2 * q - 1) / (q - 1) < 1 ∧
      ∀ r : ℝ, MeasureTheory.Integrable (fun x ↦ |x| ^ r)
          (Incognita.StochasticBandits.paretoLowerLaw q ϖ) ↔ r < q := by
  have h2q : 0 < 2 * q - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hϖle : ϖ ≤ 1 := hϖ1.le.trans ((div_le_one h2q).2 (by linarith))
  have hlt : ϖ * (2 * q - 1) / (q - 1) < 1 := by
    rw [div_lt_one hq1, ← lt_div_iff₀ h2q]
    exact hϖ1
  refine ⟨paretoLowerLaw_mem_semiBoundedLaws hq hϖ0.le hϖle,
    integral_id_paretoLowerLaw hq hϖ0.le hϖle, by linarith, ?_,
    integrable_abs_rpow_paretoLowerLaw_iff (by linarith) hϖ0⟩
  have : 0 < ϖ * (2 * q - 1) / (q - 1) := by positivity
  linarith

/-! ### The example class `⋂_{r<2} 𝒮_r` -/

/-- A probability law on `{0, 1}` has every moment: `|x|^r ≤ 1` on `{0, 1}` (`0^r ∈ {0, 1}` in
Lean). -/
lemma integrable_abs_rpow_of_support {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : Q ({0, 1} : Set ℝ)ᶜ = 0) (r : ℝ) : Integrable (fun x ↦ |x| ^ r) Q := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_abs.pow_const r).aestronglyMeasurable ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hQ] with x hx
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases hx with rfl | rfl
  · simp only [abs_zero]
    exact (Real.zero_rpow_le_one r)
  · simp

/-- [INC-P004, Corollary `cor:pareto`(b), the example class] For `0 < ϖ < 1/3`, the class
`𝒞 = ⋂_{r<2} 𝒮_r` (over `r ∈ [1, 2)`) is contained in `𝒮`, contains `P_{2,ϖ}`, and contains
every probability law `Q` with `Q({0, 1}ᶜ) = 0`. -/
theorem pareto_example_class {ϖ : ℝ} (hϖ0 : 0 < ϖ) (hϖ1 : ϖ < 1 / 3) :
    (⋂ r ∈ Set.Ico (1 : ℝ) 2, Incognita.StochasticBandits.semiBoundedMomentLaws r) ⊆
        Incognita.StochasticBandits.semiBoundedLaws ∧
      Incognita.StochasticBandits.paretoLowerLaw 2 ϖ ∈
        (⋂ r ∈ Set.Ico (1 : ℝ) 2, Incognita.StochasticBandits.semiBoundedMomentLaws r) ∧
      ∀ Q : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure Q →
        Q ({0, 1} : Set ℝ)ᶜ = 0 →
        Q ∈ (⋂ r ∈ Set.Ico (1 : ℝ) 2, Incognita.StochasticBandits.semiBoundedMomentLaws r) := by
  have hlaw := pareto_law (q := 2) one_lt_two hϖ0 (by norm_num; linarith)
  refine ⟨fun P hP ↦ (Set.mem_iInter₂.1 hP 1 ⟨le_rfl, one_lt_two⟩).1, ?_, fun Q _ hQ ↦ ?_⟩
  · exact Set.mem_iInter₂.2 fun r hr ↦ ⟨hlaw.1, (hlaw.2.2.2.2 r).2 hr.2⟩
  · exact Set.mem_iInter₂.2 fun r _ ↦
      ⟨mem_semiBoundedLaws_of_support hQ, integrable_abs_rpow_of_support hQ r⟩

/-! ### `m⋆ < 1` on `ℳ_r` -/

/-- A semi-bounded law other than `δ_1` has a mean below `1`: `1 - X ≥ 0` almost surely, and
`E[1 - X] = 0` would make `X = 1` almost surely. -/
lemma integral_id_lt_one_of_ne_dirac {P : Measure ℝ} (hP : P ∈ semiBoundedLaws)
    (hne : P ≠ Measure.dirac 1) : ∫ x, id x ∂P < 1 := by
  obtain ⟨hprob, hle, hint⟩ := hP
  have hnn : 0 ≤ᵐ[P] fun x ↦ 1 - id x := by
    filter_upwards [hle] with x hx
    simp [hx]
  have hint' : Integrable (fun x ↦ 1 - id x) P := (integrable_const 1).sub hint
  have hsub : ∫ x, (1 - id x) ∂P = 1 - ∫ x, id x ∂P := by
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
  have hge : 0 ≤ 1 - ∫ x, id x ∂P := hsub ▸ integral_nonneg_of_ae hnn
  refine lt_of_le_of_ne (by linarith) fun heq ↦ hne ?_
  have hzero : (fun x ↦ 1 - id x) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint').1 (by rw [hsub, heq, sub_self])
  have hae : ∀ᵐ x ∂P, x ∈ (({1} : Finset ℝ) : Set ℝ) := by
    filter_upwards [hzero] with x hx
    simp only [Pi.zero_apply, id] at hx
    simp [show x = 1 by linarith]
  rw [Measure.ae_mem_finset_iff.1 hae]
  have h1 : P {1} = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_singleton 1)]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hae] with x hx
    simpa using hx
  simp [h1]

/-- [INC-P004, Corollary `cor:optimal`(b), `m⋆ < 1`] Let `r ≥ 2`. Every instance of `ℳ_r^α`
has `m⋆ < 1`. The hypothesis `r ≥ 2` is not used: every law of `𝒮 \ {δ_1}` has a mean below `1`
(`integral_id_lt_one_of_ne_dirac`), and the maximum over finitely many arms is attained. -/
theorem best_mean_lt_one {α : Type*} [Finite α] [Nontrivial α]
    [MeasurableSpace α] {r : ℝ} (_hr : 2 ≤ r) {ν : ProbabilityTheory.Kernel α ℝ}
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1}) :
    (⨆ a, ∫ x, id x ∂(ν a)) < 1 := by
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a ↦ ∫ x, id x ∂(ν a))
  rw [← ha]
  exact integral_id_lt_one_of_ne_dirac (hν a).1.1 (hν a).2

end Incognita.P004
