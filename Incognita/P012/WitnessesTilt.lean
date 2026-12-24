/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TiltedMeasure
public import Incognita.P012.Witnesses

/-! # P012: joint satisfiability of the statements on the tilted measure and the last batch

As in `Incognita/P012/Witnesses.lean`, the lemma `<name>_satisfiable` gives an explicit instance
satisfying all the hypotheses of `Incognita.Statements.P012.<name>` at once (AGENTS.md §6.4), for
the lemmas `lem:censored`, `lem:tilted`, `lem:stackQ`, `lem:typical`, `lem:fluct` and
`lem:midpoint`, Theorem `thm:fluct` and Corollary `cor:twofull`. The instance is
`θ = (Ber(1/2), Ber(1/4))` in the Bernoulli class `Θ_B` on two arms, the confusing instance is
`λ = (Ber(1/2), Ber(3/4))` and the tilt is `λ⁰ = (Ber(1/2), Ber(1/2))`; the learner is HY on the
grid `𝖣_2` (ratio limit `x = 2`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits
open Incognita.BatchedBandits Incognita.P006 Incognita.P000

open scoped ENNReal NNReal unitInterval

namespace Incognita.P012

/-- The divergences between two instances `(Ber(1/2), Ber(q))` are finite when the second parameter
is in `(0, 1)`. -/
lemma klDiv_twoArmInstance_ne_top (q : I) {q' : I} (h0 : 0 < (q' : ℝ)) (h1 : (q' : ℝ) < 1)
    (b : Bool) : klDiv (twoArmInstance q b) (twoArmInstance q' b) ≠ ∞ := by
  rw [klDiv_twoArmInstance]
  split_ifs
  · simp
  · exact LMLExplore.klBer_ne_top ⟨h0, h1⟩

/-- `(Ber(1/2), Ber(r))`, `r > 1/2`, is confusing for `(Ber(1/2), Ber(q))`, `q < 1/2`, in every
class that contains it. -/
lemma twoArmInstance_mem_confusing_of_mem {Θ : Set (Kernel Bool ℝ)} {q r : I}
    (hq : (q : ℝ) < 1 / 2) (hr : 1 / 2 < (r : ℝ)) (h : twoArmInstance r ∈ Θ) :
    twoArmInstance r ∈ confusing Θ (twoArmInstance q) := by
  refine ⟨⟨h, by rw [bestArm_of_lt_half hq]; exact twoArmInstance_true _ _⟩, fun a ha ↦ ?_⟩
  cases a
  · exact absurd ha (gap_pos_of_lt_half hq false (by simp)).ne'
  · exact gap_pos_of_half_lt hr true (by simp)

/-- The conditions of Definition `def:tilted` on `θ = (Ber(1/2), Ber(1/4))` in `Θ_B`, the tilt
`λ⁰ = (Ber(1/2), Ber(1/2))` and an instance `ρ = (Ber(1/2), Ber(r))`, `0 < r < 1`. -/
lemma tilt_hypotheses {r : I} (h0 : 0 < (r : ℝ)) (h1 : (r : ℝ) < 1) :
    (∀ c, twoArmInstance half c ∈ unitLaws) ∧
      twoArmInstance half (bestArm (twoArmInstance oneQuarter)) =
        twoArmInstance oneQuarter (bestArm (twoArmInstance oneQuarter)) ∧
      (∀ c, twoArmInstance r c ∈ unitLaws) ∧
      twoArmInstance r (bestArm (twoArmInstance oneQuarter)) =
        twoArmInstance oneQuarter (bestArm (twoArmInstance oneQuarter)) ∧
      (∀ c, klDiv (twoArmInstance oneQuarter c) (twoArmInstance r c) ≠ ∞) ∧
      ∀ c, klDiv (twoArmInstance half c) (twoArmInstance r c) ≠ ∞ := by
  rw [bestArm_of_lt_half oneQuarter_lt_half]
  exact ⟨(twoArmInstance_mem_unitBandits (q := half) (by norm_num)).1, twoArmInstance_true _ _,
    (twoArmInstance_mem_unitBandits h1).1, twoArmInstance_true _ _,
    klDiv_twoArmInstance_ne_top _ h0 h1, klDiv_twoArmInstance_ne_top _ h0 h1⟩

/-- `lem:censored`: the grid `𝖣_2`, HY, `θ = (Ber(1/2), Ber(1/4))`, `λ = (Ber(1/2), Ber(3/4))` and
`ℓ = 1`. -/
lemma klDiv_batchObs_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (θ l : Kernel Bool ℝ)
      (_ : IsMarkovKernel θ) (_ : IsMarkovKernel l) (ℓ : ℕ), IsBatched alg g ∧
      (∀ b, θ b ∈ unitLaws) ∧ (∀ b, l b ∈ unitLaws) ∧ 1 ≤ ℓ :=
  ⟨dExpTwo, hyDExpTwo, twoArmInstance oneQuarter, twoArmInstance threeQuarters, inferInstance,
    inferInstance, 1, hyDExpTwo_isBatched, (twoArmInstance_mem_unitBandits (by norm_num)).1,
    (twoArmInstance_mem_unitBandits threeQuarters_lt_one).1, le_rfl⟩

/-- `lem:tilted`: `Θ_B`, the grid `𝖣_2`, HY, `θ = (Ber(1/2), Ber(1/4))`, the tilt
`λ⁰ = (Ber(1/2), Ber(1/2))`, `ρ = (Ber(1/2), Ber(3/4))` with versions of its densities, `ℓ = 2`. -/
lemma tiltedMeasure_change_of_measure_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ)
      (θ l0 ρ : Kernel Bool ℝ) (_ : IsMarkovKernel θ) (_ : IsMarkovKernel l0)
      (_ : IsMarkovKernel ρ) (ℓ : ℕ) (gd hd : Bool → ℝ → ℝ≥0), IsStructuredClass Θ ∧
      IsBatched alg g ∧ θ ∈ Θ ∧ (∀ c, l0 c ∈ unitLaws) ∧ l0 (bestArm θ) = θ (bestArm θ) ∧ 2 ≤ ℓ ∧
      IsTiltComparable θ l0 ρ (bestArm θ) gd hd := by
  have h := tilt_hypotheses (r := threeQuarters) (by norm_num) threeQuarters_lt_one
  obtain ⟨gd, hd, hgh⟩ := exists_isTiltComparable h.2.2.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  exact ⟨_, dExpTwo, hyDExpTwo, twoArmInstance oneQuarter, twoArmInstance half,
    twoArmInstance threeQuarters, inferInstance, inferInstance, inferInstance, 2, gd, hd,
    isStructuredClass_bernoulliClass, hyDExpTwo_isBatched, twoArmInstance_oneQuarter_mem, h.1,
    h.2.1, le_rfl, hgh⟩

/-- `lem:stackQ`: the setting of `tiltedMeasure_change_of_measure_satisfiable`, which also gives an
instance `ρ` for the formulas of the log-likelihood ratios. -/
lemma exists_stacks_tiltedMeasure_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ)
      (θ l0 ρ : Kernel Bool ℝ) (_ : IsMarkovKernel θ) (_ : IsMarkovKernel l0)
      (_ : IsMarkovKernel ρ) (ℓ : ℕ) (gd hd : Bool → ℝ → ℝ≥0), IsStructuredClass Θ ∧
      IsBatched alg g ∧ θ ∈ Θ ∧ (∀ c, l0 c ∈ unitLaws) ∧ l0 (bestArm θ) = θ (bestArm θ) ∧ 2 ≤ ℓ ∧
      IsTiltComparable θ l0 ρ (bestArm θ) gd hd :=
  tiltedMeasure_change_of_measure_satisfiable

/-- `lem:typical`: `Θ_B`, `θ = (Ber(1/2), Ber(1/4))`, the tilt `λ⁰ = (Ber(1/2), Ber(1/2))`, the two
instances `ρ¹ = θ` and `ρ² = (Ber(1/2), Ber(3/4))`, `ε_H = 1`. A grid, a batched learner, `ℓ ≥ 2`
and the versions of the densities exist by `tiltedMeasure_change_of_measure_satisfiable` and
`exists_isTiltComparable`. -/
lemma tilted_typical_values_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (θ l0 : Kernel Bool ℝ) (ρ : Fin 2 → Kernel Bool ℝ) (εH : ℝ),
      IsStructuredClass Θ ∧ IsMarkovKernel θ ∧ IsMarkovKernel l0 ∧ θ ∈ Θ ∧
      (∀ c, l0 c ∈ unitLaws) ∧ l0 (bestArm θ) = θ (bestArm θ) ∧ (∀ i c, ρ i c ∈ unitLaws) ∧
      (∀ i, ρ i (bestArm θ) = θ (bestArm θ)) ∧ (∀ i c, klDiv (θ c) (ρ i c) ≠ ∞) ∧
      (∀ i c, klDiv (l0 c) (ρ i c) ≠ ∞) ∧ 0 < εH ∧
      ∃ gd hd : Fin 2 → Bool → ℝ → ℝ≥0,
        ∀ i, IsTiltComparable θ l0 (ρ i) (bestArm θ) (gd i) (hd i) := by
  have h (i : Fin 2) := tilt_hypotheses (r := ![oneQuarter, threeQuarters] i)
    (by fin_cases i <;> norm_num) (by fin_cases i <;> norm_num)
  choose gd hd hgh using fun i ↦ exists_isTiltComparable (h i).2.2.1 (h i).2.1 (h i).2.2.2.1
    (h i).2.2.2.2.1 (h i).2.2.2.2.2
  exact ⟨_, twoArmInstance oneQuarter, twoArmInstance half,
    fun i ↦ twoArmInstance (![oneQuarter, threeQuarters] i), 1, isStructuredClass_bernoulliClass,
    inferInstance, inferInstance, twoArmInstance_oneQuarter_mem, (h 0).1, (h 0).2.1,
    fun i ↦ (h i).2.2.1, fun i ↦ (h i).2.2.2.1, fun i ↦ (h i).2.2.2.2.1, fun i ↦ (h i).2.2.2.2.2,
    one_pos, gd, hd, hgh⟩

/-- `lem:fluct`: the setting of `bernoulli_hypotheses`, one constant `c'` that bounds the counts at
every `ℓ ≥ 1`, `λ = (Ber(1/2), Ber(3/4))` and the tilt `λ⁰ = (Ber(1/2), Ber(1/2))`. -/
lemma last_batch_both_instances_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (x : ℝ)
      (alg : Algorithm Unit Bool ℝ) (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ)
      (l l0 : Kernel Bool ℝ) (c' : ℝ), IsStructuredClass Θ ∧ 1 < x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g Θ ∧ θ ∈ Θ ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∀ b, b ≠ bestArm θ → ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit θ)) ≤ c' * Real.log (g.t ℓ)) ∧
      l ∈ confusing Θ θ ∧ (∀ c, klDiv (θ c) (l c) ≠ ∞) ∧ (∀ c, l0 c ∈ unitLaws) ∧
      l0 (bestArm θ) = θ (bestArm θ) ∧ (∀ c, klDiv (l0 c) (θ c) ≠ ∞) ∧
      ∀ c, klDiv (l0 c) (l c) ≠ ∞ := by
  have h := bernoulli_hypotheses
  obtain ⟨c', hc'⟩ := exists_hyDExpTwo_count_le
  have h1 := tilt_hypotheses (r := threeQuarters) (by norm_num) threeQuarters_lt_one
  have h2 := tilt_hypotheses (r := oneQuarter) (by norm_num) (by norm_num)
  exact ⟨_, dExpTwo, 2, hyDExpTwo, twoArmInstance oneQuarter, inferInstance,
    twoArmInstance threeQuarters, twoArmInstance half, c', h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2, hc', twoArmInstance_mem_confusing_of_mem oneQuarter_lt_half
      half_lt_threeQuarters (twoArmInstance_mem_bernoulliClass_of_half_lt half_lt_threeQuarters
        threeQuarters_lt_one), h1.2.2.2.2.1, h1.1, h1.2.1, h2.2.2.2.2.2, h1.2.2.2.2.2⟩

/-- The laws of the arm `false` in `(Ber(1/2), Ber(1/4))` and `(Ber(1/2), Ber(3/4))` differ. -/
lemma twoArmInstance_threeQuarters_false_ne :
    twoArmInstance threeQuarters false ≠ twoArmInstance oneQuarter false := fun h ↦ by
  have h1 := meanVec_twoArmInstance oneQuarter false
  have h2 := meanVec_twoArmInstance threeQuarters false
  simp only [meanVec, Bool.false_eq_true, ite_false] at h1 h2
  rw [← h, h2] at h1
  norm_num at h1

/-- `lem:midpoint`: `P = Ber(1/4)`, `Q = Ber(3/4)`, with Mathlib's densities; `Z` and `H` are given
by their defining equations. -/
lemma bhattacharyya_midpoint_satisfiable :
    ∃ (P Q : Measure ℝ) (p q : ℝ → ℝ≥0∞), P ∈ unitLaws ∧ Q ∈ unitLaws ∧ klDiv P Q ≠ ∞ ∧ P ≠ Q ∧
      Measurable p ∧ Measurable q ∧ P = (P + Q).withDensity p ∧ Q = (P + Q).withDensity q :=
  ⟨twoArmInstance oneQuarter false, twoArmInstance threeQuarters false, _, _,
    (twoArmInstance_mem_unitBandits (by norm_num)).1 false,
    (twoArmInstance_mem_unitBandits threeQuarters_lt_one).1 false,
    klDiv_twoArmInstance_ne_top _ (by norm_num) threeQuarters_lt_one false,
    twoArmInstance_threeQuarters_false_ne.symm, Measure.measurable_rnDeriv _ _,
    Measure.measurable_rnDeriv _ _,
    (Measure.withDensity_rnDeriv_eq _ _ (Measure.le_add_right le_rfl).absolutelyContinuous).symm,
    (Measure.withDensity_rnDeriv_eq _ _ (Measure.le_add_left le_rfl).absolutelyContinuous).symm⟩

/-- `thm:fluct`, the lower bound: the setting of `bernoulli_hypotheses`, `λ = (Ber(1/2), Ber(3/4))`,
which differs from `θ = (Ber(1/2), Ber(1/4))` on the arm `false` only. -/
lemma regret_limsup_bhattacharyya_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (x : ℝ)
      (alg : Algorithm Unit Bool ℝ) (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ)
      (l : Kernel Bool ℝ) (b : Bool), IsStructuredClass Θ ∧ 1 < x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g Θ ∧ θ ∈ Θ ∧ l ∈ confusing Θ θ ∧ l b ≠ θ b ∧
      (∀ c, c ≠ b → l c = θ c) ∧ klDiv (θ b) (l b) ≠ ∞ := by
  have h := bernoulli_hypotheses
  refine ⟨_, dExpTwo, 2, hyDExpTwo, twoArmInstance oneQuarter, inferInstance,
    twoArmInstance threeQuarters, false, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
    twoArmInstance_mem_confusing_of_mem oneQuarter_lt_half half_lt_threeQuarters
      (twoArmInstance_mem_bernoulliClass_of_half_lt half_lt_threeQuarters threeQuarters_lt_one),
    twoArmInstance_threeQuarters_false_ne, fun c hc ↦ ?_,
    klDiv_twoArmInstance_ne_top _ (by norm_num) threeQuarters_lt_one false⟩
  obtain rfl : c = true := by simpa using hc
  exact twoArmInstance_true _ _

/-- `thm:fluct`, the two divergences: the instances of `regret_limsup_bhattacharyya_satisfiable`. -/
lemma two_mul_chernoffCoeff_half_le_klDiv_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (x : ℝ) (θ l : Kernel Bool ℝ) (b : Bool), IsStructuredClass Θ ∧
      1 < x ∧ θ ∈ Θ ∧ l ∈ confusing Θ θ ∧ l b ≠ θ b ∧ (∀ c, c ≠ b → l c = θ c) ∧
      klDiv (θ b) (l b) ≠ ∞ := by
  obtain ⟨Θ, -, x, -, θ, -, l, b, h1, h2, -, -, -, h3⟩ := regret_limsup_bhattacharyya_satisfiable
  exact ⟨Θ, x, θ, l, b, h1, h2, h3⟩

/-- `cor:twofull`, the class and the constants, and (iii): `q = 1/4`, `r = 3/4`; `Θ_{q,r}`,
`Bh_{q,r}` and `Ch⋆_{q,r}` are given by their defining equations. -/
lemma twoFull_constants_satisfiable :
    ∃ q r : I, 0 < (q : ℝ) ∧ (q : ℝ) < 1 / 2 ∧ 1 / 2 < (r : ℝ) ∧ (r : ℝ) < 1 :=
  ⟨oneQuarter, threeQuarters, by norm_num, oneQuarter_lt_half, half_lt_threeQuarters,
    threeQuarters_lt_one⟩

/-- `cor:twofull`(i): `q = 1/4`, `r = 3/4`, the grid `𝖣_2` with `x = 2` and HY. -/
lemma twoFull_regret_lower_satisfiable :
    ∃ (q r : I) (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (x : ℝ)
      (alg : Algorithm Unit Bool ℝ), 0 < (q : ℝ) ∧ (q : ℝ) < 1 / 2 ∧ 1 / 2 < (r : ℝ) ∧
      (r : ℝ) < 1 ∧ Θ = {twoArmInstance q, twoArmInstance r} ∧ 1 < x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g Θ := by
  refine ⟨oneQuarter, threeQuarters, _, dExpTwo, 2, hyDExpTwo, by norm_num, oneQuarter_lt_half,
    half_lt_threeQuarters, threeQuarters_lt_one, rfl, by norm_num, tendsto_ratio_dExpTwo,
    hyDExpTwo_isBatched, hyDExpTwo_isConsistent ?_⟩
  rintro θ (rfl | rfl)
  · exact twoArmInstance_mem_unitBandits (by norm_num)
  · exact twoArmInstance_mem_unitBandits threeQuarters_lt_one

/-- `cor:twofull`(ii): `q = 1/4`, `r = 3/4`, an order of `Θ_{q,r}` and of the arms, `ε = 1/2`, the
grid `𝖣_2` with `x = 2`; `Ch⋆_{q,r}` and `w` are given by their defining equations. -/
lemma twoFull_feml_satisfiable :
    ∃ (q r : I) (Θ : Set (Kernel Bool ℝ)) (_ : Nonempty Θ) (M : ℕ) (_ : Fin M ≃ Θ)
      (_ : Fin (Fintype.card Bool) ≃ Bool) (ε : ℝ) (g : Grid (Fintype.card Bool)) (x : ℝ),
      0 < (q : ℝ) ∧ (q : ℝ) < 1 / 2 ∧ 1 / 2 < (r : ℝ) ∧ (r : ℝ) < 1 ∧
      Θ = {twoArmInstance q, twoArmInstance r} ∧ 0 < ε ∧ 1 < x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) :=
  ⟨oneQuarter, threeQuarters, {twoArmInstance oneQuarter, twoArmInstance threeQuarters},
    ⟨⟨_, Or.inl rfl⟩⟩, _, (Finite.equivFin _).symm, orderBool, 1 / 2, dExpTwo, 2, by norm_num,
    oneQuarter_lt_half, half_lt_threeQuarters, threeQuarters_lt_one, rfl, by norm_num, by norm_num,
    tendsto_ratio_dExpTwo⟩

end Incognita.P012
