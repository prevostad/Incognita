/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.Checks
public import Incognita.P000.Witnesses

/-! # P012: joint satisfiability of the hypotheses of the frozen statements

For each frozen statement `Incognita.Statements.P012.<name>`, the lemma `<name>_satisfiable` gives
an explicit instance satisfying all its hypotheses at once (AGENTS.md §6.4). The instances are the
two-instance class `Θ_p = {θ°, θ^p}` of [INC-P012, Definition `def:two`] at `p = 3/4`, and the
class `{θ°}` of a single instance. The statements about a learner use the doubly exponential grid
`𝖣_2` (ratio limit `x = 2`) and HY of [INC-P000] with its default parameters, which is batched on
every grid (`isBatched_hyAlg`) and consistent on `𝒫` at the batch ends of every convergent grid
(`Incognita.P000.hy_isConsistent`), hence on every class `Θ ⊆ 𝒫`; its counts are logarithmic
(`Incognita.P000.hy_tendsto_count`). The laws of the statements on Chernoff coefficients are Dirac
masses on `[0, 1]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits
open Incognita.BatchedBandits Incognita.P006 Incognita.P000

open scoped ENNReal NNReal unitInterval

namespace Incognita.P012

/-- The parameter `p = 3/4` of the two-instance class `Θ_p`. -/
noncomputable abbrev threeQuarters : I := ⟨3 / 4, by norm_num, by norm_num⟩

lemma half_lt_threeQuarters : 1 / 2 < (threeQuarters : ℝ) := by norm_num

lemma threeQuarters_lt_one : (threeQuarters : ℝ) < 1 := by norm_num

/-- The two-instance class `Θ_{3/4}` satisfies Assumption `ass:class`. -/
lemma isStructuredClass_threeQuarters :
    IsStructuredClass {twoArmInstance 0, twoArmInstance threeQuarters} :=
  isStructuredClass_twoInstance half_lt_threeQuarters threeQuarters_lt_one

/-- `lem:boundary`(i): the class `Θ_{3/4}` and its instance `θ°`. -/
lemma boundary_le_structured_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (θ : Kernel Bool ℝ), IsStructuredClass Θ ∧ θ ∈ Θ :=
  ⟨_, _, isStructuredClass_threeQuarters, Or.inl rfl⟩

/-- `lem:boundary`(ii): the finite class `Θ_{3/4}` and its instance `θ°`. -/
lemma boundary_of_finite_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (θ : Kernel Bool ℝ), IsStructuredClass Θ ∧ Θ.Finite ∧ θ ∈ Θ :=
  ⟨_, _, isStructuredClass_threeQuarters, Set.toFinite _, Or.inl rfl⟩

/-- `lem:path`: the class `{θ°}` of a single instance, which has no confusing instance, so the
hypothesis on the confusing instances holds. -/
lemma boundary_eq_structured_of_path_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (θ : Kernel Bool ℝ), IsStructuredClass Θ ∧ θ ∈ Θ ∧
      ∀ l ∈ confusing Θ θ, ∃ l0 ∈ boundaryAlternatives Θ θ,
        ∀ b, klDiv (θ b) (l0 b) ≤ klDiv (θ b) (l b) := by
  refine ⟨{twoArmInstance 0}, twoArmInstance 0, ⟨?_, ?_⟩, rfl, ?_⟩
  · rintro θ rfl
    exact twoArmInstance_mem_unitBandits (by simp)
  · rintro θ rfl
    exact ⟨true, gap_pos_of_lt_half (by simp)⟩
  · intro l hl
    have hl' : l = twoArmInstance 0 := hl.1.1
    subst hl'
    exact absurd hl (not_mem_confusing_self _ _)

/-! ### Common instances of the new statements -/

/-- The class `{θ°}` of a single instance satisfies Assumption `ass:class`. -/
lemma isStructuredClass_singleton_zero : IsStructuredClass {twoArmInstance 0} := by
  refine ⟨?_, ?_⟩
  · rintro θ rfl
    exact twoArmInstance_mem_unitBandits (by simp)
  · rintro θ rfl
    exact ⟨true, gap_pos_of_lt_half (by simp)⟩

/-- HY with the default parameters on `𝖣_2`, as an algorithm on two arms. -/
noncomputable abbrev hyDExpTwo : Algorithm Unit Bool ℝ := hy 1 2 dExpTwo

lemma hyDExpTwo_isBatched : IsBatched hyDExpTwo dExpTwo :=
  isBatched_hyAlg 1 2 _ _ _ dExpTwo

/-- HY on `𝖣_2` is consistent at the batch ends on every class `Θ ⊆ 𝒫`. -/
lemma hyDExpTwo_isConsistent {Θ : Set (Kernel Bool ℝ)} (hΘ : Θ ⊆ unitBandits Bool) :
    IsConsistentAtBatchEnds hyDExpTwo dExpTwo Θ :=
  (Incognita.P000.hy_isConsistent two_le_card_bool dExpTwo (by norm_num) tendsto_ratio_dExpTwo
    zero_le_one le_rfl).mono hΘ

/-- Under HY on `𝖣_2`, the counts of the sub-optimal arm `false` of `θ°` are `O(log t_ℓ)`. -/
lemma hyDExpTwo_log :
    ∀ b, b ≠ bestArm (twoArmInstance 0) → Asymptotics.IsBigO Filter.atTop
      (fun ℓ : ℕ ↦ ∫ ω, (pullCount IT.action b (dExpTwo.t ℓ) ω : ℝ)
        ∂(trajMeasure hyDExpTwo (Environment.bandit (twoArmInstance 0))))
      (fun ℓ : ℕ ↦ Real.log (dExpTwo.t ℓ)) := by
  intro b hb
  rw [bestArm_of_lt_half (by simp)] at hb
  have hgap : 0 < gap (twoArmInstance 0) b := gap_pos_of_lt_half (q := 0) (by simp) b hb
  have hT := Incognita.P000.hy_tendsto_count two_le_card_bool dExpTwo (by norm_num)
    tendsto_ratio_dExpTwo zero_le_one le_rfl (twoArmInstance 0)
    (twoArmInstance_mem_unitBandits (by simp)) hgap
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ hT
  filter_upwards [Filter.eventually_ge_atTop 1] with ℓ hℓ hlog
  exfalso
  have h2 : (2 : ℝ) ≤ dExpTwo.t ℓ := by exact_mod_cast dExpTwo.two_le_t hℓ
  exact (Real.log_pos (by linarith)).ne' hlog

/-- The class `Θ_{3/4}` as a set. -/
noncomputable abbrev classThreeQuarters : Set (Kernel Bool ℝ) :=
  {twoArmInstance 0, twoArmInstance threeQuarters}

/-- The hypotheses shared by the statements about a learner: the finite class `Θ_{3/4}`, the
grid `𝖣_2` with ratio limit `x = 2`, HY (batched on `𝖣_2` and consistent on `Θ_{3/4}`),
`θ° ∈ Θ_{3/4}` and `θ^{3/4} ∈ Θ_{3/4}`, whose optimal arm differs from that of `θ°`. -/
lemma learner_hypotheses :
    IsStructuredClass classThreeQuarters ∧ classThreeQuarters.Finite ∧ (1 : ℝ) < 2 ∧
      Filter.Tendsto dExpTwo.ratio Filter.atTop (nhds 2) ∧ IsBatched hyDExpTwo dExpTwo ∧
      IsConsistentAtBatchEnds hyDExpTwo dExpTwo classThreeQuarters ∧
      twoArmInstance 0 ∈ classThreeQuarters ∧ twoArmInstance threeQuarters ∈ classThreeQuarters ∧
      bestArm (twoArmInstance threeQuarters) ≠ bestArm (twoArmInstance 0) := by
  refine ⟨isStructuredClass_threeQuarters, Set.toFinite _, by norm_num, tendsto_ratio_dExpTwo,
    hyDExpTwo_isBatched, hyDExpTwo_isConsistent isStructuredClass_threeQuarters.1, Or.inl rfl,
    Or.inr rfl, ?_⟩
  rw [bestArm_of_half_lt half_lt_threeQuarters, bestArm_of_lt_half (by simp)]
  decide

/-! ### `lem:chernoff` -/

/-- `lem:chernoff`(i): `P = Q = γ = δ_0`, `s = 0`, densities `f_P = f_Q = 1`. -/
lemma chernoff_lintegral_eq_exp_satisfiable :
    ∃ (P Q : Measure ℝ) (s : ℝ) (γ : Measure ℝ) (_ : SigmaFinite γ) (fP fQ : ℝ → ℝ≥0∞),
      P ∈ unitLaws ∧ Q ∈ unitLaws ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧ Measurable fP ∧ Measurable fQ ∧
        P = γ.withDensity fP ∧ Q = γ.withDensity fQ :=
  ⟨_, _, 0, Measure.dirac 0, inferInstance, 1, 1, Incognita.P000.dirac_zero_mem_unitLaws,
    Incognita.P000.dirac_zero_mem_unitLaws, ⟨le_rfl, zero_le_one⟩, measurable_one, measurable_one,
    withDensity_one.symm, withDensity_one.symm⟩

/-- `lem:chernoff`(ii): `P = Q = δ_0` and `s = 0`. -/
lemma chernoffCoeff_le_klDiv_satisfiable :
    ∃ (P Q : Measure ℝ) (s : ℝ), P ∈ unitLaws ∧ Q ∈ unitLaws ∧ s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨_, _, 0, Incognita.P000.dirac_zero_mem_unitLaws, Incognita.P000.dirac_zero_mem_unitLaws,
    ⟨le_rfl, zero_le_one⟩⟩

/-- `lem:chernoff`(iii): `P = δ_0` and `Q = δ_1`. -/
lemma chernoffCoeff_half_pos_satisfiable :
    ∃ P Q : Measure ℝ, P ∈ unitLaws ∧ Q ∈ unitLaws ∧ P ≠ Q := by
  refine ⟨Measure.dirac 0, Measure.dirac 1, Incognita.P000.dirac_zero_mem_unitLaws,
    dirac_mem_unitLaws (by simp), fun h ↦ ?_⟩
  have := congrArg (fun μ : Measure ℝ ↦ μ {0}) h
  simp at this

/-- `lem:chernoff`(iv), existence: the finite class `Θ_{3/4}`. -/
lemma exists_isCovering_satisfiable :
    ∃ Θ : Set (Kernel Bool ℝ), IsStructuredClass Θ ∧ Θ.Finite :=
  ⟨_, isStructuredClass_threeQuarters, Set.toFinite _⟩

/-- `lem:chernoff`(iv), the bound: the class `{θ°}`, which every allocation covers (here `w = 0`),
and its instance `θ°`. -/
lemma structuredConstant_le_allocationCost_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (w : Bool → ℝ≥0) (θ : Kernel Bool ℝ), IsStructuredClass Θ ∧
      Θ.Finite ∧ IsCovering Θ w ∧ θ ∈ Θ :=
  ⟨_, 0, _, isStructuredClass_singleton_zero, Set.toFinite _, isCovering_singleton _ _, rfl⟩

/-! ### `prop:lower` and `thm:main`(i) -/

/-- `prop:lower`(i): the class `Θ_{3/4}`, the grid `𝖣_2`, HY, `θ = θ°` and `λ = θ^{3/4}`. -/
lemma one_batch_ahead_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ)
      (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ) (l : Kernel Bool ℝ), IsStructuredClass Θ ∧
      IsBatched alg g ∧ IsConsistentAtBatchEnds alg g Θ ∧ θ ∈ Θ ∧ l ∈ Θ ∧
      bestArm l ≠ bestArm θ :=
  have h := learner_hypotheses
  ⟨_, _, _, _, inferInstance, _, h.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- `prop:lower`(ii), first claim: the class `Θ_{3/4}`, whose confusing instances form a finite
set, the grid `𝖣_2`, HY and `θ°`. -/
lemma regret_one_batch_ahead_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ)
      (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ), IsStructuredClass Θ ∧
      IsBatched alg g ∧ IsConsistentAtBatchEnds alg g Θ ∧ θ ∈ Θ ∧ (confusing Θ θ).Finite :=
  have h := learner_hypotheses
  ⟨_, _, _, _, inferInstance, h.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.1.subset fun _ hl ↦ hl.1.1⟩

/-- `prop:lower`(ii), second claim: as for `regret_one_batch_ahead`, with `x = 2`. -/
lemma regret_lower_of_finite_confusing_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (x : ℝ)
      (alg : Algorithm Unit Bool ℝ) (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ),
      IsStructuredClass Θ ∧ 1 ≤ x ∧ Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧
      IsBatched alg g ∧ IsConsistentAtBatchEnds alg g Θ ∧ θ ∈ Θ ∧ (confusing Θ θ).Finite :=
  have h := learner_hypotheses
  ⟨_, _, 2, _, _, inferInstance, h.1, by norm_num, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.1.subset fun _ hl ↦ hl.1.1⟩

/-- `thm:main`(i): the finite class `{θ°}`, covered by `w = 0`, `ε = 1`, the grid `𝖣_2` with
`x = 2`, HY and `θ°`. -/
lemma regret_lower_finite_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (w : Bool → ℝ≥0) (ε : ℝ) (g : Grid (Fintype.card Bool)) (x : ℝ)
      (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ) (alg : Algorithm Unit Bool ℝ),
      IsStructuredClass Θ ∧ Θ.Finite ∧ IsCovering Θ w ∧ 0 < ε ∧ 1 ≤ x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ θ ∈ Θ ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g Θ :=
  ⟨_, 0, 1, dExpTwo, 2, _, inferInstance, hyDExpTwo, isStructuredClass_singleton_zero,
    Set.toFinite _, isCovering_singleton _ _, one_pos, by norm_num, tendsto_ratio_dExpTwo, rfl,
    hyDExpTwo_isBatched, hyDExpTwo_isConsistent isStructuredClass_singleton_zero.1⟩

/-! ### `thm:boundary` and `thm:twolevel` -/

/-- `thm:boundary`(i), second claim: the class `Θ_{3/4}`, the grid `𝖣_2` with `x = 2`, HY and
`θ°`, whose sub-optimal arm has logarithmic counts. -/
lemma regret_liminf_boundary_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (x : ℝ)
      (alg : Algorithm Unit Bool ℝ) (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ),
      IsStructuredClass Θ ∧ 1 < x ∧ Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧
      IsBatched alg g ∧ IsConsistentAtBatchEnds alg g Θ ∧ θ ∈ Θ ∧
      ∀ b, b ≠ bestArm θ → Asymptotics.IsBigO Filter.atTop
        (fun ℓ : ℕ ↦ ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit θ)))
        (fun ℓ : ℕ ↦ Real.log (g.t ℓ)) :=
  have h := learner_hypotheses
  ⟨_, _, 2, _, _, inferInstance, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, hyDExpTwo_log⟩

/-- `thm:boundary`(ii): the class `Θ_{3/4}`, the grid `𝖣_2` with `x = 2`, HY and `θ°`. -/
lemma regret_limsup_boundary_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (x : ℝ)
      (alg : Algorithm Unit Bool ℝ) (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ),
      IsStructuredClass Θ ∧ 1 < x ∧ Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧
      IsBatched alg g ∧ IsConsistentAtBatchEnds alg g Θ ∧ θ ∈ Θ :=
  have h := learner_hypotheses
  ⟨_, _, 2, _, _, inferInstance, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1⟩

/-- `thm:twolevel`(i): as for `regret_liminf_boundary` (`x = 2 ≥ 1`). -/
lemma regret_liminf_twoLevel_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (x : ℝ)
      (alg : Algorithm Unit Bool ℝ) (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ),
      IsStructuredClass Θ ∧ 1 ≤ x ∧ Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧
      IsBatched alg g ∧ IsConsistentAtBatchEnds alg g Θ ∧ θ ∈ Θ ∧
      ∀ b, b ≠ bestArm θ → Asymptotics.IsBigO Filter.atTop
        (fun ℓ : ℕ ↦ ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit θ)))
        (fun ℓ : ℕ ↦ Real.log (g.t ℓ)) :=
  have h := learner_hypotheses
  ⟨_, _, 2, _, _, inferInstance, h.1, h.2.2.1.le, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, hyDExpTwo_log⟩

/-- `thm:twolevel`(ii): as for `regret_limsup_boundary` (`x = 2 ≥ 1`). -/
lemma regret_limsup_twoLevel_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (x : ℝ)
      (alg : Algorithm Unit Bool ℝ) (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ),
      IsStructuredClass Θ ∧ 1 ≤ x ∧ Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧
      IsBatched alg g ∧ IsConsistentAtBatchEnds alg g Θ ∧ θ ∈ Θ :=
  have h := learner_hypotheses
  ⟨_, _, 2, _, _, inferInstance, h.1, h.2.2.1.le, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1⟩

/-! ### `lem:twolevel` -/

/-- `lem:twolevel`(i): the class `Θ_{3/4}`, `θ°` and `x = 2`. -/
lemma twoLevelConstant_bounds_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (θ : Kernel Bool ℝ) (x : ℝ), IsStructuredClass Θ ∧ θ ∈ Θ ∧
      1 ≤ x :=
  ⟨_, _, 2, isStructuredClass_threeQuarters, Or.inl rfl, by norm_num⟩

/-- `lem:twolevel`(ii): the finite class `Θ_{3/4}`, `θ°` and `x = 2`. -/
lemma twoLevelConstant_eq_of_boundary_empty_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (θ : Kernel Bool ℝ) (x : ℝ), IsStructuredClass Θ ∧ θ ∈ Θ ∧
      1 ≤ x ∧ (boundaryAlternatives Θ θ = ∅ ∨ Θ.Finite) :=
  ⟨_, _, 2, isStructuredClass_threeQuarters, Or.inl rfl, by norm_num, Or.inr (Set.toFinite _)⟩

/-- `lem:twolevel`(iii): the class `Θ_{3/4}`, `θ°` and `x = 2`. -/
lemma twoLevelConstant_eq_of_boundary_eq_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (θ : Kernel Bool ℝ) (x : ℝ), IsStructuredClass Θ ∧ θ ∈ Θ ∧
      1 ≤ x :=
  twoLevelConstant_bounds_satisfiable

end Incognita.P012
