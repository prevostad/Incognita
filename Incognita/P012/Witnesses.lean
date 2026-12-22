/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML
public import Incognita.P012.Chernoff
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
masses on `[0, 1]`. The statements about FEML use the class `Θ_{3/4}` with the allocation
`w^p = (0, 1 / log (1 / (1 - p)))` of [INC-P012, Corollary `cor:two`], which covers it
(`isCovering_allocThreeQuarters`).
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

/-! ### `FEML`: `thm:upper`, `thm:main`(ii)–(iii) and the lemmas of their proof -/

/-- `Ch_1(Ber(0), Ber(p)) = log (1 / (1 - p))` for `p < 1`: the two laws share only the atom `0`
[INC-P012, proof of Corollary `cor:two`, Step 3]. -/
lemma chernoffCoeff_one_dirac_bernoulliMeasure {p : I} (hp : (p : ℝ) < 1) :
    chernoffCoeff 1 (Measure.dirac (0 : ℝ)) (bernoulliMeasure 1 0 p) =
      ENNReal.ofReal (-Real.log (1 - p)) := by
  set fP : ℝ → ℝ≥0∞ := fun y ↦ if y = 0 then 1 else 0
  set fQ : ℝ → ℝ≥0∞ := fun y ↦ if y = 0 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p
  have hfP : Measurable fP := Measurable.ite (measurableSet_singleton 0) measurable_const
    measurable_const
  have hfQ : Measurable fQ := Measurable.ite (measurableSet_singleton 0) measurable_const
    measurable_const
  have hP : Measure.dirac (0 : ℝ) =
      (Measure.dirac (0 : ℝ) + Measure.dirac 1).withDensity fP := by
    rw [withDensity_add_measure, dirac_withDensity, dirac_withDensity]
    simp [fP]
  have hQ : bernoulliMeasure (1 : ℝ) 0 p =
      (Measure.dirac (0 : ℝ) + Measure.dirac 1).withDensity fQ := by
    rw [withDensity_add_measure, dirac_withDensity, dirac_withDensity, bernoulliMeasure_def,
      add_comm]
    simp only [fQ, ite_true, one_ne_zero, ite_false]
    have hr (q : I) (μ : Measure ℝ) :
        unitInterval.toNNReal q • μ = ENNReal.ofReal (q : ℝ) • μ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (unitInterval.nonneg q)]
      rfl
    rw [hr, hr, unitInterval.coe_symm_eq]
  have h := (chernoff_lintegral_eq_exp Incognita.P000.dirac_zero_mem_unitLaws
    (bernoulliMeasure_mem_unitLaws p) (s := 1) ⟨zero_le_one, le_rfl⟩ _ hfP hfQ hP hQ).1
  rw [Measure.restrict_add, lintegral_add_measure, setLIntegral_dirac, setLIntegral_dirac] at h
  have h1 : 0 < 1 - (p : ℝ) := by linarith
  simp only [fP, fQ, Set.mem_ofPred_eq, ite_true, one_ne_zero, ite_false, zero_lt_one,
    ENNReal.ofReal_pos, h1, and_self, lt_self_iff_false, false_and, sub_self, ENNReal.rpow_zero,
    ENNReal.rpow_one, one_mul, add_zero] at h
  have h2 : ENNReal.ofReal (1 - p) = EReal.exp (-(ENNReal.ofReal (-Real.log (1 - p)) : EReal)) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by
      linarith [Real.log_nonpos h1.le (by linarith [unitInterval.nonneg p])]), ← EReal.coe_neg,
      neg_neg, EReal.exp_coe, Real.exp_log h1]
  have h3 := EReal.exp_strictMono.injective (h.symm.trans h2)
  exact_mod_cast neg_injective h3

/-- The allocation `w^p = (0, 1 / k_p)`, `k_p = log (1 / (1 - p))`, at `p = 3/4` (`k_p = log 4`)
[INC-P012, Corollary `cor:two`]. -/
noncomputable abbrev allocThreeQuarters : Bool → ℝ≥0 :=
  fun b ↦ if b then 0 else (Real.log 4).toNNReal⁻¹

lemma log_four_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

lemma neg_log_one_sub_threeQuarters : -Real.log (1 - (threeQuarters : ℝ)) = Real.log 4 := by
  rw [← Real.log_inv]
  norm_num

/-- `w^p` covers `Θ_p` at `p = 3/4`, with `s = 1` for `(θ°, θ^p)` and `s = 0` for `(θ^p, θ°)`
[INC-P012, proof of Corollary `cor:two`, Step 3]. -/
lemma isCovering_allocThreeQuarters : IsCovering classThreeQuarters allocThreeQuarters := by
  have h1 : chernoffCoeff 1 (twoArmInstance 0 false) (twoArmInstance threeQuarters false) =
      ENNReal.ofReal (Real.log 4) := by
    rw [← neg_log_one_sub_threeQuarters,
      ← chernoffCoeff_one_dirac_bernoulliMeasure threeQuarters_lt_one]
    simp [twoArmInstance]
  have h0 : chernoffCoeff 0 (twoArmInstance threeQuarters false) (twoArmInstance 0 false) =
      ENNReal.ofReal (Real.log 4) := by
    rw [chernoffCoeff_comm, sub_zero, h1]
  have hk : (((Real.log 4).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (Real.log 4) = 1 := by
    have hne : (Real.log 4).toNNReal ≠ 0 := by simpa using log_four_pos
    rw [ENNReal.ofReal, ← ENNReal.coe_mul, inv_mul_cancel₀ hne, ENNReal.coe_one]
  rintro θ (rfl | rfl) l (rfl | rfl) hne
  · exact absurd rfl hne
  · refine ⟨1, by norm_num, ?_⟩
    rw [Fintype.sum_bool, h1]
    simp only [allocThreeQuarters, Bool.false_eq_true, ite_false, hk]
    exact le_add_self
  · refine ⟨0, by norm_num, ?_⟩
    rw [Fintype.sum_bool, h0]
    simp only [allocThreeQuarters, Bool.false_eq_true, ite_false, hk]
    exact le_add_self
  · exact absurd rfl hne

instance : Nonempty classThreeQuarters := ⟨⟨_, Or.inl rfl⟩⟩

/-- An order of the finite class `Θ_{3/4}`. -/
noncomputable abbrev orderThreeQuarters :
    Fin (Nat.card classThreeQuarters) ≃ classThreeQuarters :=
  (Finite.equivFin classThreeQuarters).symm

/-- An order of the two arms. -/
noncomputable abbrev orderBool : Fin (Fintype.card Bool) ≃ Bool := (Fintype.equivFin Bool).symm

/-- `thm:upper`, `thm:main`(ii), membership in `𝓜_0`: the class `Θ_{3/4}`, ordered by
`orderThreeQuarters` (and the arms by `orderBool`), the allocation `w^p` and `ε = 1/2`. The other
statements about FEML use the same class, orders, allocation and margin. -/
lemma feml_infoModel_zero_satisfiable :
    IsStructuredClass classThreeQuarters ∧ IsCovering classThreeQuarters allocThreeQuarters ∧
      (0 : ℝ) < 1 / 2 :=
  ⟨isStructuredClass_threeQuarters, isCovering_allocThreeQuarters, by norm_num⟩

/-- `thm:upper`(ii), `thm:main`(ii), consistency: the class, orders, allocation and margin of
`feml_infoModel_zero_satisfiable` on the grid `𝖣_2`, with ratio limit `x = 2`. -/
lemma feml_isConsistent_satisfiable :
    (IsStructuredClass classThreeQuarters ∧ IsCovering classThreeQuarters allocThreeQuarters ∧
      (0 : ℝ) < 1 / 2) ∧ (1 : ℝ) ≤ 2 ∧ Filter.Tendsto dExpTwo.ratio Filter.atTop (nhds 2) :=
  ⟨feml_infoModel_zero_satisfiable, by norm_num, tendsto_ratio_dExpTwo⟩

/-- `thm:upper`(i): as `feml_isConsistent_satisfiable`, at `θ°`. -/
lemma feml_count_le_satisfiable :
    (IsStructuredClass classThreeQuarters ∧ IsCovering classThreeQuarters allocThreeQuarters ∧
      (0 : ℝ) < 1 / 2) ∧ ((1 : ℝ) ≤ 2 ∧ Filter.Tendsto dExpTwo.ratio Filter.atTop (nhds 2)) ∧
      IsMarkovKernel (twoArmInstance 0) ∧ twoArmInstance 0 ∈ classThreeQuarters :=
  ⟨feml_infoModel_zero_satisfiable, feml_isConsistent_satisfiable.2, inferInstance, Or.inl rfl⟩

/-- The arm `false` is not the optimal arm of `θ°`. -/
lemma false_ne_bestArm : false ≠ bestArm (twoArmInstance 0) := by
  rw [bestArm_of_lt_half (by simp)]
  decide

/-- `thm:upper`(ii), the counts: as `feml_count_le_satisfiable`, with the sub-optimal arm `false`
of `θ°`. -/
lemma feml_limsup_count_satisfiable :
    (IsStructuredClass classThreeQuarters ∧ IsCovering classThreeQuarters allocThreeQuarters ∧
      (0 : ℝ) < 1 / 2) ∧ ((1 : ℝ) ≤ 2 ∧ Filter.Tendsto dExpTwo.ratio Filter.atTop (nhds 2)) ∧
      IsMarkovKernel (twoArmInstance 0) ∧ twoArmInstance 0 ∈ classThreeQuarters ∧
      false ≠ bestArm (twoArmInstance 0) :=
  ⟨feml_infoModel_zero_satisfiable, feml_isConsistent_satisfiable.2, inferInstance, Or.inl rfl,
    false_ne_bestArm⟩

/-- `thm:upper`(ii), `thm:main`(ii), the regret: the hypotheses of `thm:upper`(i). -/
lemma feml_limsup_regret_satisfiable :
    (IsStructuredClass classThreeQuarters ∧ IsCovering classThreeQuarters allocThreeQuarters ∧
      (0 : ℝ) < 1 / 2) ∧ ((1 : ℝ) ≤ 2 ∧ Filter.Tendsto dExpTwo.ratio Filter.atTop (nhds 2)) ∧
      IsMarkovKernel (twoArmInstance 0) ∧ twoArmInstance 0 ∈ classThreeQuarters :=
  feml_count_le_satisfiable

/-- `thm:main`(iii), second claim: as `feml_limsup_regret_satisfiable`; at `θ°`,
`c_{w^p}(θ°) = 1 / (2 log 4) ≤ C(θ°)` and `x = 2 > 1 + ε = 3/2`. -/
lemma feml_limsup_lt_sq_satisfiable :
    (IsStructuredClass classThreeQuarters ∧ IsCovering classThreeQuarters allocThreeQuarters ∧
      (0 : ℝ) < 1 / 2) ∧ ((1 : ℝ) ≤ 2 ∧ Filter.Tendsto dExpTwo.ratio Filter.atTop (nhds 2)) ∧
      IsMarkovKernel (twoArmInstance 0) ∧ twoArmInstance 0 ∈ classThreeQuarters ∧
      0 < structuredConstant classThreeQuarters (twoArmInstance 0) ∧
      ENNReal.ofReal ((1 + 1 / 2) * allocationCost allocThreeQuarters (twoArmInstance 0)) /
        structuredConstant classThreeQuarters (twoArmInstance 0) < ENNReal.ofReal 2 := by
  have hpos := pos_iff_ne_zero.2
    (structuredConstant_twoInstance_ne_zero half_lt_threeQuarters threeQuarters_lt_one)
  refine ⟨feml_infoModel_zero_satisfiable, feml_isConsistent_satisfiable.2, inferInstance,
    Or.inl rfl, hpos, ?_⟩
  -- `c_{w^p}(θ°) ≤ C(θ°)`: the constraint of the confusing instance `θ^p`
  have hle : ENNReal.ofReal (allocationCost allocThreeQuarters (twoArmInstance 0)) ≤
      structuredConstant classThreeQuarters (twoArmInstance 0) := by
    have h := div_klDiv_le_structuredConstant (twoArmInstance_mem_confusing half_lt_threeQuarters)
      (b := false) (fun a ha ↦ by
        cases a with
        | false => exact absurd rfl ha
        | true => exact twoArmInstance_true _ _)
    refine le_trans (le_of_eq ?_) h
    have hkl : klDiv (twoArmInstance 0 false) (twoArmInstance threeQuarters false) =
        ENNReal.ofReal (Real.log 4) := by
      simp only [twoArmInstance, LMLExplore.Bandits.bernoulliBandit_apply, Bool.false_eq_true,
        ite_false]
      rw [LMLExplore.klDiv_bernoulliMeasure one_ne_zero, Set.Icc.coe_zero,
        LMLExplore.klBer_zero_left threeQuarters_lt_one, neg_log_one_sub_threeQuarters]
    rw [hkl, ← ENNReal.ofReal_div_of_pos log_four_pos, allocationCost_twoArmInstance_zero,
      gap_twoArmInstance]
    congr 1
    simp only [allocThreeQuarters, Bool.false_eq_true, ite_false, Set.Icc.coe_zero, NNReal.coe_inv,
      Real.coe_toNNReal _ log_four_pos.le]
    norm_num
    ring
  have htop : structuredConstant classThreeQuarters (twoArmInstance 0) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (structuredConstant_le_allocationCost
      isStructuredClass_threeQuarters (Set.toFinite _) isCovering_allocThreeQuarters (Or.inl rfl))
  rw [ENNReal.div_lt_iff (Or.inl hpos.ne') (Or.inl htop), ENNReal.ofReal_mul (by norm_num)]
  calc ENNReal.ofReal (1 + 1 / 2) *
        ENNReal.ofReal (allocationCost allocThreeQuarters (twoArmInstance 0))
      ≤ ENNReal.ofReal (1 + 1 / 2) * structuredConstant classThreeQuarters (twoArmInstance 0) := by
        gcongr
    _ < ENNReal.ofReal 2 * structuredConstant classThreeQuarters (twoArmInstance 0) :=
        ENNReal.mul_lt_mul_left hpos.ne' htop
          ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))

/-- FEML has a run on every grid: almost every trajectory on the instance `θ°` is one. -/
lemma exists_feml_run (g : Grid (Fintype.card Bool)) :
    ∃ ω : ℕ → Unit × Bool × ℝ, ∀ n, IT.action n ω =
      FEML.next orderThreeQuarters orderBool allocThreeQuarters (1 / 2) g n
        (history IT.obs IT.action IT.feedback n ω) :=
  (IT.isAlgEnvSeq_trajMeasure (feml orderThreeQuarters orderBool allocThreeQuarters (1 / 2) g)
    (Environment.bandit (twoArmInstance 0))).action_ae_all_eq_deterministic.exists

/-- `lem:decomp`: the setting of `feml_infoModel_zero_satisfiable`, a run of FEML on the grid `𝖣_2`,
`ℓ = 2`, `θ°` and its sub-optimal arm `false`. -/
lemma feml_count_decomposition_satisfiable :
    (IsStructuredClass classThreeQuarters ∧ IsCovering classThreeQuarters allocThreeQuarters ∧
      (0 : ℝ) < 1 / 2) ∧ (∃ ω : ℕ → Unit × Bool × ℝ, ∀ n, IT.action n ω =
        FEML.next orderThreeQuarters orderBool allocThreeQuarters (1 / 2) dExpTwo n
          (history IT.obs IT.action IT.feedback n ω)) ∧ 2 ≤ 2 ∧
      twoArmInstance 0 ∈ classThreeQuarters ∧ false ≠ bestArm (twoArmInstance 0) :=
  ⟨feml_infoModel_zero_satisfiable, exists_feml_run _, le_rfl, Or.inl rfl, false_ne_bestArm⟩

/-- `lem:tracking`: as `feml_count_decomposition_satisfiable`; the ratios of `𝖣_2` are bounded,
`r_0` and `c_0` are given by their defining equations, and there is an allowed round `t` for every
value of `r_0`. -/
lemma feml_tracking_satisfiable :
    (IsStructuredClass classThreeQuarters ∧ IsCovering classThreeQuarters allocThreeQuarters ∧
      (0 : ℝ) < 1 / 2) ∧ (∃ ω : ℕ → Unit × Bool × ℝ, ∀ n, IT.action n ω =
        FEML.next orderThreeQuarters orderBool allocThreeQuarters (1 / 2) dExpTwo n
          (history IT.obs IT.action IT.feedback n ω)) ∧ BddAbove (Set.range dExpTwo.ratio) ∧
      ∀ r₀ : ℕ, ∃ t : ℕ, max (r₀ - 1) (dExpTwo.t 1 + 1) ≤ t :=
  ⟨feml_infoModel_zero_satisfiable, exists_feml_run _, tendsto_ratio_dExpTwo.bddAbove_range,
    fun _ ↦ ⟨_, le_rfl⟩⟩

/-- `lem:wrong`: the setting of `feml_infoModel_zero_satisfiable`, the grid `𝖣_2` and `θ°`. -/
lemma feml_wrong_decision_satisfiable :
    (IsStructuredClass classThreeQuarters ∧ IsCovering classThreeQuarters allocThreeQuarters ∧
      (0 : ℝ) < 1 / 2) ∧ BddAbove (Set.range dExpTwo.ratio) ∧
      IsMarkovKernel (twoArmInstance 0) ∧ twoArmInstance 0 ∈ classThreeQuarters :=
  ⟨feml_infoModel_zero_satisfiable, tendsto_ratio_dExpTwo.bddAbove_range, inferInstance,
    Or.inl rfl⟩

/-- `lem:mle`: the finite class `Θ_{3/4}`, `θ = θ°`, `λ = θ^{3/4}`, `s = 1/2` and `t = 1`; the
counts `n` and the learner are arbitrary. -/
lemma likelihood_ratio_tail_satisfiable :
    IsStructuredClass classThreeQuarters ∧ classThreeQuarters.Finite ∧
      IsMarkovKernel (twoArmInstance 0) ∧ twoArmInstance 0 ∈ classThreeQuarters ∧
      twoArmInstance threeQuarters ∈ classThreeQuarters ∧ (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      1 ≤ 1 :=
  ⟨isStructuredClass_threeQuarters, Set.toFinite _, inferInstance, Or.inl rfl, Or.inr rfl,
    by norm_num, le_rfl⟩

/-- `lem:level`, first claim: the grid `𝖣_2` and `ℓ = 2`. -/
lemma explorationLevel_t_eq_satisfiable : ∃ (K : ℕ) (_ : Grid K) (ℓ : ℕ), 2 ≤ ℓ :=
  ⟨_, dExpTwo, 2, le_rfl⟩

/-- `lem:level`, second claim: the grid `𝖣_2`, with ratio limit `x = 2`. -/
lemma explorationLevel_limsup_le_satisfiable :
    ∃ (K : ℕ) (g : Grid K) (x : ℝ), 1 ≤ x ∧ Filter.Tendsto g.ratio Filter.atTop (nhds x) :=
  ⟨_, dExpTwo, 2, by norm_num, tendsto_ratio_dExpTwo⟩

/-- `lem:sum`: the grid `𝖣_2`, with ratio limit `x = 2`, and `ε = 1`. -/
lemma summable_wrong_batches_satisfiable :
    ∃ (K : ℕ) (g : Grid K) (x ε : ℝ), 1 ≤ x ∧ Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧
      0 < ε :=
  ⟨_, dExpTwo, 2, 1, by norm_num, tendsto_ratio_dExpTwo, one_pos⟩

end Incognita.P012
