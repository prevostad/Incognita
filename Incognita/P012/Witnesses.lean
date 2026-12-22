/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.Checks

/-! # P012: joint satisfiability of the hypotheses of the frozen statements

For each frozen statement `Incognita.Statements.P012.<name>`, the lemma `<name>_satisfiable` gives
an explicit instance satisfying all its hypotheses at once (AGENTS.md §6.4). The instances are the
two-instance class `Θ_p = {θ°, θ^p}` of [INC-P012, Definition `def:two`] at `p = 3/4`, and the
class `{θ°}` of a single instance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits
open Incognita.BatchedBandits

open scoped ENNReal unitInterval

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

end Incognita.P012
