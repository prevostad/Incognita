/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LeanMachineLearning.SequentialLearning.IonescuTulceaSpace
public import LeanMachineLearning.SequentialLearning.FiniteActions

/-! # P006, `lem:counts`(i): the counts are at most `t`, nondecreasing, of sum `t`

Proof of the frozen statement `Incognita.Statements.P006.pullCount_bounds`
[INC-P006, Lemma `lem:counts`(i)], from LML's `pullCount_le`, `monotone_pullCount` and
`sum_pullCount`.
-/

@[expose] public section

namespace Incognita.P006

/-- [INC-P006, Lemma `lem:counts`(i)] At every point `ω` of the canonical space, `N_c(t) ≤ t`,
`t ↦ N_c(t)` is nondecreasing, and `∑_c N_c(t) = t`. -/
theorem pullCount_bounds {α : Type*} [Fintype α] [DecidableEq α]
    (ω : ℕ → Learning.Round Unit α ℝ) (t : ℕ) (c : α) :
    Learning.pullCount Learning.IT.action c t ω ≤ t ∧
      Monotone (fun s ↦ Learning.pullCount Learning.IT.action c s ω) ∧
      ∑ a, Learning.pullCount Learning.IT.action a t ω = t :=
  ⟨Learning.pullCount_le c t ω, Learning.monotone_pullCount c ω, Learning.sum_pullCount⟩

end Incognita.P006
