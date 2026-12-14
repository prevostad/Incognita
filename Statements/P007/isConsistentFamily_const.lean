/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses

/-! # P007, `lem:classes`(v): the constant family of a consistent learner is consistent

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:classes`(v)] If a learner `π` is consistent on a class `E`, the constant
horizon-dependent learner `(π)_{T ≥ 1}` is consistent on `E`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`) and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
  Classes are sets of kernels; the convention that their laws lie in `𝒫_1` is not needed and not
  assumed.
* Consistency of `π` is LMLExplore's `IsConsistent` (Definition `def:consistent`, `γ = 0`). The
  horizon-dependent learner is `fun _ : ℕ ↦ π` (Definition `def:learner`, its value at `0` never
  used), and its consistency (Definition `def:consistent`, last sentence) is
  `IsAlphaConsistentFamily 0`. The class `E'` and the parameters `C`, `γ`, `γ'` of the lemma's
  preamble are not used by item (v) and do not appear. -/
theorem Incognita.Statements.P007.isConsistentFamily_const {α : Type*} [Finite α]
    [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {π : Learning.Algorithm Unit α ℝ}
    (h : LMLExplore.Bandits.IsConsistent π E) :
    Incognita.StochasticBandits.IsAlphaConsistentFamily 0 (fun _ ↦ π) E := by
  sorry
