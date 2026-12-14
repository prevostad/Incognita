/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses

/-! # P007, `lem:classes`(iii): consistency implies uniform fast convergence

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:classes`(iii)] For a class `E` and a learner `π`, consistency on `E`
implies uniform fast convergence on `E`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
  Classes are sets of kernels; the convention that their laws lie in `𝒫_1` is not needed and not
  assumed.
* Consistency is LMLExplore's `IsConsistent` (Definition `def:consistent`, `γ = 0`); uniform fast
  convergence is `IsUniformlyFastConvergent` (Definition `def:ufc`). The class `E'` and the
  parameters `C`, `γ`, `γ'` of the lemma's preamble are not used by item (iii) and do not
  appear. -/
theorem Incognita.Statements.P007.isConsistent_isUniformlyFastConvergent {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {π : Learning.Algorithm Unit α ℝ}
    (h : LMLExplore.Bandits.IsConsistent π E) :
    Incognita.StochasticBandits.IsUniformlyFastConvergent π E := by
  sorry
