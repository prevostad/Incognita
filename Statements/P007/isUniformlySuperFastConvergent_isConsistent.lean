/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses

/-! # P007, `lem:classes`(iv): uniform super-fast convergence implies consistency

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:classes`(iv)] For a class `E`, a learner `π` and `C > 0`, uniform
super-fast convergence on `E` with the constant `C` implies consistency on `E` and uniform fast
convergence on `E`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
  Classes are sets of kernels; the convention that their laws lie in `𝒫_1` is not needed and not
  assumed.
* Uniform super-fast convergence is `IsUniformlySuperFastConvergent π E C` (Definition `def:ufc`),
  consistency LMLExplore's `IsConsistent` (Definition `def:consistent`, `γ = 0`), uniform fast
  convergence `IsUniformlyFastConvergent`. The class `E'` and the parameters `γ`, `γ'` of the
  lemma's preamble are not used by item (iv) and do not appear. -/
theorem Incognita.Statements.P007.isUniformlySuperFastConvergent_isConsistent {α : Type*}
    [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {π : Learning.Algorithm Unit α ℝ} {C : ℝ}
    (hC : 0 < C) (h : Incognita.StochasticBandits.IsUniformlySuperFastConvergent π E C) :
    LMLExplore.Bandits.IsConsistent π E ∧
      Incognita.StochasticBandits.IsUniformlyFastConvergent π E := by
  sorry
