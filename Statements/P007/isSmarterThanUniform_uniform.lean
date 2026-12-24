/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses
public import LeanMachineLearning.SequentialLearning.Algorithms.Uniform

/-! # P007, `lem:constant` (uniform learner): it is smarter than the uniform learner

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:constant`, its consequence on `π^u`, "smarter than the uniform learner on
every class"] The uniform learner `π^u` is smarter than the uniform learner on every class.

Differences of form with the paper:
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = Fintype.card α ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
  Classes are sets of kernels; the convention that their laws lie in `𝒫_1` is not needed and not
  assumed.
* `π^u` is LML's `Algorithm.uniform` (at every round the arm is drawn from the uniform law on `α`,
  whatever the history); the class of learners is `IsSmarterThanUniform` (Definition
  `def:smarter`: `E[N_a(T)] ≥ T / K`, an inequality that is not strict). -/
theorem Incognita.Statements.P007.isSmarterThanUniform_uniform {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (E : Set (ProbabilityTheory.Kernel α ℝ)) :
    Incognita.StochasticBandits.IsSmarterThanUniform
      (Learning.Algorithm.uniform : Learning.Algorithm Unit α ℝ) E := by
  sorry
