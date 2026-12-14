/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses
public import LeanMachineLearning.SequentialLearning.Algorithms.Uniform

/-! # P007, `lem:gms-classes`(i): the uniform learner is pairwise symmetric and monotonic

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:gms-classes`(i)] The uniform learner `π^u` is pairwise symmetric for
optimal arms and monotonic on every class.

Differences of form with the paper:
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
  Classes are sets of kernels; the convention that their laws lie in `𝒫_1` is not needed and not
  assumed.
* `π^u` is LML's `Algorithm.uniform` (`Algorithm.const (uniformOn Set.univ)`: at every round the
  arm is drawn from the uniform law on `α`, Lemma `lem:constant`). The classes are
  `IsPairwiseSymmetricOptimal` (Definition `def:pairwise`) and `IsMonotonic` (Definition
  `def:monotonic`). The arms `b ≠ c` of the lemma's preamble are not used by item (i) and do not
  appear. -/
theorem Incognita.Statements.P007.uniform_isPairwiseSymmetricOptimal_isMonotonic {α : Type*}
    [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (E : Set (ProbabilityTheory.Kernel α ℝ)) :
    Incognita.StochasticBandits.IsPairwiseSymmetricOptimal
        (Learning.Algorithm.uniform : Learning.Algorithm Unit α ℝ) E ∧
      Incognita.StochasticBandits.IsMonotonic
        (Learning.Algorithm.uniform : Learning.Algorithm Unit α ℝ) E := by
  sorry
