/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses
public import LeanMachineLearning.SequentialLearning.Algorithms.RandomSampling.Basic

/-! # P007, `lem:constant` (smarter than uniform): the learner that always pulls `b` is not

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:constant`, its consequence on `Cons^b`, "nor smarter than the uniform
learner"] On every class `E` that contains an instance `ν` in which the arm `b` is suboptimal, the
learner `Cons^b` that always pulls `b` is not smarter than the uniform learner on `E`.

Differences of form with the paper:
* This is one part of the "Consequently" sentence of the lemma.
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = Fintype.card α ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `Cons^b` is LML's `Algorithm.const (Measure.dirac b)` (`p_t(h, ·) = δ_b`); "smarter than the
  uniform learner" is `IsSmarterThanUniform` (Definition `def:smarter`: `E[N_a(T)] ≥ T / K` for
  every Markov `ν` of the class, every arm with `gap ν a = 0` and every `T ≥ 1`).
* The instance `ν` is a Markov kernel whose laws have finite means (`hν1`: Definition
  `def:instance`, `ν_a ∈ 𝒫_1`); "`b` is suboptimal" is `0 < gap ν b` (LML's `gap`). -/
theorem Incognita.Statements.P007.not_isSmarterThanUniform_const {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {ν : ProbabilityTheory.Kernel α ℝ}
    [ProbabilityTheory.IsMarkovKernel ν] (hνE : ν ∈ E)
    (hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) {b : α} (hb : 0 < Bandits.gap ν b) :
    ¬ Incognita.StochasticBandits.IsSmarterThanUniform
      (Learning.Algorithm.const (MeasureTheory.Measure.dirac b)) E := by
  sorry
