/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses

/-! # P007, `lem:gms-classes`(ii): always pulling `b` is not pairwise symmetric

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:gms-classes`(ii)] The learner `Cons^b` that always pulls `b` is not
pairwise symmetric for optimal arms on any class `E` that contains an instance `ν` in which `b` and
another arm `a` are optimal with `ν_a = ν_b`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `Cons^b` is LML's `Algorithm.const (Measure.dirac b)`; the class is
  `IsPairwiseSymmetricOptimal` (Definition `def:pairwise`).
* The instance `ν` is a Markov kernel whose laws have finite means (`hν1`: Definition
  `def:instance`, `ν_a ∈ 𝒫_1`); "optimal" is `gap ν · = 0` (LML's `gap`).
* The example "(for example `ℬ^α`)" is the frozen statement
  `Incognita.Statements.P007.not_isPairwiseSymmetricOptimal_const_bernoulli`. The arm `c` of the
  lemma's preamble is not used by item (ii) and does not appear. -/
theorem Incognita.Statements.P007.not_isPairwiseSymmetricOptimal_const {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {ν : ProbabilityTheory.Kernel α ℝ}
    [ProbabilityTheory.IsMarkovKernel ν] (hνE : ν ∈ E)
    (hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) {a b : α} (hab : a ≠ b)
    (ha : Bandits.gap ν a = 0) (hb : Bandits.gap ν b = 0) (hlaw : ν a = ν b) :
    ¬ Incognita.StochasticBandits.IsPairwiseSymmetricOptimal
      (Learning.Algorithm.const (MeasureTheory.Measure.dirac b)) E := by
  sorry
