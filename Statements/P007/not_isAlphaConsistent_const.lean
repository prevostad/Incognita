/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses
public import LeanMachineLearning.SequentialLearning.Algorithms.RandomSampling.Basic

/-! # P007, `lem:constant` (`γ`-consistency): always pulling `b` is not `γ`-consistent

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:constant`, its consequence on `Cons^b`, "neither `γ`-consistent for any
`γ ∈ [0, 1)`"] On every class `E` that contains an instance `ν` in which the arm `b` is suboptimal,
the learner `Cons^b` that always pulls `b` is not `γ`-consistent on `E`, for any `γ ∈ [0, 1)`.

Differences of form with the paper:
* This is one part of the "Consequently" sentence of the lemma. Its case `γ = 0`, for LMLExplore's
  `IsConsistent`, is `Incognita.Statements.P007.not_isConsistent_const`.
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`; `Finite` since the statement involves no sum over the arms) and
  `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `Cons^b` is LML's `Algorithm.const (Measure.dirac b)` (`p_t(h, ·) = δ_b`); `γ`-consistency is
  `IsAlphaConsistent γ` (Definition `def:consistent`: `R_T / T^p → 0` for every Markov `ν` of the
  class and every `p > γ`).
* The instance `ν` is a Markov kernel whose laws have finite means (`hν1`: Definition
  `def:instance`, `ν_a ∈ 𝒫_1`); "`b` is suboptimal" is `0 < gap ν b` (LML's `gap`). -/
theorem Incognita.Statements.P007.not_isAlphaConsistent_const {α : Type*} [Finite α]
    [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {ν : ProbabilityTheory.Kernel α ℝ}
    [ProbabilityTheory.IsMarkovKernel ν] (hνE : ν ∈ E)
    (hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) {b : α} (hb : 0 < Bandits.gap ν b)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ¬ Incognita.StochasticBandits.IsAlphaConsistent γ
      (Learning.Algorithm.const (MeasureTheory.Measure.dirac b)) E := by
  sorry
