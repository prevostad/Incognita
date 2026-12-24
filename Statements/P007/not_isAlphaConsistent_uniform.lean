/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses
public import LeanMachineLearning.SequentialLearning.Algorithms.Uniform

/-! # P007, `lem:constant` (uniform learner): it is not `γ`-consistent

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:constant`, its consequence on `π^u`, "not `γ`-consistent for any
`γ ∈ [0, 1)`"] On every class `E` that contains an instance `ν` with a suboptimal arm `a`, the
uniform learner `π^u` is not `γ`-consistent on `E`, for any `γ ∈ [0, 1)`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`; `Finite` since the statement involves no sum over the arms) and
  `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `π^u` is LML's `Algorithm.uniform` (at every round the arm is drawn from the uniform law on `α`,
  whatever the history); `γ`-consistency is `IsAlphaConsistent γ` (Definition `def:consistent`:
  `R_T / T^p → 0` for every Markov `ν` of the class and every `p > γ`).
* The instance `ν` is a Markov kernel whose laws have finite means (`hν1`: Definition
  `def:instance`, `ν_a ∈ 𝒫_1`); "`a` is suboptimal" is `0 < gap ν a` (LML's `gap`). -/
theorem Incognita.Statements.P007.not_isAlphaConsistent_uniform {α : Type*} [Finite α]
    [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {ν : ProbabilityTheory.Kernel α ℝ}
    [ProbabilityTheory.IsMarkovKernel ν] (hνE : ν ∈ E)
    (hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) {a : α} (ha : 0 < Bandits.gap ν a)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ¬ Incognita.StochasticBandits.IsAlphaConsistent γ
      (Learning.Algorithm.uniform : Learning.Algorithm Unit α ℝ) E := by
  sorry
