/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import LeanMachineLearning.SequentialLearning.Algorithms.RandomSampling.Basic

/-! # P007, `lem:constant`(i): counts and regret of the learner that always pulls `b`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:constant`(i)] For every instance `ν` and every `T ≥ 1`, the learner
`Cons^b` that always pulls `b` has `E[N_b(T)] = T` and `R_T(Cons^b, ν) = Δ_b T`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`; `Finite` since the statement involves no sum over the arms), `[DecidableEq α]`
  and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `Cons^b` is LML's `Algorithm.const (Measure.dirac b)` (`p_t(h, ·) = δ_b`).
* The instance `ν` is a Markov kernel whose laws have finite means (`hν1`: Definition
  `def:instance`, `ν_a ∈ 𝒫_1`).
* `E` is the integral under LML's run `trajMeasure π (Environment.bandit ν)`; `N_b(T)` is
  `pullCount IT.action b T` (rounds `0, …, T - 1`), and `R_T` is the integral of the pseudo-regret
  `regret ν IT.action T` (Definition `def:regret`); `Δ_b` is LML's `gap ν b`. -/
theorem Incognita.Statements.P007.const_pullCount_regret {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) (b : α) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (Learning.pullCount Learning.IT.action b T ω : ℝ)
        ∂(Learning.trajMeasure (Learning.Algorithm.const (MeasureTheory.Measure.dirac b))
          (Learning.Environment.bandit ν)) = T ∧
      ∫ ω, Bandits.regret ν Learning.IT.action T ω
        ∂(Learning.trajMeasure (Learning.Algorithm.const (MeasureTheory.Measure.dirac b))
          (Learning.Environment.bandit ν)) = Bandits.gap ν b * T := by
  sorry
