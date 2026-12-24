/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import LeanMachineLearning.SequentialLearning.Algorithms.Uniform

/-! # P007, `lem:constant`(ii): counts and regret of the uniform learner

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:constant`(ii)] For every instance `ν` and every `T ≥ 1`, the uniform
learner `π^u` has `E[N_a(T)] = T / K` for every arm `a`, and `R_T(π^u, ν) = (T / K) ∑_a Δ_a`.

Differences of form with the paper:
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = Fintype.card α ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* `π^u` is LML's `Algorithm.uniform` (at every round the arm is drawn from the uniform law on `α`,
  whatever the history).
* The instance `ν` is a Markov kernel whose laws have finite means (`hν1`: Definition
  `def:instance`, `ν_a ∈ 𝒫_1`).
* `E` is the integral under LML's run `trajMeasure π (Environment.bandit ν)`; `N_a(T)` is
  `pullCount IT.action a T` (rounds `0, …, T - 1`), and `R_T` is the integral of the pseudo-regret
  `regret ν IT.action T` (Definition `def:regret`); `Δ_a` is LML's `gap ν a`. -/
theorem Incognita.Statements.P007.uniform_pullCount_regret {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) {T : ℕ} (hT : 1 ≤ T) :
    (∀ a, ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
        ∂(Learning.trajMeasure (Learning.Algorithm.uniform : Learning.Algorithm Unit α ℝ)
          (Learning.Environment.bandit ν)) = (T : ℝ) / Fintype.card α) ∧
      ∫ ω, Bandits.regret ν Learning.IT.action T ω
        ∂(Learning.trajMeasure (Learning.Algorithm.uniform : Learning.Algorithm Unit α ℝ)
          (Learning.Environment.bandit ν)) =
        (T : ℝ) / Fintype.card α * ∑ a, Bandits.gap ν a := by
  sorry
