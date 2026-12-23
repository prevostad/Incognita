/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `lem:hoeffding-stack`: Hoeffding's inequality at a random count

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:hoeffding-stack`] Let `θ ∈ Θ_B`, let a learner interact with `θ`, and let
`b` be an arm, `t ≥ 1`, `n_0 > 0` and `w > 0`. Then
`P_θ(N_b(t) ≥ n_0, |m̂_b(t) - m_b(θ)| ≥ w) ≤ (2 + 1/w²) e^{-2 w² n_0}`.

Differences of form with the paper: the learner is any LML algorithm, `P_θ` is
`trajMeasure alg (Environment.bandit θ)`, and the probability is the real number `Measure.real`
(conventions of `Incognita.Statements.P012.one_batch_ahead`; `Θ_B` is `bernoulliClass α`). The
empirical mean `m̂_b(t)` (Definition `def:empmean`) is LML's `empMean`, the sum of the rewards of
`b` in the paper's rounds `1, …, t` over `N_b(t)`; it is only used where `N_b(t) ≥ n_0 > 0`. The
paper's `ω` is `w`, and `n_0` is a real number. -/
theorem Incognita.Statements.P012.empMean_deviation {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (alg : Learning.Algorithm Unit α ℝ) (θ : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Incognita.BatchedBandits.bernoulliClass α)
    (b : α) {t : ℕ} (ht : 1 ≤ t) {n₀ w : ℝ} (hn₀ : 0 < n₀) (hw : 0 < w) :
    (Learning.trajMeasure alg (Learning.Environment.bandit θ)).real
        {τ | n₀ ≤ (Learning.pullCount Learning.IT.action b t τ : ℝ) ∧
          w ≤ |Learning.empMean Learning.IT.action Learning.IT.feedback b t τ -
            Incognita.BatchedBandits.meanVec θ b|} ≤
      (2 + 1 / w ^ 2) * Real.exp (-2 * w ^ 2 * n₀) := by
  sorry
