/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import Incognita.StochasticBandits.Minimax

/-! # P017, after `thm:upper`: Gaussian rewards and a known horizon

One frozen statement of the paper P017 (`papers/P017-price-of-unknown-horizon`), for the entry SC1
of its `statement-corrections.md`. -/

@[expose] public section

/-- [INC-P017, Theorem `thm:upper`, the paragraph "Known horizon" after it] Let `K ≥ 2` and `σ > 0`.
For every `T ≥ 1` there is a policy, which may depend on `T` and `σ` but not on the means, such that
`R_T(π, ν) ≤ σ V_K √T + ∑_k Δ_k` for all `μ ∈ ℝ^K`, on the instance `ν = (𝒩(μ_k, σ²))_k`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]` (for the
  limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a `Kernel α ℝ`).
* The policy is an LML learner `alg : Algorithm Unit α ℝ`, chosen after `T` and `σ` and before `μ`.
  The paper says how it is obtained ("the same proof, with a minimiser for `V_K` rescaled to the
  horizon `T`"); this is its proof, and the statement only says that the policy exists.
* `V_K` is `LimitGame.value α` (Definition `def:risk`), in `[0, ∞]`.
* The variance `σ²` is `σ ^ 2` as a nonnegative real, `(σ ^ 2).toNNReal`.
* `R_T(π, ν)` is the expectation of LML's `regret` in the rounds `0, …, T - 1` (the paper's
  `1, …, T`) and `Δ_k` is LML's `gap ν k`. The inequality is in `[0, ∞]`, where `V_K` lives, and the
  left-hand side is the `ENNReal.ofReal` of a nonnegative expectation, as in `upper_gaussian`. -/
theorem Incognita.Statements.P017.known_horizon
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {σ : ℝ} (hσ : 0 < σ) {T : ℕ} (hT : 1 ≤ T) :
    ∃ alg : Learning.Algorithm Unit α ℝ, ∀ (μ : α → ℝ) (ν : ProbabilityTheory.Kernel α ℝ)
      [ProbabilityTheory.IsMarkovKernel ν],
      (∀ k, ν k = ProbabilityTheory.gaussianReal (μ k) (σ ^ 2).toNNReal) →
        ENNReal.ofReal (∫ ω, Bandits.regret ν Learning.IT.action T ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) ≤
          ENNReal.ofReal σ * Incognita.StochasticBandits.LimitGame.value α *
              ENNReal.ofReal (Real.sqrt T) +
            ENNReal.ofReal (∑ k, Bandits.gap ν k) := by
  sorry
