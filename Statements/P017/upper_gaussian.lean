/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.FollowTheGame
public import Incognita.StochasticBandits.Minimax

/-! # P017, `thm:upper`: the regret of `Follow-the-game` for Gaussian rewards -/

@[expose] public section

/-- [INC-P017, Theorem `thm:upper`] Let `K ≥ 2` and `σ > 0`, and let `Q ∈ 𝒲_∞` attain the minimum
that defines `W_K`. For all `μ ∈ ℝ^K` and every `n ≥ 1`, the anytime policy `Follow-the-game` for
`(Q, σ)` satisfies `R_n(π, ν) ≤ σ W_K √(n - 1) + ∑_k Δ_k` on the instance `ν = (𝒩(μ_k, σ²))_k`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[LinearOrder α]` (the order
  of `[K]`, which decides between the arms that are requested at the same time; the equality of
  arms is decided by it), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a
  `Kernel α ℝ`).
* The policy is `LimitGame.followTheGame Q σ` (Definition `def:policy`), one LML learner chosen
  before `n` and `μ`. The conditional laws of its definition are Mathlib's `condDistrib`, one
  version fixed once and for all. `[IsProbabilityMeasure Q]` is needed to write the policy; it is a
  part of `IsHalfLinePolicy`.
* "`Q` attains the minimum" is the equality of the supremum of its normalised risks with
  `LimitGame.anytimeValue α`, as in the frozen statement `value_attained`.
* The variance `σ²` is `σ ^ 2` as a nonnegative real, `(σ ^ 2).toNNReal`.
* `R_n(π, ν)` is the expectation of LML's `regret` in the rounds `0, …, n - 1` (the paper's
  `1, …, n`) and `Δ_k` is LML's `gap ν k`. The inequality is in `[0, ∞]`, where `W_K` lives, and the
  left-hand side is the `ENNReal.ofReal` of a nonnegative expectation. -/
theorem Incognita.Statements.P017.upper_gaussian
    {α : Type*} [Fintype α] [Nontrivial α] [LinearOrder α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α)}
    [MeasureTheory.IsProbabilityMeasure Q]
    (hQ : Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q)
    (hmin : ⨆ (t : NNReal) (_ : 0 < t), ⨆ h : α → ℝ,
        Incognita.StochasticBandits.LimitGame.riskAt Q h t / ENNReal.ofReal (Real.sqrt t) =
      Incognita.StochasticBandits.LimitGame.anytimeValue α)
    {σ : ℝ} (hσ : 0 < σ) (μ : α → ℝ) (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ∀ k, ν k = ProbabilityTheory.gaussianReal (μ k) (σ ^ 2).toNNReal)
    {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (∫ ω, Bandits.regret ν Learning.IT.action n ω
        ∂(Learning.trajMeasure (Incognita.StochasticBandits.LimitGame.followTheGame Q σ)
          (Learning.Environment.bandit ν))) ≤
      ENNReal.ofReal σ * Incognita.StochasticBandits.LimitGame.anytimeValue α *
          ENNReal.ofReal (Real.sqrt ((n : ℝ) - 1)) +
        ENNReal.ofReal (∑ k, Bandits.gap ν k) := by
  sorry
