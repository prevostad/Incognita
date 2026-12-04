/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `lem:embed`: `T`-round Gaussian policies are limit policies

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:embed`] Let `T ≥ 1`, `μ₀ ∈ ℝ`, `σ > 0`, and for `h ∈ ℝ^K` let
`ν^{T,h} := (𝒩(μ₀ + σ h_k / √T, σ²))_k`. For every `T`-round policy `π` there is a limit policy
`Q_π` such that, for every `h`: (i) the law of `N(T)/T` under `π` and `ν^{T,h}` is the law of
`τ(1)` under `ℓ_h · Q_π`; (ii) `R_T(π, ν^{T,h}) = σ √T r(Q_π, h)`. Consequently, for every
`H ⊆ ℝ^K` and every Borel probability `Π` on `ℝ^K`,
`inf_π sup_{h ∈ H} R_T(π, ν^{T,h}) ≥ σ √T V_K(H)` and
`inf_π ∫ R_T(π, ν^{T,h}) Π(dh) ≥ σ √T B_K(Π)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix), `[DecidableEq α]` (for the limit game), `[MeasurableSpace α]
  [MeasurableSingletonClass α]` (an instance is a `Kernel α ℝ`); `ℝ^K` is `α → ℝ`.
* A `T`-round policy is an LML learner `Algorithm Unit α ℝ` (Definition `def:regret` and its
  modelling in `minimaxRegret`: a learner draws each action from a kernel of the history, which
  describes the policies with an external randomization; only its first `T` rounds matter). The
  instance `ν^{T,h}` is LMLExplore's `gaussianBandit (fun k ↦ μ₀ + σ h_k / √T) σ²`; the
  interaction is LML's `trajMeasure alg (Environment.bandit ν)`, with rounds `0, …, T - 1` (the
  paper's `1, …, T`).
* `N(T)/T` is the vector `(pullCount IT.action k T / T)_k` of LML's pull counts of the first `T`
  rounds; the law of `τ(1)` under `ℓ_h · Q` is the image of `Q.withDensity ℓ_h` by `ω ↦ τ(1)`;
  (i) is the equality of these two measures on `α → ℝ`.
* `R_T(π, ν)` is the expectation of LML's `regret ν IT.action T`, embedded in `[0, ∞]` by
  `ENNReal.ofReal`; `r(Q, h)`, `V_K(H)`, `B_K(Π)` are `LimitGame.risk α Q h`,
  `LimitGame.valueOn α H`, `LimitGame.bayesValue α Π` (Definitions `def:risk`, `def:batched`), in
  `[0, ∞]`; the integral over `Π` is a lower Lebesgue integral.
* The paper builds `Q_π` as the law `Q^{π^♭}` of a batched policy `π^♭` of the strong model with
  the grid `t_i = i/T` (Definition `def:g-pol`, not defined in Lean, `blueprint.md`, Open
  problems). The statement asserts that a limit policy with properties (i) and (ii) exists, which
  is what the consequences and every use of the lemma in the paper need; that it is the law of
  such a batched policy is not stated. -/
theorem Incognita.Statements.P001.embed_gaussian
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (T : ℕ) (hT : 1 ≤ T) (μ₀ σ : ℝ) (hσ : 0 < σ) :
    (∀ alg : Learning.Algorithm Unit α ℝ,
      ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ∀ h : α → ℝ,
          (Learning.trajMeasure alg (Learning.Environment.bandit
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal))).map
              (fun ω k ↦ (Learning.pullCount Learning.IT.action k T ω : ℝ) / T) =
            (Q.withDensity fun ω ↦ ENNReal.ofReal
              (Incognita.StochasticBandits.LimitGame.likelihood α h ω)).map (fun ω ↦ ω.2 1) ∧
          ENNReal.ofReal (∫ ω, Bandits.regret
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                  (σ ^ 2).toNNReal)))) =
            ENNReal.ofReal (σ * Real.sqrt T) * Incognita.StochasticBandits.LimitGame.risk α Q h) ∧
    (∀ H : Set (α → ℝ),
      ENNReal.ofReal (σ * Real.sqrt T) * Incognita.StochasticBandits.LimitGame.valueOn α H ≤
        ⨅ alg : Learning.Algorithm Unit α ℝ, ⨆ h ∈ H,
          ENNReal.ofReal (∫ ω, Bandits.regret
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                  (σ ^ 2).toNNReal))))) ∧
    ∀ prior : MeasureTheory.Measure (α → ℝ), MeasureTheory.IsProbabilityMeasure prior →
      ENNReal.ofReal (σ * Real.sqrt T) * Incognita.StochasticBandits.LimitGame.bayesValue α prior ≤
        ⨅ alg : Learning.Algorithm Unit α ℝ, ∫⁻ h,
          ENNReal.ofReal (∫ ω, Bandits.regret
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                  (σ ^ 2).toNNReal)))) ∂prior := by
  sorry
