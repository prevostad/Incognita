/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrong
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P001, `lem:g-step`: discrete policies are dense

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-step`] For every limit policy `Q ∈ 𝒲` there are discrete policies
`π_n` with grids `(i/n)_{i ≤ n}` such that `Q^{π_n} → Q` weakly. In particular `𝒲` is the weak
closure of `{Q^π : π ∈ 𝒟}`.

Differences of form with the paper:

* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y`: `U` uniform on `[0, 1]`,
  independent standard Brownian motions `Y_k ∈ C([0, ∞), ℝ)` independent of `U` (Mathlib has no
  Wiener measure). The law of `(U, Y)` is `ℙ_0`, that of `(U, drift α h Y)` is `ℙ_h`, and every
  quantity below depends only on these laws. `α` is finite with `[Nontrivial α]` (`K ≥ 2`).
* A discrete policy is a `DiscretePolicy α` (the rule of cell `i` reads `U` and `X` stopped at
  `t_i`: the paper's policies); `π.run u y`, `π.law P U Y`, `π.risk P U Y h` are `(X, τ)`, `Q^π`
  and `r(π, h)` (in `[0, ∞]`).
* The sequence is indexed from `0`: `π n` has the uniform grid with `n + 1` cells
  (`TimeGrid.uniform (n + 1)`), the paper's `π_{n+1}`.
* `Q^{π_n} → Q` weakly is the convergence of `∫ φ dQ^{π_n}` to `∫ φ dQ` for every bounded
  continuous `φ` on `Ω` (the `Q^{π_n}` are `Measure`s, images of `P`,
  `DiscretePolicy.law_apply`). The weak closure is the closure in Mathlib's
  `ProbabilityMeasure (Omega α)`, whose topology is the weak convergence; `𝒲` is the set of its
  elements that are limit policies. -/
theorem Incognita.Statements.P001.discrete_dense
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) :
    (∃ π : ℕ → Incognita.StochasticBandits.LimitGame.DiscretePolicy α,
      (∀ n, (π n).grid =
        Incognita.StochasticBandits.LimitGame.TimeGrid.uniform (n + 1) n.succ_pos) ∧
      ∀ φ : BoundedContinuousFunction (Incognita.StochasticBandits.LimitGame.Omega α) ℝ,
        Filter.Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P U Y) Filter.atTop
          (nhds (∫ ω, φ ω ∂Q))) ∧
    {Q' : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α) |
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q' : MeasureTheory.Measure _)} =
      closure {Q' : MeasureTheory.ProbabilityMeasure
          (Incognita.StochasticBandits.LimitGame.Omega α) |
        ∃ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α,
          (Q' : MeasureTheory.Measure _) = π.law P U Y} := by
  sorry
