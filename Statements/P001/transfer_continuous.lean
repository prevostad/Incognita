/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameVariance

/-! # P001, `thm:u-transfer`(i): the risk with variances is continuous

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Theorem `thm:u-transfer`(i)] Let `π` be a continuous batched policy (Definition
`def:u-batched`). Then `(h, v) ↦ r(π, h; v)` is continuous on `ℝ^K × [0, ∞)^K`.

Differences of form with the paper:

* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y`: `U` uniform on `[0, 1]`,
  independent standard Brownian motions `Y_k ∈ C([0, ∞), ℝ)` independent of `U` (Mathlib has no
  Wiener measure); they are the `U`, `W_1, …, W_K` of Definition `def:u-batched`, whose risk
  depends only on their law. `α` is finite with `[Nontrivial α]` (`K ≥ 2`).
* A batched policy of Definition `def:u-batched` is a `DiscretePolicy α` (the rule of the cell
  `[t_i, t_{i+1}]` reads `U` and `X` stopped at `t_i`); "continuous" is `π.IsPathContinuous`.
  `r(π, h; v)` is `π.riskVar P U Y h v`, in `[0, ∞]` (it is at most `max h - min h`, so finite),
  and continuity is for the topology of `[0, ∞]`, which on finite values is that of `ℝ`.
* `ℝ^K × [0, ∞)^K` is `Set.univ ×ˢ {v | ∀ k, 0 ≤ v k}` in `(α → ℝ) × (α → ℝ)`.
* Part (ii) of the theorem, on the discretization of Definition `def:u-disc`, is not part of this
  statement. -/
theorem Incognita.Statements.P001.transfer_continuous
    {α : Type*} [Fintype α] [Nontrivial α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (hπ : π.IsPathContinuous) :
    ContinuousOn (fun p : (α → ℝ) × (α → ℝ) ↦ π.riskVar P U Y p.1 p.2)
      (Set.univ ×ˢ {v | ∀ k, 0 ≤ v k}) := by
  sorry
