/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame

/-! # P017, `prop:selfsimilar`: the anytime value without a supremum over the times -/

@[expose] public section

/-- [INC-P017, Proposition `prop:selfsimilar`, "Moreover"] Let `K ≥ 2`. Then
`W_K = min_Q sup_{h ∈ ℝ^K} r_1(Q, h)`, where the minimum is over the `Q ∈ 𝒲_∞` that satisfy (i): for
every `t > 0`, the law of `(t^{-1/2} X(ts), t⁻¹ τ(ts))_{s ≥ 0}` under `Q` is `Q`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`; `ℝ^K` is
  `α → ℝ`.
* `𝒲_∞` is `LimitGame.IsHalfLinePolicy α` (Definition `def:limit`), (i) is `selfScale α t Q = Q` for
  every `t > 0`, `r_1(Q, h)` is `LimitGame.riskAt Q h 1` (Definition `def:risk`) and `W_K` is
  `LimitGame.anytimeValue α`, in `[0, ∞]`.
* "`W_K` is the minimum" is `IsLeast`: `W_K` is one of the values `sup_h r_1(Q, h)`, so the minimum
  is attained, and it is at most each of them. -/
theorem Incognita.Statements.P017.selfsimilar_value
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    IsLeast
      ((fun Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α) ↦
          ⨆ h : α → ℝ, Incognita.StochasticBandits.LimitGame.riskAt Q h 1) ''
        {Q | Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q ∧
          ∀ t : NNReal, 0 < t → Incognita.StochasticBandits.LimitGame.selfScale α t Q = Q})
      (Incognita.StochasticBandits.LimitGame.anytimeValue α) := by
  sorry
