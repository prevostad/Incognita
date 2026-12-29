/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Incognita.StochasticBandits.PosteriorStates

/-! # P017, `lem:invariant`(i): invariant policies suffice -/

@[expose] public section

/-- [INC-P017, Lemma `lem:invariant`(i)] Let `V ≥ 0`, and let `Q ∈ 𝒲` satisfy `r_u(Q, h) ≤ V √u` for
all `u ∈ (0, 1]` and `h ∈ ℝ^K`. Then there is `Q̄ ∈ 𝒲^inv` with the same property.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* `𝒲` is `LimitGame.IsLimitPolicy α` (Definition `def:limit`), `𝒲^inv` is
  `LimitGame.IsInvariantPolicy α` (Definition `def:invariant`), and `r_u(Q, h)` is
  `LimitGame.riskAt Q h u` (Definition `def:risk`), in `[0, ∞]`; so `V : ℝ≥0`. -/
theorem Incognita.Statements.P017.invariant_policy
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {V : NNReal}
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q)
    (hV : ∀ u : unitInterval, 0 < u → ∀ h : α → ℝ,
      Incognita.StochasticBandits.LimitGame.riskAt Q h u ≤ V * ENNReal.ofReal (Real.sqrt (u : ℝ))) :
    ∃ Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsInvariantPolicy α Q' ∧
      ∀ u : unitInterval, 0 < u → ∀ h : α → ℝ,
        Incognita.StochasticBandits.LimitGame.riskAt Q' h u ≤
          V * ENNReal.ofReal (Real.sqrt (u : ℝ)) := by
  sorry
