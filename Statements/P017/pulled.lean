/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame

/-! # P017, `lem:pulled`: every arm is pulled -/

@[expose] public section

/-- [INC-P017, Lemma `lem:pulled`] Let `V ≥ 0` and let `Q ∈ 𝒲` satisfy `r_u(Q, h) ≤ V √u` for all `u
∈ (0, 1]` and `h ∈ ℝ^K`. Then `Q(τ_k(u) = 0) = 0` for every arm `k` and every `u ∈ (0, 1]`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* `Q ∈ 𝒲` is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`) and `r_u(Q, h)` is
  `LimitGame.riskAt Q h u` (Definition `def:risk`), in `[0, ∞]`; so `V : ℝ≥0`. -/
theorem Incognita.Statements.P017.pulled
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {V : NNReal}
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q)
    (hV : ∀ u : unitInterval, 0 < u → ∀ h : α → ℝ,
      Incognita.StochasticBandits.LimitGame.riskAt Q h u ≤ V * ENNReal.ofReal (Real.sqrt (u : ℝ)))
    (k : α) {u : unitInterval} (hu : 0 < u) :
    Q {ω | ω.2 u k = 0} = 0 := by
  sorry
