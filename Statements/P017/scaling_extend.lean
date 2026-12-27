/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame

/-! # P017, `lem:scaling`(ii): every limit policy extends to the half-line -/

@[expose] public section

/-- [INC-P017, Lemma `lem:scaling`(ii)] For every `Q ∈ 𝒲` and `L > 0` there is `Q' ∈ 𝒲_∞` with
`Q'^{[L]} = Q`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the paper's convention) and
  `[DecidableEq α]`.
* `𝒲` is `LimitGame.IsLimitPolicy α` and `𝒲_∞` is `LimitGame.IsHalfLinePolicy α` (Definition
  `def:limit`); `Q'^{[L]}` is `rescaleHalfLine α L Q'` (Definition `def:rescaled`), and the identity
  is an equality of measures. -/
theorem Incognita.Statements.P017.scaling_extend
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) {L : NNReal} (hL : 0 < L) :
    ∃ Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α),
      Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q' ∧
      Incognita.StochasticBandits.LimitGame.rescaleHalfLine α L Q' = Q := by
  sorry
