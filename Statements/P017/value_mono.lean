/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame

/-! # P017, `prop:value`(iv): the anytime value is nondecreasing in the number of arms -/

@[expose] public section

/-- [INC-P017, Proposition `prop:value`(iv)] For every `K ≥ 2`, `W_K ≤ W_{K+1}`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`; the
  `K + 1` arms are `Option α` (the arms of `α` and one more, `none`), as in P001's `four_mono`.
* `W_K` is `LimitGame.anytimeValue α` (Definition `def:anytime`), in `[0, ∞]`. -/
theorem Incognita.Statements.P017.value_mono
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.anytimeValue α ≤
      Incognita.StochasticBandits.LimitGame.anytimeValue (Option α) := by
  sorry
