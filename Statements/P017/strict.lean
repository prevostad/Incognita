/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame

/-! # P017, `thm:strict`: the anytime value is larger than the value for a known horizon -/

@[expose] public section

/-- [INC-P017, Theorem `thm:strict`; Theorem `thm:main`(iii), first claim] For every `K ≥ 2`,
`W_K > V_K`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* `V_K` is `LimitGame.value α` (Definition `def:risk`) and `W_K` is `LimitGame.anytimeValue α`
  (Definition `def:anytime`), in `[0, ∞]`. Both are finite by Proposition `prop:value`(iii), so this
  is a strict inequality between real numbers. -/
theorem Incognita.Statements.P017.strict
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.value α <
      Incognita.StochasticBandits.LimitGame.anytimeValue α := by
  sorry
