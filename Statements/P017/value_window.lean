/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame

/-! # P017, `prop:value`(ii): the value of a window, from the known horizon to the anytime game -/

@[expose] public section

/-- [INC-P017, Proposition `prop:value`(ii)] For every `K ≥ 2`, `W_K^1 = V_K`, the function
`η ↦ W_K^η` is nonincreasing on `(0, 1]`, and `lim_{η → 0} W_K^η = W_K`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* `W_K^η`, `V_K` and `W_K` are `LimitGame.windowValue α η`, `LimitGame.value α` and
  `LimitGame.anytimeValue α` (Definitions `def:risk` and `def:anytime`), in `[0, ∞]`. The limit is
  from the right, in the topology of `[0, ∞]`. -/
theorem Incognita.Statements.P017.value_window
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.windowValue α 1 =
        Incognita.StochasticBandits.LimitGame.value α ∧
      AntitoneOn (Incognita.StochasticBandits.LimitGame.windowValue α) (Set.Ioc 0 1) ∧
      Filter.Tendsto (Incognita.StochasticBandits.LimitGame.windowValue α)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Incognita.StochasticBandits.LimitGame.anytimeValue α)) := by
  sorry
