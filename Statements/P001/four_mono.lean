/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # P001, `prop:four`(c): the value is nondecreasing in the number of arms

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:four`(c), monotonicity] For every `K ≥ 2`, `V_K ≤ V_{K+1}`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, any enumeration) and
  `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* `V_K` is `LimitGame.value α` (Definition `def:risk`), in `[0, ∞]`; `K + 1` arms are `Option α`
  (the arms of `α` and one more, `none`). -/
theorem Incognita.Statements.P001.four_mono
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.value α ≤
      Incognita.StochasticBandits.LimitGame.value (Option α) := by
  sorry
