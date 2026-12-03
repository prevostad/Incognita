/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # P001, `prop:four`(c): translated sets of instances

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:four`(c), translations] For every `K ≥ 2`, every compact `H ⊆ ℝ^K`
and every `c ∈ ℝ`, `V_K(H + c𝟙) = V_K(H)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, any enumeration) and
  `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* `V_K(H)` is `LimitGame.valueOn α H` (Definition `def:batched`), in `[0, ∞]`; `H + c𝟙` is the
  image of `H` by `h ↦ h + (fun _ ↦ c)`.
* The paper defines `V_K(H)` for a compact `H` (Definition `def:batched`), hypothesis `hH`; its
  proof of (c) works for every nonempty `H`. -/
theorem Incognita.Statements.P001.four_translate
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {H : Set (α → ℝ)} (hH : IsCompact H) (c : ℝ) :
    Incognita.StochasticBandits.LimitGame.valueOn α ((fun h ↦ h + fun _ ↦ c) '' H) =
      Incognita.StochasticBandits.LimitGame.valueOn α H := by
  sorry
