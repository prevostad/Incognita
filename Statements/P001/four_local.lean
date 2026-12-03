/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # P001, `prop:four`(b): the value is the local value

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:four`(b), `V_K = V_K^loc`] For every `K ≥ 2`,
`V_K = V_K^loc = sup_{M > 0} V_K([-M, M]^K)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, any enumeration) and
  `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* `V_K` is `LimitGame.value α` and `V_K^loc` is `LimitGame.localValue α` (Definitions `def:risk`
  and `def:batched`), in `[0, ∞]`. Since `V_K([-M, M]^K)` is nondecreasing in `M`, the supremum
  is the paper's limit `lim_{M → ∞}`.
* The parts of (b) about the batched value `V^♭(H)` (`V^♭(H) = V_K(H)` for compact `H`, and
  `V_K = lim_M V^♭([-M, M]^K)`) are not part of this statement: batched policies are not defined
  in Lean yet (`blueprint.md`, Open problems). -/
theorem Incognita.Statements.P001.four_local
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.value α =
      Incognita.StochasticBandits.LimitGame.localValue α := by
  sorry
