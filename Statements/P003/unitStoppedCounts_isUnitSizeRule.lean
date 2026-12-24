/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitStacks

/-! # P003, prop:stopped-games (a) on the stacks with values in `[0,1]`

[INC-P003, Proposition (prop:stopped-games), item (a)], on the paper's source space `Ω'`, whose
stacks have values in `[0,1]` (statement correction SC4). The stopped counts of a prior game over
`T'` rounds, with a stopping time `τ : Ω' → {0, …, T'}`, form a size rule on `Ω'`, with `|N'| ≤ T'`.
The frozen statement `stoppedCounts_isSizeRule` says it for the stopping times defined on the real
stacks.

Differences of form with the paper: `Ω'` is the subset `unitSourceSpace α` of `SourceSpace α`; arms
are a finite type `α` with `2 ≤ Fintype.card α` (the paper's `K ≥ 2`); the strategy is a
`PriorStrategy α`, whose maps are defined on histories with real values (only their values on the
histories with values in `[0,1]` are read on `Ω'`); `τ` satisfies
`PriorStrategy.IsUnitStoppingTime g T' τ`, and `|n| = ∑_k n_k`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

namespace Incognita.Statements.P003

/-- [INC-P003, Proposition `prop:stopped-games`(a)] On the stacks with values in `[0,1]`, the
stopped counts of a prior game over `T'` rounds form a size rule whose total is at most `T'`. -/
theorem unitStoppedCounts_isUnitSizeRule {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (g : PriorStrategy α) {T' : ℕ} {τ : unitSourceSpace α → ℕ} (hτ : g.IsUnitStoppingTime T' τ) :
    IsUnitSizeRule (g.unitStoppedCounts τ) ∧ ∀ ω, ∑ a, g.unitStoppedCounts τ ω a ≤ T' := by
  sorry

end Incognita.Statements.P003
