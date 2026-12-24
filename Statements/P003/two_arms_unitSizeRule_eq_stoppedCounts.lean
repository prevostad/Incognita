/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitStacks

/-! # P003, prop:stopped-games (b) on the stacks with values in `[0,1]`

[INC-P003, Proposition (prop:stopped-games), item (b)], on the paper's source space `Ω'`, whose
stacks have values in `[0,1]` (statement correction SC2). Let `K = 2` and let `N'` be a size rule on
`Ω'` with `T' := sup_{Ω'} |N'| < ∞`. There are a prior game over `T'` rounds and a stopping time `τ`
of it whose stopped counts equal `N'` at every point of `Ω'`. The frozen statement
`two_arms_sizeRule_eq_stoppedCounts` says it for the size rules on the real stacks.

Differences of form with the paper: `Ω'` is the subset `unitSourceSpace α` of `SourceSpace α`; arms
are a finite type `α` with `Fintype.card α = 2`; `|n| = ∑_k n_k`; the boundedness `sup |N'| < ∞` is
`∃ M, ∀ ω, ∑_k N' ω k ≤ M`, and `T'` is the supremum `sSup (Set.range fun ω ↦ ∑_k N' ω k)` in `ℕ`;
the prior game is a `PriorStrategy α`, whose maps are defined on histories with real values (only
their values on the histories with values in `[0,1]` are read on `Ω'`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

namespace Incognita.Statements.P003

/-- [INC-P003, Proposition `prop:stopped-games`(b)] With two arms, every bounded size rule on the
stacks with values in `[0,1]` is, at every point, the stopped counts of a prior game over `sup |N'|`
rounds. -/
theorem two_arms_unitSizeRule_eq_stoppedCounts {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : Fintype.card α = 2)
    {N : unitSourceSpace α → α → ℕ} (hN : IsUnitSizeRule N)
    (hbdd : ∃ M : ℕ, ∀ ω, ∑ a, N ω a ≤ M) :
    ∃ (g : PriorStrategy α) (τ : unitSourceSpace α → ℕ),
      g.IsUnitStoppingTime (sSup (Set.range fun ω ↦ ∑ a, N ω a)) τ ∧
        ∀ ω, g.unitStoppedCounts τ ω = N ω := by
  sorry

end Incognita.Statements.P003
