/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency
public import Incognita.TransferBandits.Examples
public import Incognita.TransferBandits.UnitStacks

/-! # P003, prop:stopped-games (c) on the stacks with values in `[0,1]`

[INC-P003, Proposition (prop:stopped-games), item (c)], on the paper's source space `Ω'`, whose
stacks have values in `[0,1]` (statement correction SC4). Let `K ≥ 3` and `b_k = 1{X'_{k,1} > 1/2}`
for `k = 1, 2, 3`. The cyclic map `N^cyc : Ω' → ℕ^K` (`e₁ + e₂` on `{b₁ = 1, b₂ = 0}`, `e₂ + e₃` on
`{b₂ = 1, b₃ = 0}`, `e₃ + e₁` on `{b₃ = 1, b₁ = 0}`, `e₁ + e₂ + e₃` elsewhere) is a size rule with
`|N^cyc| ≤ 3`. There is no prior game, over any number `T'` of rounds, with a stopping time
`τ : Ω' → {0, …, T'}` whose stopped counts have, for every `ν' ∈ 𝒫^K`, the same law under `P'_{ν'}`
as `N^cyc`. The frozen statement `cyclicSize_not_stoppedCounts` excludes only the stopping times
defined on the real stacks.

Differences of form with the paper: `Ω'` is the subset `unitSourceSpace α` of `SourceSpace α`, with
the law `unitSourceMeasure ν'`, and `N^cyc` is the restriction to it of `cyclicSize a₁ a₂ a₃`; the
paper's arms `1, 2, 3` are three distinct arms `a₁, a₂, a₃` of a finite type `α` with
`3 ≤ Fintype.card α`; `X'_{k,1}` is the value of index `0` of the stack of `k`; `|n| = ∑_k n_k`; the
law of a size map is its image measure, and `𝒫^K` is `unitBandits α`; the strategy is a
`PriorStrategy α`, whose maps are defined on histories with real values (a map on the histories with
values in `[0,1]` extends to them, and only its values there are read on `Ω'`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

namespace Incognita.Statements.P003

/-- [INC-P003, Proposition `prop:stopped-games`(c)] On the stacks with values in `[0,1]`, the cyclic
map is a size rule with total at most `3`, and no stopped prior game has its law under every source
instance. -/
theorem cyclicSize_not_unitStoppedCounts {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 3 ≤ Fintype.card α) {a₁ a₂ a₃ : α}
    (h₁₂ : a₁ ≠ a₂) (h₂₃ : a₂ ≠ a₃) (h₁₃ : a₁ ≠ a₃) :
    IsUnitSizeRule (fun ω : unitSourceSpace α ↦ cyclicSize a₁ a₂ a₃ ω) ∧
      (∀ ω : unitSourceSpace α, ∑ a, cyclicSize a₁ a₂ a₃ ω a ≤ 3) ∧
      ¬ ∃ (T' : ℕ) (g : PriorStrategy α) (τ : unitSourceSpace α → ℕ), g.IsUnitStoppingTime T' τ ∧
        ∀ ν' ∈ unitBandits α, (unitSourceMeasure ν').map (g.unitStoppedCounts τ) =
          (unitSourceMeasure ν').map (fun ω : unitSourceSpace α ↦ cyclicSize a₁ a₂ a₃ ω) := by
  sorry

end Incognita.Statements.P003
