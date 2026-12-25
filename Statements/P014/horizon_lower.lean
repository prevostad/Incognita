/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses

/-! # P014, `thm:horizon`(i): the lower bound for a learner that sees a horizon

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:horizon`(i)] Let `X ≥ 1` and `Y ≥ 1`. For every learner `Π` for imposed
grids that sees up to the power `Y` and is consistent at the batch ends of every grid of `𝒢°_X`,
every `ν ∈ 𝒫` and every sub-optimal arm `a` of `ν`, `ϱ°_{ν,a}(Π, X) ≥ max(1, X² / Y)`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The class and the factor are written as in
`Incognita.Statements.P014.units_lower`. "Sees up to the power `Y`" is `SeesUpToPower Y π`, which
contains that each `π^g` is batched on `g`, a part of "learner for imposed grids". -/
theorem Incognita.Statements.P014.horizon_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : SeesUpToPower Y π)
    (hc : ∀ g ∈ groupedGridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) :
    ENNReal.ofReal (max 1 (X ^ 2 / Y)) ≤ groupPriceFactor π ν a X := by
  sorry
