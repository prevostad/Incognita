/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses

/-! # P014, after `thm:horizon`: the lower bound on the grids with long batches

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`), for the entry SC2 of its
`statement-corrections.md`; its docstring gives the statement in words and every difference of form
with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:horizon`, the paragraph "Interpretation" after it] Let `X ≥ 1` and
`Y ≥ 1`. For every learner `Π` for imposed grids that sees up to the power `Y` and is consistent at
the batch ends of every grid of `𝒢_X`, every `ν ∈ 𝒫` and every sub-optimal arm `a` of `ν`,
`ϱ_{ν,a}(Π, X) ≥ max(1, X² / Y)`: "the lower bound already holds on the grids of `𝒢_X`, where all
the batches are long".

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. This is `Incognita.Statements.P014.horizon_lower`
with the class `𝒢_X`, `gridClass (Fintype.card α) X`, in the place of the larger class `𝒢°_X`, both
in the supremum and in the consistency.
* The learner is asked to be consistent on the grids of `𝒢_X` only, a weaker hypothesis than in (i).
* The factor is `ϱ_{ν,a}(Π, X)`, `priceFactor π ν a X`, whose benchmark is `log t_{ℓ+2}`: on a grid
  of `𝒢_X` it is equal to the benchmark `log r_{k(ℓ)+2}` of `ϱ°_{ν,a}(Π, X)` for every large `ℓ`
  (`Incognita.BatchedBandits.eventually_longEnd_groupIndex_add_two`). -/
theorem Incognita.Statements.P014.horizon_lower_long_batches {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : SeesUpToPower Y π)
    (hc : ∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) :
    ENNReal.ofReal (max 1 (X ^ 2 / Y)) ≤ priceFactor π ν a X := by
  sorry
