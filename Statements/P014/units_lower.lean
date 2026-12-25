/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses

/-! # P014, `thm:units`: a number of known ends is worth nothing

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:units`, lower bound] Let `X ≥ 1` and `k ≥ 0`. For every `Π ∈ 𝓜_k`
consistent at the batch ends of every grid of `𝒢°_X`, every `ν ∈ 𝒫` and every sub-optimal arm `a` of
`ν`, `ϱ°_{ν,a}(Π, X) ≥ X²`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The models are written as in
`Incognita.Statements.P014.price_lower`. The class `𝒢°_X` of the grids with groups of short batches
is `groupedGridClass (Fintype.card α) X`, and the factor `ϱ°_{ν,a}(Π, X)` is
`groupPriceFactor π ν a X`, in `[0, ∞]`. -/
theorem Incognita.Statements.P014.units_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) (k : ℕ)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ groupedGridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) :
    ENNReal.ofReal (X ^ 2) ≤ groupPriceFactor π ν a X := by
  sorry
