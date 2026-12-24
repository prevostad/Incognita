/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:chernoff`(iii): the Bhattacharyya distance of two different laws is positive

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:chernoff`(iii)] Let `P, Q ∈ 𝓜` (laws on `[0, 1]`). If `P ≠ Q`, then
`Ch_{1/2}(P, Q) > 0`.

Differences of form with the paper: `𝓜` is `unitLaws` and `Ch_{1/2}(P, Q)` is
`chernoffCoeff (1 / 2) P Q`, in `ℝ≥0∞`. The order `s ∈ [0, 1]` of the lemma's preamble does not
occur in this item and is omitted. -/
theorem Incognita.Statements.P012.chernoffCoeff_half_pos {P Q : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) (hQ : Q ∈ Incognita.BatchedBandits.unitLaws)
    (hPQ : P ≠ Q) :
    0 < Incognita.BatchedBandits.chernoffCoeff (1 / 2) P Q := by
  sorry
