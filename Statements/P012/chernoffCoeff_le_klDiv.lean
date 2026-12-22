/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:chernoff`(ii): a Chernoff coefficient is at most the divergence

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:chernoff`(ii)] Let `P, Q ∈ 𝓜` (laws on `[0, 1]`) and `s ∈ [0, 1]`. Then
`Ch_s(P, Q) ≤ KL(P, Q)`.

Differences of form with the paper: `𝓜` is `unitLaws`, `Ch_s(P, Q)` is `chernoffCoeff s P Q` and
`KL` is Mathlib's `klDiv`, both in `ℝ≥0∞`. -/
theorem Incognita.Statements.P012.chernoffCoeff_le_klDiv {P Q : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) (hQ : Q ∈ Incognita.BatchedBandits.unitLaws)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Incognita.BatchedBandits.chernoffCoeff s P Q ≤ InformationTheory.klDiv P Q := by
  sorry
