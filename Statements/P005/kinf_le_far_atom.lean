/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:mixture`: mixing with a far atom

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:mixture`] Let `κ > 1`, `P` a law with `∫ x⁴ dP < ∞` and `μ ∈ ℝ`. Then
`𝒦(P, μ) ≤ 𝒦_∞(κ)`.

Differences of form with the paper:
* A law is a probability measure `P` on `ℝ`; `∫ x⁴ dP < ∞` is `Integrable (fun x ↦ x ^ 4) P`, as
  in `kurtosisLaws`.
* `𝒦(P, μ)` is LMLExplore's `dInf (kurtosisLaws κ) P μ` (in `ℝ≥0∞`), and the real `𝒦_∞(κ)`
  (`kurtKinfInfty κ`) enters through `ENNReal.ofReal`.
* The same claim as `prop:kinfty`(ii) (`Incognita.Statements.P005.kinf_le_kinfInfty`). -/
theorem Incognita.Statements.P005.kinf_le_far_atom {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
    (hP : MeasureTheory.Integrable (fun x ↦ x ^ 4) P) (μ : ℝ) :
    LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ ≤
      ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ) := by
  sorry
