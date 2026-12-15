/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `prop:kinfty`(ii): the value at infinity bounds `𝒦`

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:kinfty`(ii)] Let `κ > 1`. For every law `P` with
`∫ x⁴ dP < ∞` and every `μ ∈ ℝ`, `𝒦(P, μ) ≤ 𝒦_∞(κ)`.

Differences of form with the paper:
* A law is a probability measure `P` on `ℝ`; `∫ x⁴ dP < ∞` is `Integrable (fun x ↦ x ^ 4) P`, as
  in `kurtosisLaws`.
* `𝒦(P, μ)` is LMLExplore's `dInf (kurtosisLaws κ) P μ` (in `ℝ≥0∞`), and the real `𝒦_∞(κ)`
  (`kurtKinfInfty κ`) enters through `ENNReal.ofReal`. -/
theorem Incognita.Statements.P005.kinf_le_kinfInfty {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
    (hP : MeasureTheory.Integrable (fun x ↦ x ^ 4) P) (μ : ℝ) :
    LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ ≤
      ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ) := by
  sorry
