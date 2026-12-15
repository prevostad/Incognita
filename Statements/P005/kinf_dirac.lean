/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `prop:kinfty`(iii): `𝒦` at a Dirac mass is the value at infinity

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:kinfty`(iii)] Let `κ > 1`. For every `y ∈ ℝ` and every `μ ∈ ℝ`,
`𝒦(δ_y, μ) = 𝒦_∞(κ)`.

Differences of form with the paper: `𝒦(δ_y, μ)` is LMLExplore's
`dInf (kurtosisLaws κ) (Measure.dirac y) μ` (in `ℝ≥0∞`), and the real `𝒦_∞(κ)` (`kurtKinfInfty κ`)
enters through `ENNReal.ofReal`. -/
theorem Incognita.Statements.P005.kinf_dirac {κ : ℝ} (hκ : 1 < κ) (y μ : ℝ) :
    LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
        (MeasureTheory.Measure.dirac y) μ =
      ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ) := by
  sorry
