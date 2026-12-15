/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:atom`: the largest atom

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:atom`] Let `κ > 1`. For every `Q ∈ 𝓗_κ` and `y ∈ ℝ`, `Q({y}) ≤ q_κ`. For
`y' ≠ y`, the law `q_κ δ_y + (1 - q_κ) δ_{y'}` has kurtosis `κ`.

Differences of form with the paper:
* `𝓗_κ` is `kurtosisLaws κ`, `q_κ` is `kurtLargestAtom κ`, the kurtosis is `kurtosis`.
* Masses are in `ℝ≥0∞`: `Q({y}) ≤ q_κ` is `Q {y} ≤ ENNReal.ofReal q_κ`, and the two-point law is
  `ofReal q_κ • δ_y + ofReal (1 - q_κ) • δ_{y'}`. -/
theorem Incognita.Statements.P005.atom_le {κ : ℝ} (hκ : 1 < κ) :
    (∀ Q ∈ Incognita.StochasticBandits.kurtosisLaws κ, ∀ y : ℝ,
      Q {y} ≤ ENNReal.ofReal (Incognita.StochasticBandits.kurtLargestAtom κ)) ∧
      ∀ y y' : ℝ, y' ≠ y →
        Incognita.StochasticBandits.kurtosis
            (ENNReal.ofReal (Incognita.StochasticBandits.kurtLargestAtom κ) •
                MeasureTheory.Measure.dirac y +
              ENNReal.ofReal (1 - Incognita.StochasticBandits.kurtLargestAtom κ) •
                MeasureTheory.Measure.dirac y') = κ := by
  sorry
