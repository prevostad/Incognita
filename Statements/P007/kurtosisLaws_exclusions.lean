/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Models

/-! # P007, `lem:kurt`(iv): exclusions for the kurtosis model `𝓗_κ`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kurt`(iv)] Let `κ > 1`. Then `δ_x ∉ 𝓗_κ` for every `x ∈ ℝ`, and
`Ber(p) ∉ 𝓗_κ` when `0 < p < 1` and `p (1 - p) < 1 / (κ + 3)`.

Differences of form with the paper:
* `𝓗_κ` is `Incognita.StochasticBandits.kurtosisLaws κ` (Definition `def:models`).
* `Ber(p)` is Mathlib's `bernoulliMeasure (1 : ℝ) 0 p` for `p : unitInterval`. -/
theorem Incognita.Statements.P007.kurtosisLaws_exclusions {κ : ℝ} (hκ : 1 < κ) :
    (∀ x : ℝ, MeasureTheory.Measure.dirac x ∉ Incognita.StochasticBandits.kurtosisLaws κ) ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 →
        (p : ℝ) * (1 - (p : ℝ)) < 1 / (κ + 3) →
        ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p ∉
          Incognita.StochasticBandits.kurtosisLaws κ := by
  sorry
