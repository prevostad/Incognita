/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:G`(a): the moments of a law of the normalised class

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:G`(a)] Let `κ > 1`. Every `Q ∈ 𝒢` has
`v₂ := ∫ y² dQ ∈ [κ - √(κ² - κ), κ + √(κ² - κ)]`, `∫ y⁴ dQ ≤ 2 κ v₂ - κ < 4 κ²` and
`kurt(Q) ≤ κ`; so `𝒢 ⊆ 𝓗_κ`, and every law of `𝒢` has mean `0`.

Differences of form with the paper:
* `𝒢` is `normalisedKurtosisLaws κ`, `𝓗_κ` is `kurtosisLaws κ`, `kurt` is `kurtosis`.
* The moments are Bochner integrals; `y⁴`, hence `y²` and `y`, are `Q`-integrable for `Q ∈ 𝒢`, so
  they are the paper's integrals. The chain `∫ y⁴ ≤ 2 κ v₂ - κ < 4 κ²` is split in two. -/
theorem Incognita.Statements.P005.normalised_moments {κ : ℝ} (hκ : 1 < κ) :
    Incognita.StochasticBandits.normalisedKurtosisLaws κ ⊆
        Incognita.StochasticBandits.kurtosisLaws κ ∧
      ∀ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
        κ - √(κ ^ 2 - κ) ≤ ∫ y, y ^ 2 ∂Q ∧ ∫ y, y ^ 2 ∂Q ≤ κ + √(κ ^ 2 - κ) ∧
          ∫ y, y ^ 4 ∂Q ≤ 2 * κ * ∫ y, y ^ 2 ∂Q - κ ∧
          2 * κ * ∫ y, y ^ 2 ∂Q - κ < 4 * κ ^ 2 ∧
          Incognita.StochasticBandits.kurtosis Q ≤ κ ∧ ∫ y, y ∂Q = 0 := by
  sorry
