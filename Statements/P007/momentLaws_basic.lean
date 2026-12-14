/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Models

/-! # P007, `lem:semi`(iv): finite first moment, witness and exclusion for `𝓛_{ε, B}`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:semi`(iv)] Let `ε > 0` and `B > 0`. Every `Q ∈ 𝓛_{ε, B}` has
`∫ |x| dQ(x) ≤ B^{1/(1 + ε)}`, hence `Q ∈ 𝒫_1`; the law `δ_0` belongs to `𝓛_{ε, B}`, and `δ_x`
does not when `|x|^{1 + ε} > B`.

Differences of form with the paper:
* `𝓛_{ε, B}` is `Incognita.StochasticBandits.momentLaws ε B` (Definition `def:models`), and
  `Q ∈ 𝒫_1` is `IsProbabilityMeasure Q ∧ Integrable id Q`.
* Because `Integrable id Q` is part of the conclusion, the Bochner integral `∫ x, |x| ∂Q` agrees
  with the Lebesgue integral of `|x|`. The unused `P` and `μ` of the lemma's preamble are omitted.
-/
theorem Incognita.Statements.P007.momentLaws_basic {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    (∀ Q ∈ Incognita.StochasticBandits.momentLaws ε B,
      MeasureTheory.IsProbabilityMeasure Q ∧ MeasureTheory.Integrable id Q ∧
        ∫ x, |x| ∂Q ≤ B ^ (1 / (1 + ε))) ∧
      MeasureTheory.Measure.dirac (0 : ℝ) ∈ Incognita.StochasticBandits.momentLaws ε B ∧
      ∀ x : ℝ, B < |x| ^ (1 + ε) →
        MeasureTheory.Measure.dirac x ∉ Incognita.StochasticBandits.momentLaws ε B := by
  sorry
