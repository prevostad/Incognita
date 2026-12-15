/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `prop:regularity`(iii): positivity of `𝒦` above the mean

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:regularity`(iii)] Let `κ > 1`, let `P` be a law with
`∫ x⁴ dP < ∞` that is not a Dirac mass, and let `μ ∈ ℝ`. If `μ > m(P)`, then `𝒦(P, μ) > 0`.

Differences of form with the paper:
* A law is a probability measure `P` on `ℝ`; `∫ x⁴ dP < ∞` is `Integrable (fun x ↦ x ^ 4) P`;
  "not a Dirac mass" is `P ≠ δ_x` for every `x`; `m(P)` is `∫ x, id x ∂P`.
* `𝒦` is LMLExplore's `dInf (kurtosisLaws κ)`, in `ℝ≥0∞`. -/
theorem Incognita.Statements.P005.kinf_pos {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
    (hP4 : MeasureTheory.Integrable (fun x ↦ x ^ 4) P)
    (hPdirac : ∀ x : ℝ, P ≠ MeasureTheory.Measure.dirac x) {μ : ℝ} (hμ : ∫ x, id x ∂P < μ) :
    0 < LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ := by
  sorry
