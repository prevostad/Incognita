/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `prop:regularity`(ii): continuity of `𝒦(P, ·)` and its limit at infinity

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:regularity`(ii)] Let `κ > 1` and let `P` be a law with
`∫ x⁴ dP < ∞` that is not a Dirac mass. Then `μ' ↦ 𝒦(P, μ')` is continuous on `ℝ` and
`lim_{μ' → ∞} 𝒦(P, μ') = 𝒦_∞(κ)`.

Differences of form with the paper:
* A law is a probability measure `P` on `ℝ`; `∫ x⁴ dP < ∞` is `Integrable (fun x ↦ x ^ 4) P`;
  "not a Dirac mass" is `P ≠ δ_x` for every `x`.
* `𝒦` is LMLExplore's `dInf (kurtosisLaws κ)`, in `ℝ≥0∞` with its order topology; the real
  `𝒦_∞(κ)` (`kurtKinfInfty κ`) enters through `ENNReal.ofReal`.
* The proposition also fixes `μ ∈ ℝ`, which this item does not use: it is omitted. -/
theorem Incognita.Statements.P005.kinf_continuous_level {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
    (hP4 : MeasureTheory.Integrable (fun x ↦ x ^ 4) P)
    (hPdirac : ∀ x : ℝ, P ≠ MeasureTheory.Measure.dirac x) :
    Continuous
        (fun μ' ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ') ∧
      Filter.Tendsto
        (fun μ' ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ')
        Filter.atTop (nhds (ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ))) := by
  sorry
