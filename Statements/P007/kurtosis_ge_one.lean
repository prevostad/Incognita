/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Models

/-! # P007, `lem:kurt`(i): kurtosis is at least `1`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kurt`(i)] Every law `P` with `∫ x⁴ dP < ∞` and `σ²(P) > 0` has
`kurt(P) ≥ 1`.

Differences of form with the paper:
* A law is a probability measure `P` on `ℝ`, `∫ x⁴ dP < ∞` is `Integrable (fun x ↦ x ^ 4) P`,
  `σ²(P)` is Mathlib's `variance id P`, and `kurt(P)` is `Incognita.StochasticBandits.kurtosis P`
  (Definition `def:models`).
* The unused `κ > 1` of the lemma's preamble is omitted. -/
theorem Incognita.Statements.P007.kurtosis_ge_one {P : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure P] (h4 : MeasureTheory.Integrable (fun x ↦ x ^ 4) P)
    (hv : 0 < ProbabilityTheory.variance id P) :
    1 ≤ Incognita.StochasticBandits.kurtosis P := by
  sorry
