/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # P008, `lem:positive-part`(b): L¹ stability of the positive part of an affine function

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory

namespace Incognita.Statements.P008

/-- [INC-P008, Lemma `lem:positive-part`(b)] For all `δ ∈ ℝ`, `D ≥ 0` and every integrable real
random variable `N`, `|E[(δ - D N)_+] - (δ - D E[N])_+| ≤ D E[|N - E[N]|]`.

Differences of form with the paper:
* The random variable `N` is a function `Ω → ℝ` integrable with respect to an arbitrary probability
  measure `μ` on a measurable space `Ω`, expectations are Bochner integrals `∫ · ∂μ`, and the
  positive part `x_+ := max(x, 0)` is written `max x 0`. -/
theorem pos_part_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : Integrable N μ) (δ : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    |(∫ ω, max (δ - D * N ω) 0 ∂μ) - max (δ - D * ∫ ω, N ω ∂μ) 0| ≤
      D * ∫ ω, |N ω - ∫ ω', N ω' ∂μ| ∂μ := by
  sorry

end Incognita.Statements.P008
