/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic

/-! # P004, `lem:bennett`: Bennett's inequality, in the form used

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:bennett`] Let `ξ_1, …, ξ_s` be independent centred random variables with
`ξ_l ≤ b` almost surely for some `b > 0`, and `∑_l E ξ_l² ≤ V` for some `V > 0`. Then, for every
`x > 0`, `ℙ(∑_l ξ_l ≥ x) ≤ (e V / (b x))^{x/b}`.

Differences of form with the paper:
* The variables are `ξ : Fin s → Ω → ℝ` on a probability space `(Ω, ℙ)`, measurable (random
  variables), independent (`iIndepFun`).
* `∑_l E ξ_l² ≤ V` is written with lower integrals in `ℝ≥0∞`,
  `∑_l ∫⁻ ofReal (ξ_l²) ≤ ofReal V`, so that it also says that the second moments are finite (a
  Bochner integral would be `0` for a variable that is not square integrable). "Centred" is
  `∫ ξ_l = 0`; with the finite second moment, `ξ_l` is integrable, so this is its mean.
* The probability is the measure `ℙ` of the event, in `ℝ≥0∞`; the bound, a positive real number,
  is written `ENNReal.ofReal ((e V / (b x)) ^ (x / b))` with the real power. -/
theorem Incognita.Statements.P004.bennett {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {s : ℕ}
    {ξ : Fin s → Ω → ℝ} (hmeas : ∀ l, Measurable (ξ l)) (hind : ProbabilityTheory.iIndepFun ξ ℙ)
    (hcent : ∀ l, ∫ ω, ξ l ω ∂ℙ = 0) {b : ℝ} (hb : 0 < b) (hξb : ∀ l, ∀ᵐ ω ∂ℙ, ξ l ω ≤ b)
    {V : ℝ} (hV : 0 < V) (hVar : ∑ l, ∫⁻ ω, ENNReal.ofReal (ξ l ω ^ 2) ∂ℙ ≤ ENNReal.ofReal V)
    {x : ℝ} (hx : 0 < x) :
    ℙ {ω | x ≤ ∑ l, ξ l ω} ≤ ENNReal.ofReal ((Real.exp 1 * V / (b * x)) ^ (x / b)) := by
  sorry
