/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `prop:dual`(iv): the dual formula for the normalised information function

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:dual`(iv)] Let `κ > 1` and let `R` be a law (of a random variable
`Y`). If `E_R log (1 + |Y|) = ∞`, then `𝒦_𝒢(R) = ∞ = sup_{λ ∈ int Λ} E_R log h_λ(Y)`. Otherwise
`E_R log h_λ(Y) ∈ [-∞, ∞)` is well defined for every `λ ∈ Λ`, and
`𝒦_𝒢(R) = max_{λ ∈ Λ} E_R log h_λ(Y) = sup_{λ ∈ int Λ} E_R log h_λ(Y) < ∞`.

Differences of form with the paper:
* A law is a probability measure `R` on `ℝ`; `𝒦_𝒢` is `normalisedKinf κ` (in `ℝ≥0∞`, seen in
  `EReal` where it is compared with the objective); `Λ` is `kurtDualSet κ ⊆ ℝ × ℝ`, `int Λ` its
  interior in `ℝ × ℝ`, `h_λ` is `kurtDualIntegrand κ λ`.
* `E_R log (1 + |Y|)` is the lower integral `∫⁻ y, ofReal (log (1 + |y|)) ∂R` (the integrand is
  nonnegative). `E_R log h_λ(Y)` is `kurtDualObjective κ R λ` (decision 5 of `blueprint.md`): in
  `EReal`, the lower integral of the positive part of `log h_λ` minus that of its negative part,
  `log 0 = -∞`. "Well defined with values in `[-∞, ∞)`" is the finiteness of the integral of the
  positive part, `∫⁻ y, ofReal (log h_λ(y)) ∂R < ∞`.
* The maximum is `IsGreatest` of the image of `Λ`; the suprema are `⨆` in `EReal`. -/
theorem Incognita.Statements.P005.normalisedKinf_dual {κ : ℝ} (hκ : 1 < κ)
    (R : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure R] :
    (∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂R = ⊤ →
        Incognita.StochasticBandits.normalisedKinf κ R = ⊤ ∧
          ⨆ lam ∈ interior (Incognita.StochasticBandits.kurtDualSet κ),
            Incognita.StochasticBandits.kurtDualObjective κ R lam = ⊤) ∧
      (∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂R < ⊤ →
        (∀ lam ∈ Incognita.StochasticBandits.kurtDualSet κ,
          ∫⁻ y, ENNReal.ofReal
            (Real.log (Incognita.StochasticBandits.kurtDualIntegrand κ lam y)) ∂R < ⊤) ∧
        IsGreatest (Incognita.StochasticBandits.kurtDualObjective κ R ''
            Incognita.StochasticBandits.kurtDualSet κ)
          ((Incognita.StochasticBandits.normalisedKinf κ R : ENNReal) : EReal) ∧
        ⨆ lam ∈ interior (Incognita.StochasticBandits.kurtDualSet κ),
            Incognita.StochasticBandits.kurtDualObjective κ R lam =
          ((Incognita.StochasticBandits.normalisedKinf κ R : ENNReal) : EReal) ∧
        Incognita.StochasticBandits.normalisedKinf κ R < ⊤) := by
  sorry
