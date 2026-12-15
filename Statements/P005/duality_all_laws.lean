/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:alllaws`: duality for every law

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:alllaws`] Let `κ > 1` and let `R` be the law of `Y`. If
`E_R log (1 + |Y|) = ∞`, then `𝒦_𝒢(R) = ∞ = sup_{λ ∈ int Λ} E_R log h_λ(Y)`. Otherwise
`E_R log h_λ(Y) ∈ [-∞, ∞)` is well defined for every `λ ∈ Λ`, the map `λ ↦ E_R log h_λ(Y)` is
upper semicontinuous on `Λ`, and
`𝒦_𝒢(R) = max_{λ ∈ Λ} E_R log h_λ(Y) = sup_{λ ∈ int Λ} E_R log h_λ(Y) < ∞`.

Differences of form with the paper: those of `Incognita.Statements.P005.normalisedKinf_dual`
(`prop:dual`(iv), the same claims without the semicontinuity):
* A law is a probability measure `R` on `ℝ`; `𝒦_𝒢` is `normalisedKinf κ` (seen in `EReal`), `Λ`
  is `kurtDualSet κ ⊆ ℝ × ℝ`, `int Λ` its interior, `h_λ` is `kurtDualIntegrand κ λ`.
* `E_R log (1 + |Y|)` is the lower integral `∫⁻ y, ofReal (log (1 + |y|)) ∂R`. `E_R log h_λ(Y)` is
  `kurtDualObjective κ R λ` (decision 5 of `blueprint.md`); "well defined with values in
  `[-∞, ∞)`" is `∫⁻ y, ofReal (log h_λ(y)) ∂R < ∞`.
* The upper semicontinuity is `UpperSemicontinuousOn` on `Λ`, with the order topology of `EReal`.
* The maximum is `IsGreatest` of the image of `Λ`; the suprema are `⨆` in `EReal`. -/
theorem Incognita.Statements.P005.duality_all_laws {κ : ℝ} (hκ : 1 < κ)
    (R : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure R] :
    (∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂R = ⊤ →
        Incognita.StochasticBandits.normalisedKinf κ R = ⊤ ∧
          ⨆ lam ∈ interior (Incognita.StochasticBandits.kurtDualSet κ),
            Incognita.StochasticBandits.kurtDualObjective κ R lam = ⊤) ∧
      (∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂R < ⊤ →
        (∀ lam ∈ Incognita.StochasticBandits.kurtDualSet κ,
          ∫⁻ y, ENNReal.ofReal
            (Real.log (Incognita.StochasticBandits.kurtDualIntegrand κ lam y)) ∂R < ⊤) ∧
        UpperSemicontinuousOn (Incognita.StochasticBandits.kurtDualObjective κ R)
          (Incognita.StochasticBandits.kurtDualSet κ) ∧
        IsGreatest (Incognita.StochasticBandits.kurtDualObjective κ R ''
            Incognita.StochasticBandits.kurtDualSet κ)
          ((Incognita.StochasticBandits.normalisedKinf κ R : ENNReal) : EReal) ∧
        ⨆ lam ∈ interior (Incognita.StochasticBandits.kurtDualSet κ),
            Incognita.StochasticBandits.kurtDualObjective κ R lam =
          ((Incognita.StochasticBandits.normalisedKinf κ R : ENNReal) : EReal) ∧
        Incognita.StochasticBandits.normalisedKinf κ R < ⊤) := by
  sorry
