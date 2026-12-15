/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:weak`: weak duality

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:weak`] Let `κ > 1`, `R` the law of `Y`, `Q ∈ 𝒢` with `KL(R, Q) < ∞`, and
`λ ∈ Λ`. Then the positive part of `log h_λ(Y)` is `R`-integrable, and
`E_R log h_λ(Y) ≤ KL(R, Q)`.

Differences of form with the paper:
* A law is a probability measure `R` on `ℝ`; `𝒢` is `normalisedKurtosisLaws κ`, `Λ` is
  `kurtDualSet κ ⊆ ℝ × ℝ`, `h_λ` is `kurtDualIntegrand κ λ`, `KL` is Mathlib's `klDiv` (in
  `ℝ≥0∞`, seen in `EReal` where it is compared with the objective).
* The integrability of the positive part is `∫⁻ y, ofReal (log h_λ(y)) ∂R < ∞` (for `λ ∈ Λ`,
  `h_λ ≥ 0`, and `Real.log 0 = 0` is the positive part of `log 0 = -∞`); `E_R log h_λ(Y)` is
  `kurtDualObjective κ R λ` (decision 5 of `blueprint.md`). -/
theorem Incognita.Statements.P005.weak_duality {κ : ℝ} (hκ : 1 < κ)
    (R : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure R]
    {Q : MeasureTheory.Measure ℝ} (hQ : Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ)
    (hRQ : InformationTheory.klDiv R Q < ⊤)
    {lam : ℝ × ℝ} (hlam : lam ∈ Incognita.StochasticBandits.kurtDualSet κ) :
    ∫⁻ y, ENNReal.ofReal
        (Real.log (Incognita.StochasticBandits.kurtDualIntegrand κ lam y)) ∂R < ⊤ ∧
      Incognita.StochasticBandits.kurtDualObjective κ R lam ≤
        ((InformationTheory.klDiv R Q : ENNReal) : EReal) := by
  sorry
