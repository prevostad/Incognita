/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # P005, `lem:tail`: mass far away is expensive

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:tail`] Let `κ > 1`. For every law `R` and every Borel set `A`,
`𝒦_𝒢(R) ≥ R(A) log (1 / sup_{Q ∈ 𝒢} Q(A)) - log 2`, and
`sup_{Q ∈ 𝒢} Q([-M, M]ᶜ) ≤ 4 κ² / M⁴` for `M > 0`.

Differences of form with the paper:
* A law is a probability measure `R` on `ℝ`; a Borel set is a `MeasurableSet` of `ℝ`; `𝒢` is
  `normalisedKurtosisLaws κ` and `𝒦_𝒢` is `normalisedKinf κ`. Masses and suprema of masses are in
  `ℝ≥0∞`, and `4 κ² / M⁴` enters through `ENNReal.ofReal`.
* The first inequality is in `EReal`: `log (1 / s)` is `-ENNReal.log s` for `s ∈ [0, 1]`, equal to
  `+∞` when `s = 0`; `R(A) · (+∞)` is `+∞` if `R(A) > 0` and `0` if `R(A) = 0` (the conventions of
  `EReal`, those of measure theory). -/
theorem Incognita.Statements.P005.normalisedKinf_tail {κ : ℝ} (hκ : 1 < κ) :
    (∀ R : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure R →
      ∀ A : Set ℝ, MeasurableSet A →
        ((R A : ENNReal) : EReal) * -ENNReal.log
            (⨆ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ, Q A) -
            ((Real.log 2 : ℝ) : EReal) ≤
          ((Incognita.StochasticBandits.normalisedKinf κ R : ENNReal) : EReal)) ∧
      ∀ M : ℝ, 0 < M →
        ⨆ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ, Q (Set.Icc (-M) M)ᶜ ≤
          ENNReal.ofReal (4 * κ ^ 2 / M ^ 4) := by
  sorry
