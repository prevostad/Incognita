/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P005, `lem:lsc`: lower semicontinuity of the normalised problem

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:lsc`] Let `κ > 1`. `𝒦_𝒢 : 𝒫(ℝ) → [0, ∞]` is weakly lower semicontinuous,
and when `𝒦_𝒢(R) < ∞` there is `Q ∈ 𝒢` with `KL(R, Q) = 𝒦_𝒢(R)`.

Differences of form with the paper:
* `𝒢` is `normalisedKurtosisLaws κ`, `𝒦_𝒢` is `normalisedKinf κ` (in `ℝ≥0∞`), `KL` is Mathlib's
  `klDiv`.
* The weak topology is that of Mathlib's `ProbabilityMeasure ℝ`: the lower semicontinuity is
  `LowerSemicontinuous` of `R ↦ 𝒦_𝒢(R)` on `ProbabilityMeasure ℝ`, with the order topology of
  `[0, ∞]`; the attainment is stated for every probability measure `R` on `ℝ`. -/
theorem Incognita.Statements.P005.normalisedKinf_lsc {κ : ℝ} (hκ : 1 < κ) :
    LowerSemicontinuous (fun R : MeasureTheory.ProbabilityMeasure ℝ ↦
        Incognita.StochasticBandits.normalisedKinf κ (R : MeasureTheory.Measure ℝ)) ∧
      ∀ R : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure R →
        Incognita.StochasticBandits.normalisedKinf κ R < ⊤ →
          ∃ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
            InformationTheory.klDiv R Q = Incognita.StochasticBandits.normalisedKinf κ R := by
  sorry
