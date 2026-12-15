/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P005, `prop:dual`(ii): the normalised class and its information function

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:dual`(ii)] Let `κ > 1`. `𝒢` is a convex and weakly compact subset
of `𝓗_κ`; `𝒦_𝒢` is weakly lower semicontinuous on the laws, and when `𝒦_𝒢(R) < ∞` the infimum
defining it is attained.

Differences of form with the paper:
* `𝒢` is `normalisedKurtosisLaws κ`, `𝓗_κ` is `kurtosisLaws κ`, `𝒦_𝒢` is `normalisedKinf κ`
  (in `ℝ≥0∞`), `KL` is Mathlib's `klDiv`.
* Convexity is written out: `t Q₁ + (1 - t) Q₂ ∈ 𝒢` for `Q₁, Q₂ ∈ 𝒢` and real `t ∈ [0, 1]`, the
  weights cast to `ℝ≥0∞` by `ENNReal.ofReal`.
* The weak topology is that of Mathlib's `ProbabilityMeasure ℝ` (convergence of `∫ f` for every
  bounded continuous `f`): weak compactness is `IsCompact` of the set of probability measures
  whose underlying measure lies in `𝒢`, and the lower semicontinuity is `LowerSemicontinuous` of
  `R ↦ 𝒦_𝒢(R)` on `ProbabilityMeasure ℝ`, with the order topology of `[0, ∞]`.
* "Attained" is: some `Q ∈ 𝒢` has `KL(R, Q) = 𝒦_𝒢(R)`, for every law `R` with `𝒦_𝒢(R) < ∞`. -/
theorem Incognita.Statements.P005.normalised_class {κ : ℝ} (hκ : 1 < κ) :
    (∀ Q₁ ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
      ∀ Q₂ ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂ ∈
          Incognita.StochasticBandits.normalisedKurtosisLaws κ) ∧
      IsCompact {R : MeasureTheory.ProbabilityMeasure ℝ |
        (R : MeasureTheory.Measure ℝ) ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ} ∧
      Incognita.StochasticBandits.normalisedKurtosisLaws κ ⊆
        Incognita.StochasticBandits.kurtosisLaws κ ∧
      LowerSemicontinuous (fun R : MeasureTheory.ProbabilityMeasure ℝ ↦
        Incognita.StochasticBandits.normalisedKinf κ (R : MeasureTheory.Measure ℝ)) ∧
      ∀ R : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure R →
        Incognita.StochasticBandits.normalisedKinf κ R < ⊤ →
          ∃ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
            InformationTheory.klDiv R Q = Incognita.StochasticBandits.normalisedKinf κ R := by
  sorry
