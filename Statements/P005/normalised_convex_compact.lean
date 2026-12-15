/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # P005, `lem:G`(c): the normalised class is convex and weakly compact

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:G`(c)] Let `κ > 1`. `𝒢` is convex and weakly compact.

Differences of form with the paper:
* `𝒢` is `normalisedKurtosisLaws κ`. Convexity is written out: `t Q₁ + (1 - t) Q₂ ∈ 𝒢` for
  `Q₁, Q₂ ∈ 𝒢` and real `t ∈ [0, 1]`, the weights cast to `ℝ≥0∞` by `ENNReal.ofReal`.
* The weak topology is that of Mathlib's `ProbabilityMeasure ℝ`: weak compactness is `IsCompact`
  of the set of probability measures whose underlying measure lies in `𝒢`. -/
theorem Incognita.Statements.P005.normalised_convex_compact {κ : ℝ} (hκ : 1 < κ) :
    (∀ Q₁ ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
      ∀ Q₂ ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂ ∈
          Incognita.StochasticBandits.normalisedKurtosisLaws κ) ∧
      IsCompact {R : MeasureTheory.ProbabilityMeasure ℝ |
        (R : MeasureTheory.Measure ℝ) ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ} := by
  sorry
