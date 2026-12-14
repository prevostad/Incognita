/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.Bandits.LaiRobbins

/-! # P007, `lem:kinf-basic`(ii): antitonicity of `𝒦_inf` in the model `D`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kinf-basic`(ii)] Let `D, D'` be models with `D ⊆ D'`, `P` a law and
`μ ∈ ℝ`. Then `𝒦_inf(P, μ; D') ≤ 𝒦_inf(P, μ; D)`.

Differences of form with the paper:
* A model is a set of probability measures on `ℝ` with `Integrable id` (Definition `def:kinf`), and
  a law is a probability measure `P` on `ℝ`.
* `𝒦_inf(P, μ; D)` is LMLExplore's `dInf D P μ` in `ℝ≥0∞`. The second real `μ'` of the lemma's
  preamble does not appear in item (ii) and is omitted. -/
theorem Incognita.Statements.P007.kinf_anti {D D' : Set (MeasureTheory.Measure ℝ)}
    (hD : ∀ Q ∈ D, MeasureTheory.IsProbabilityMeasure Q ∧ MeasureTheory.Integrable id Q)
    (hD' : ∀ Q ∈ D', MeasureTheory.IsProbabilityMeasure Q ∧ MeasureTheory.Integrable id Q)
    (hsub : D ⊆ D') {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P]
    (μ : ℝ) :
    LMLExplore.Bandits.dInf D' P μ ≤ LMLExplore.Bandits.dInf D P μ := by
  sorry
