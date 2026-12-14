/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.Bandits.LaiRobbins

/-! # P007, `lem:kinf-basic`(iii): `𝒦_inf` is `+∞` when no law of the model exceeds `μ`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kinf-basic`(iii)] Let `D` be a model, `P` a law and `μ ∈ ℝ`. If no law
of `D` has a mean larger than `μ`, then `𝒦_inf(P, μ; D) = +∞`.

Differences of form with the paper:
* A model is a set `D ⊆ 𝒫_1` (`IsProbabilityMeasure Q ∧ Integrable id Q` for every `Q ∈ D`,
  Definition `def:kinf`), and a law is a probability measure `P` on `ℝ`.
* "No law of `D` has a mean larger than `μ`" is `∀ Q ∈ D, ∫ x, id x ∂Q ≤ μ`.
* `𝒦_inf(P, μ; D)` is LMLExplore's `dInf D P μ` in `ℝ≥0∞`. The unused `D'` and `μ'` of the
  lemma's preamble are omitted. -/
theorem Incognita.Statements.P007.kinf_eq_top {D : Set (MeasureTheory.Measure ℝ)}
    (hD : ∀ Q ∈ D, MeasureTheory.IsProbabilityMeasure Q ∧ MeasureTheory.Integrable id Q)
    {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P] {μ : ℝ}
    (hμ : ∀ Q ∈ D, ∫ x, id x ∂Q ≤ μ) :
    LMLExplore.Bandits.dInf D P μ = ⊤ := by
  sorry
