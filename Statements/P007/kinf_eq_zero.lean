/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.Bandits.LaiRobbins

/-! # P007, `lem:kinf-basic`(iv): `𝒦_inf` vanishes when `P ∈ D` and `m(P) > μ`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kinf-basic`(iv)] Let `D` be a model, `P` a law and `μ ∈ ℝ`. If `P ∈ D`
and `m(P) > μ`, then `𝒦_inf(P, μ; D) = 0`.

Differences of form with the paper:
* A model is a set `D ⊆ 𝒫_1` (`IsProbabilityMeasure Q ∧ Integrable id Q` for every `Q ∈ D`,
  Definition `def:kinf`), and a law is a probability measure `P` on `ℝ` (`[IsProbabilityMeasure P]`,
  which also follows from `hPD` and `hD`).
* `𝒦_inf(P, μ; D)` is LMLExplore's `dInf D P μ` in `ℝ≥0∞`, and `m(P)` is `∫ x, id x ∂P`. The
  unused `D'` and `μ'` of the lemma's preamble are omitted. -/
theorem Incognita.Statements.P007.kinf_eq_zero {D : Set (MeasureTheory.Measure ℝ)}
    (hD : ∀ Q ∈ D, MeasureTheory.IsProbabilityMeasure Q ∧ MeasureTheory.Integrable id Q)
    {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P] (hPD : P ∈ D)
    {μ : ℝ} (hμ : μ < ∫ x, id x ∂P) :
    LMLExplore.Bandits.dInf D P μ = 0 := by
  sorry
