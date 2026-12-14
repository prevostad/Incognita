/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.Bandits.LaiRobbins

/-! # P007, `lem:kinf-p1`: `𝒦_inf` vanishes on all laws with a finite mean

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kinf-p1`] For every `P ∈ 𝒫_1` and every `μ ∈ ℝ`,
`𝒦_inf(P, μ; 𝒫_1) = 0`.

Differences of form with the paper:
* `𝒫_1` is written inline as `{Q : Measure ℝ | IsProbabilityMeasure Q ∧ Integrable id Q}`
  (Definition `def:laws`), and `P ∈ 𝒫_1` is `[IsProbabilityMeasure P]` together with
  `Integrable id P`.
* `𝒦_inf(P, μ; 𝒫_1)` is LMLExplore's `dInf` in `ℝ≥0∞`. -/
theorem Incognita.Statements.P007.kinf_finiteMean {P : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure P] (hP : MeasureTheory.Integrable id P) (μ : ℝ) :
    LMLExplore.Bandits.dInf
        {Q : MeasureTheory.Measure ℝ | MeasureTheory.IsProbabilityMeasure Q ∧
          MeasureTheory.Integrable id Q} P μ = 0 := by
  sorry
