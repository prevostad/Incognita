/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.Bandits.LaiRobbins

/-! # P007, `lem:kinf-basic`(i): monotonicity of `𝒦_inf` in the threshold `μ`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kinf-basic`(i)] Let `D` be a model, `P` a law and `μ ≤ μ'` reals. Then
`𝒦_inf(P, μ; D) ≤ 𝒦_inf(P, μ'; D)`.

Differences of form with the paper:
* A model is a set `D ⊆ 𝒫_1` (`IsProbabilityMeasure Q ∧ Integrable id Q` for every `Q ∈ D`,
  Definition `def:kinf`), and a law is a probability measure `P` on `ℝ`.
* `𝒦_inf(P, μ; D)` is LMLExplore's `dInf D P μ` in `ℝ≥0∞` (strict inequality on the Bochner mean,
  `inf ∅ = ⊤`). The second model `D'` of the lemma's preamble does not appear in item (i) and is
  omitted. -/
theorem Incognita.Statements.P007.kinf_mono {D : Set (MeasureTheory.Measure ℝ)}
    (hD : ∀ Q ∈ D, MeasureTheory.IsProbabilityMeasure Q ∧ MeasureTheory.Integrable id Q)
    {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P] {μ μ' : ℝ}
    (hμ : μ ≤ μ') :
    LMLExplore.Bandits.dInf D P μ ≤ LMLExplore.Bandits.dInf D P μ' := by
  sorry
