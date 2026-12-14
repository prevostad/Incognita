/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import LMLExplore.Bandits.LaiRobbins

/-! # P007, `lem:kinf-unit`(i), first claim: `0 < 𝒦_inf(P, μ; 𝒫[0, 1]) < ∞` for `m(P) < μ < 1`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kinf-unit`(i), first claim] Let `P ∈ 𝒫[0, 1]` and `μ ∈ ℝ`. If
`m(P) < μ < 1`, then `0 < 𝒦_inf(P, μ; 𝒫[0, 1]) < ∞`.

Differences of form with the paper:
* `𝒫[0, 1]` is `Incognita.BatchedBandits.unitLaws`, `m(P)` is `∫ x, id x ∂P`, and
  `𝒦_inf(P, μ; 𝒫[0, 1])` is LMLExplore's `dInf unitLaws P μ` in `ℝ≥0∞`. -/
theorem Incognita.Statements.P007.kinf_unit_pos_lt_top {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) {μ : ℝ} (hμ0 : ∫ x, id x ∂P < μ)
    (hμ1 : μ < 1) :
    0 < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws P μ ∧
      LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws P μ < ⊤ := by
  sorry
