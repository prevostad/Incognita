/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import LMLExplore.Bandits.LaiRobbins

/-! # P007, `lem:kinf-unit`(i), second claim: `𝒦_inf(P, m(P); 𝒫[0, 1]) = 0` for `m(P) < 1`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:kinf-unit`(i), second claim] Let `P ∈ 𝒫[0, 1]`. When `m(P) < 1`,
`𝒦_inf(P, m(P); 𝒫[0, 1]) = 0`.

Differences of form with the paper:
* `𝒫[0, 1]` is `Incognita.BatchedBandits.unitLaws`, `m(P)` is `∫ x, id x ∂P`, and
  `𝒦_inf(P, μ; 𝒫[0, 1])` is LMLExplore's `dInf unitLaws P μ` in `ℝ≥0∞`. The unused `μ` of the
  lemma's preamble is omitted. -/
theorem Incognita.Statements.P007.kinf_unit_mean {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) (hP1 : ∫ x, id x ∂P < 1) :
    LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws P (∫ x, id x ∂P) = 0 := by
  sorry
