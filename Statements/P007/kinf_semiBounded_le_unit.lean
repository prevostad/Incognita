/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded

/-! # P007, `lem:semi`(iii): `𝒦_inf(P, μ; 𝒮) ≤ 𝒦_inf(P, μ; 𝒫[0, 1])`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:semi`(iii)] Let `P ∈ 𝒫[0, 1]` and `μ ∈ ℝ`. Then
`𝒦_inf(P, μ; 𝒮) ≤ 𝒦_inf(P, μ; 𝒫[0, 1])`.

Differences of form with the paper:
* `𝒫[0, 1]` is `Incognita.BatchedBandits.unitLaws` (contained in `𝒮 = semiBoundedLaws`), and
  `𝒦_inf` is LMLExplore's `dInf` in `ℝ≥0∞`. The unused `ε` and `B` of the lemma's preamble are
  omitted. -/
theorem Incognita.Statements.P007.kinf_semiBounded_le_unit {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) (μ : ℝ) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ ≤
      LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws P μ := by
  sorry
