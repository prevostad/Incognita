/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded

/-! # P004, `lem:dualfacts`(a): `𝒦_inf` is monotone in the level

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:dualfacts`(a)] Let `P ∈ 𝒮`. If `μ' ≤ μ`, then
`𝒦_inf(P, μ') ≤ 𝒦_inf(P, μ)`.

Differences of form with the paper:
* `𝒮` is `semiBoundedLaws` and `𝒦_inf(P, μ) = 𝒦_inf(P, μ; 𝒮)` is LMLExplore's
  `dInf semiBoundedLaws P μ`, in `ℝ≥0∞` (Definition `def:kinf`). -/
theorem Incognita.Statements.P004.kinf_mono {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws) {μ' μ : ℝ} (hμ : μ' ≤ μ) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ' ≤
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ := by
  sorry
