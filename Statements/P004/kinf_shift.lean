/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded

/-! # P004, `lem:shift`: shifting the level of `𝒦_inf`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:shift`] Let `Q ∈ 𝒮` and `μ' < μ < 1`. Then
`𝒦_inf(Q, μ) ≤ 𝒦_inf(Q, μ') + log ((1 - μ')/(1 - μ)) ≤ 𝒦_inf(Q, μ') + (μ - μ')/(1 - μ)`.

Differences of form with the paper:
* `𝒮` is `semiBoundedLaws` and `𝒦_inf` is LMLExplore's `dInf semiBoundedLaws`, in `ℝ≥0∞`; the
  two real terms, positive since `μ' < μ < 1`, are added through `ENNReal.ofReal`. -/
theorem Incognita.Statements.P004.kinf_shift {Q : MeasureTheory.Measure ℝ}
    (hQ : Q ∈ Incognita.StochasticBandits.semiBoundedLaws) {μ' μ : ℝ} (hμ' : μ' < μ)
    (hμ : μ < 1) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws Q μ ≤
        LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws Q μ' +
          ENNReal.ofReal (Real.log ((1 - μ') / (1 - μ))) ∧
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws Q μ' +
          ENNReal.ofReal (Real.log ((1 - μ') / (1 - μ))) ≤
        LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws Q μ' +
          ENNReal.ofReal ((μ - μ') / (1 - μ)) := by
  sorry
