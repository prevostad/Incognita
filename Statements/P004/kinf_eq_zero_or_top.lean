/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded

/-! # P004, `lem:dualfacts`(b): `𝒦_inf` is zero at or above the mean, infinite from `1` on

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:dualfacts`(b)] Let `P ∈ 𝒮`. If `m(P) > μ`, or if `m(P) = μ < 1`, then
`𝒦_inf(P, μ) = 0`. If `μ ≥ 1`, then `𝒦_inf(P, μ) = +∞`.

Differences of form with the paper:
* `𝒮` is `semiBoundedLaws`, `m(P)` is `∫ x, id x ∂P`, and `𝒦_inf(P, μ)` is LMLExplore's
  `dInf semiBoundedLaws P μ`, in `ℝ≥0∞` (`+∞` is `⊤`), Definitions `def:model` and `def:kinf`. -/
theorem Incognita.Statements.P004.kinf_eq_zero_or_top {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws) {μ : ℝ} :
    ((μ < ∫ x, id x ∂P ∨ (∫ x, id x ∂P = μ ∧ μ < 1)) →
        LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ = 0) ∧
      (1 ≤ μ → LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ = ⊤) := by
  sorry
