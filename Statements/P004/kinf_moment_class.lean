/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded

/-! # P004, `lem:class`: the constant does not depend on the moment class

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:class`] Let `r ≥ 1`, `P ∈ ℳ_r` and `μ < 1`. Then
`𝒦_inf(P, μ; ℳ_r) = 𝒦_inf(P, μ)`.

Differences of form with the paper:
* `ℳ_r = 𝒮_r \ {δ_1}` is `semiBoundedMomentLaws r \ {Measure.dirac 1}` (Definition `def:model`);
  `𝒦_inf(P, μ; 𝒟)` is LMLExplore's `dInf 𝒟 P μ`, in `ℝ≥0∞`, and
  `𝒦_inf(P, μ) = dInf semiBoundedLaws P μ` (Definition `def:kinf`). -/
theorem Incognita.Statements.P004.kinf_moment_class {r : ℝ} (hr : 1 ≤ r)
    {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedMomentLaws r \
      {MeasureTheory.Measure.dirac 1})
    {μ : ℝ} (hμ : μ < 1) :
    LMLExplore.Bandits.dInf
        (Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
        P μ =
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ := by
  sorry
