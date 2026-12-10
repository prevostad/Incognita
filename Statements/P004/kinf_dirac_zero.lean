/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SemiBounded

/-! # P004, `lem:dualfacts`(d): `𝒦_inf` of a point mass at `0`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:dualfacts`(d)] `𝒦_inf(δ_0, μ) = log (1/(1-μ))` for `μ ∈ [0, 1)`.

Differences of form with the paper:
* `𝒦_inf` is LMLExplore's `dInf semiBoundedLaws`, in `ℝ≥0∞`; the right-hand side, a nonnegative
  real, is written `ENNReal.ofReal (log (1/(1-μ)))`.
* The lemma's standing hypothesis `P ∈ 𝒮` concerns its other items; (d) has no `P`. This is the
  library check `Incognita.StochasticBandits.dInf_semiBoundedLaws_dirac_zero`. -/
theorem Incognita.Statements.P004.kinf_dirac_zero {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
        (MeasureTheory.Measure.dirac 0) μ =
      ENNReal.ofReal (Real.log (1 / (1 - μ))) := by
  sorry
