/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # P009, `lem:2b-gauss`(a): a shifted Gaussian tail

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:2b-gauss`(a)] For `b > 0` and every `u ≥ 0`,
`Φ̄(b + u) ≤ (φ(b) / b) e^{-b u}`.

Differences of form with the paper (`blueprint.md`, decision 21): `Φ̄(x)` is
`cdf (gaussianReal 0 1) (-x)` and `φ` is `gaussianPDFReal 0 1`. -/
theorem Incognita.Statements.P009.gauss_tail_shift {b : ℝ} (hb : 0 < b) {u : ℝ} (hu : 0 ≤ u) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(b + u)) ≤
      ProbabilityTheory.gaussianPDFReal 0 1 b / b * Real.exp (-(b * u)) := by
  sorry
