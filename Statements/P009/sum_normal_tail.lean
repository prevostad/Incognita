/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # P009, `lem:crossing`(iv): the sum of the normal terms

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:crossing`(iv)] For `b > 0` and `Δ > 0`,
`∑_{s ≥ 1} Φ̄(√s Δ - b) ≤ (b² + 1) / Δ²`.

Differences of form with the paper (`blueprint.md`, decision 21): `Φ̄(x)` is
`cdf (gaussianReal 0 1) (-x)`; the sum over `s ≥ 1` is the real series over `s + 1`, `s ∈ ℕ`,
stated with its summability (a `tsum` of a series that is not summable is `0`); the other
hypotheses of `lem:crossing` (`γ`, `m`) do not enter item (iv). -/
theorem Incognita.Statements.P009.sum_normal_tail {b Δ : ℝ} (hb : 0 < b) (hΔ : 0 < Δ) :
    Summable (fun s : ℕ ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (-(√((s : ℝ) + 1) * Δ - b))) ∧
      ∑' s : ℕ, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (-(√((s : ℝ) + 1) * Δ - b)) ≤ (b ^ 2 + 1) / Δ ^ 2 := by
  sorry
