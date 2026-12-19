/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # P009, `lem:2a-sums`(b): a sum of `n^ζ e^{-c √n}`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:2a-sums`(b)] For `c > 0` and `ζ ∈ [0, 1]`,
`∑_{n ≥ 1} n^ζ e^{-c √n} ≤ 2 / c² + 2 Γ(2ζ + 2) / c^{2ζ + 2}`.

Differences of form with the paper: the sum over `n ≥ 1` is the sum over `n + 1`, `n ∈ ℕ`, of
reals; `n^ζ` and `c^{2ζ + 2}` are real powers, `Γ` is `Real.Gamma`; the series is summable (stated,
since Mathlib's `tsum` of a series that is not summable is `0`). -/
theorem Incognita.Statements.P009.sum_rpow_exp_neg_sqrt {c ζ : ℝ} (hc : 0 < c)
    (hζ : ζ ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ζ * Real.exp (-(c * √((n : ℝ) + 1)))) ∧
      ∑' n : ℕ, ((n : ℝ) + 1) ^ ζ * Real.exp (-(c * √((n : ℝ) + 1))) ≤
        2 / c ^ 2 + 2 * Real.Gamma (2 * ζ + 2) / c ^ (2 * ζ + 2) := by
  sorry
