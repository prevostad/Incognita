/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # P009, `lem:2a-sums`(a): a sum of `e^{-y √k}`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:2a-sums`(a)] For `y > 0`,
`∑_{k ≥ 1} e^{-y √k} ≤ e^{-y} (1 + 2 (1 + y) / y²)`.

Differences of form with the paper: the sum over `k ≥ 1` is the sum over `k + 1`, `k ∈ ℕ`, of
reals; the series is summable (stated, since Mathlib's `tsum` of a series that is not summable is
`0`). -/
theorem Incognita.Statements.P009.sum_exp_neg_sqrt {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ ↦ Real.exp (-(y * √((k : ℝ) + 1)))) ∧
      ∑' k : ℕ, Real.exp (-(y * √((k : ℝ) + 1))) ≤ Real.exp (-y) * (1 + 2 * (1 + y) / y ^ 2) := by
  sorry
