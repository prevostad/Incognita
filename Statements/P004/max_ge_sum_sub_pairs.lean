/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Fin

/-! # P004, `lem:pairs`: the maximum from the pairwise minima

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:pairs`] For `n ≥ 1` and nonnegative reals `u_1, …, u_n`,
`max_k u_k ≥ ∑_k u_k - ∑_{k < k'} min {u_k, u_{k'}}`.

Differences of form with the paper:
* The numbers are `u : Fin n → ℝ`, indexed from `0`; the pairs `k < k'` are the `k : Fin n` and the
  `k' ∈ Finset.Ioi k`.
* `max_k u_k` is the supremum `⨆ k, u k` of the finite nonempty family (`n ≥ 1`), which is its
  maximum. -/
theorem Incognita.Statements.P004.max_ge_sum_sub_pairs {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ)
    (hu : ∀ k, 0 ≤ u k) :
    ∑ k, u k - ∑ k, ∑ k' ∈ Finset.Ioi k, min (u k) (u k') ≤ ⨆ k, u k := by
  sorry
