/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML

/-! # P012, `lem:sum`: the cost of the wrong batches is summable

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:sum`] If the grid has ratio limit `x ∈ [1, ∞)` and `ε > 0`, then
`∑_{j ≥ 1} B_{j+1} t_j^{-(1 + ε) x_j} < ∞`.

Differences of form with the paper: the sum over `j ≥ 1` is a sum over `j : ℕ` with `j + 1` in place
of `j`, and "`< ∞`" is `Summable` (the terms are nonnegative); `B_{j+1} = t_{j+1} - t_j` is a
difference of reals and `x_j` is `g.ratio j`. A grid is a `Grid K`, for any number of arms `K`. -/
theorem Incognita.Statements.P012.summable_wrong_batches {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) {ε : ℝ} (hε : 0 < ε) :
    Summable fun j : ℕ ↦ ((g.t (j + 2) : ℝ) - g.t (j + 1)) *
      (g.t (j + 1) : ℝ) ^ (-((1 + ε) * g.ratio (j + 1))) := by
  sorry
