/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid

/-! # P000, `lem:H`: the levels

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:H`] If the grid is convergent with limit `x ∈ [1, ∞)`, then
`H_j / log t_j → x²` as `j → ∞`, and `H(t) / log t → x²` as `t → ∞`, where
[INC-P000, Definition `def:H`] `H_j = max_{1 ≤ k ≤ j} x_(k-1)² log t_k` for `j ≥ 1`
(`x_0 = 1`), `H(t) = max(H_j, x_j² log t)` for a round `t ∈ (t_j, t_(j+1)]`, `j ≥ 1`, and
`H(t) = 0` for `t ≤ t_1`.

Differences of form with the paper:
* The grid is `g : Incognita.BatchedBandits.Grid K` [INC-P006] (batch ends `0 = t 0 < t 1 < ⋯`,
  `t 1 ≥ max(2, K)`), for any number of arms `K`; `x_ℓ` is `g.ratio ℓ` (`g.ratio 0 = 1` is the
  paper's `x_0 = 1`), `log t_ℓ` is `g.logEnd ℓ`; "convergent with limit `x ∈ [1, ∞)`" is
  `1 ≤ x` and `Filter.Tendsto g.ratio Filter.atTop (nhds x)` [INC-P000, Definition `def:ass-x`].
* `H_j` is written inline as `⨆ k : Finset.Icc 1 j, g.ratio (k - 1) ^ 2 * g.logEnd k` (a
  maximum over a finite nonempty set for `j ≥ 1`).
* The rounds `t` are the paper's (from `1`), as natural numbers. The batch index `j` with
  `t ∈ (t_j, t_(j+1)]` is `g.batchOf (t - 1) - 1`: `g.batchOf n` is the batch of the round `n` in
  the 0-based numbering of LML, and the paper's round `t` is the 0-based round `t - 1`
  (`g.batchOf (t - 1) = j + 1` if and only if `t_j ≤ t - 1 < t_(j+1)`). -/
theorem Incognita.Statements.P000.levels_tendsto {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    Filter.Tendsto (fun j : ℕ ↦
        (⨆ k : Finset.Icc 1 j, g.ratio ((k : ℕ) - 1) ^ 2 * g.logEnd k) / g.logEnd j)
      Filter.atTop (nhds (x ^ 2)) ∧
    Filter.Tendsto (fun t : ℕ ↦
        (if t ≤ g.t 1 then 0 else
          max (⨆ k : Finset.Icc 1 (g.batchOf (t - 1) - 1),
              g.ratio ((k : ℕ) - 1) ^ 2 * g.logEnd k)
            (g.ratio (g.batchOf (t - 1) - 1) ^ 2 * Real.log t)) / Real.log t)
      Filter.atTop (nhds (x ^ 2)) := by
  sorry
