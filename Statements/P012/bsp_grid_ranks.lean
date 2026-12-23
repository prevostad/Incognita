/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `lem:bsp-grid`: the ranks of the grid

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:bsp-grid`] Let `ε ∈ (0, 1)`, `x ∈ (1, ∞)`, a grid with ratio limit `x`,
and `r = (1 + x)/2 > 1`. There is `ℓ_0 ≥ 3` such that every `j ≥ ℓ_0` satisfies (G1)
`B_j ≥ 2K(K + U_j)`; (G2) `B_j ≥ K + U_{j+1}`; (G3) `r ≤ x_j ≤ 2x`; (G4)
`h_{j-1} ≥ (1 + ε/8) log t_{j+1}`; (G5) `log(t_j/2) ≥ (1 - ε/20) log t_j` and
`(log(t_j/2))^{3/4} ≥ (log t_j)^{3/4}/2`; (G6) `⌈(log t_j)^{3/4}⌉ ≤ U_j`; (G7)
`B_j (log t_j)^{-1/2} ≥ h_j`; and `log t_{j'} ≥ r^{j'-j} log t_j` for all `j' ≥ j ≥ ℓ_0`.

Differences of form with the paper: `U_j` is P000's `g.netSize 2 j`, `h_j` is
`BSP.threshold ε g j`, and `B_j = t_j - t_{j-1}` is a difference of reals (`j ≥ 3`, so the indices
`j - 1` are not truncated). As in `Incognita.Statements.P012.summable_wrong_batches`, a grid is a
`Grid K` for any number of arms `K`; the paper's `K ≥ 2` is not needed. `r > 1` is a claim of the
conclusion. -/
theorem Incognita.Statements.P012.bsp_grid_ranks {K : ℕ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Incognita.BatchedBandits.Grid K) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) {r : ℝ} (hr : r = (1 + x) / 2) :
    1 < r ∧ ∃ ℓ₀ : ℕ, 3 ≤ ℓ₀ ∧ ∀ j, ℓ₀ ≤ j →
      2 * K * (K + g.netSize 2 j) ≤ (g.t j : ℝ) - g.t (j - 1) ∧
      (K + g.netSize 2 (j + 1) : ℝ) ≤ (g.t j : ℝ) - g.t (j - 1) ∧
      (r ≤ g.ratio j ∧ g.ratio j ≤ 2 * x) ∧
      (1 + ε / 8) * Real.log (g.t (j + 1)) ≤ Incognita.BatchedBandits.BSP.threshold ε g (j - 1) ∧
      ((1 - ε / 20) * Real.log (g.t j) ≤ Real.log ((g.t j : ℝ) / 2) ∧
        1 / 2 * Real.log (g.t j) ^ (3 / 4 : ℝ) ≤ Real.log ((g.t j : ℝ) / 2) ^ (3 / 4 : ℝ)) ∧
      ⌈Real.log (g.t j) ^ (3 / 4 : ℝ)⌉₊ ≤ g.netSize 2 j ∧
      Incognita.BatchedBandits.BSP.threshold ε g j ≤
        ((g.t j : ℝ) - g.t (j - 1)) * Real.log (g.t j) ^ (-(1 / 2 : ℝ)) ∧
      ∀ j', j ≤ j' → r ^ (j' - j) * Real.log (g.t j) ≤ Real.log (g.t j') := by
  sorry
