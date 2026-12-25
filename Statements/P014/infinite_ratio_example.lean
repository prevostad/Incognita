/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid

/-! # P014, `cor:infinite`: the example of a grid

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open Filter Incognita.BatchedBandits

/-- [INC-P014, after Corollary `cor:infinite`: "An example is `t_1 := max(3, K)` and
`t_{ℓ+1} := t_ℓ^{ℓ+1}`"] For `K ≥ 2` arms, there is a grid with these ends for `ℓ ≥ 1`, and it
satisfies the three hypotheses of the corollary: `x_ℓ → ∞`, `B_ℓ / log t_{ℓ+2} → ∞` and
`log log t_{ℓ+2} / log t_ℓ → 0`.

The hypotheses are written as in `Incognita.Statements.P014.infinite_ratio_lower`. The equations
determine the grid, since `t_0 = 0` for every `Grid`. -/
theorem Incognita.Statements.P014.infinite_ratio_example {K : ℕ} (hK : 2 ≤ K) :
    ∃ g : Grid K, g.t 1 = max 3 K ∧ (∀ ℓ, 1 ≤ ℓ → g.t (ℓ + 1) = g.t ℓ ^ (ℓ + 1)) ∧
      Tendsto g.ratio atTop atTop ∧
      Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop ∧
      Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop (nhds 0) := by
  sorry
