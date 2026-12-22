/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML

/-! # P012, `lem:level`: the exploration level on a grid with a ratio limit

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:level`, second claim] If the grid has ratio limit `x ∈ [1, ∞)`, then
`limsup_ℓ lev(t_ℓ) / log t_ℓ ≤ x`.

Differences of form with the paper: those of `Incognita.Statements.P012.explorationLevel_t_eq`. The
`limsup` is that of `ℝ≥0∞`, of the ratios (nonnegative) through `ENNReal.ofReal`; the terms
`ℓ ≤ 1`, where the paper does not define `lev(t_ℓ)`, do not matter. -/
theorem Incognita.Statements.P012.explorationLevel_limsup_le {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal (g.explorationLevel (g.t ℓ) / Real.log (g.t ℓ)))
      Filter.atTop ≤ ENNReal.ofReal x := by
  sorry
