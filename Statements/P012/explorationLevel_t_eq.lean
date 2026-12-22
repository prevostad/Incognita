/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML

/-! # P012, `lem:level`: the exploration level at the batch ends

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:level`, first claim] For every grid and every `ℓ ≥ 2`,
`lev(t_ℓ) = max_{2 ≤ i ≤ ℓ} x_i log t_i ≥ x_ℓ log t_ℓ`.

Differences of form with the paper: `lev(t)` is `g.explorationLevel t` (Definition `def:mle`, at the
paper's round `t`), `x_i` is `g.ratio i` and `log t_i` is `Real.log (g.t i)`; the maximum is
`Finset.sup'` over the non-empty `Finset.Icc 2 ℓ`. A grid is a `Grid K`, for any number of arms
`K`. -/
theorem Incognita.Statements.P012.explorationLevel_t_eq {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    g.explorationLevel (g.t ℓ) = (Finset.Icc 2 ℓ).sup' (Finset.nonempty_Icc.mpr hℓ)
        (fun i ↦ g.ratio i * Real.log (g.t i)) ∧
      g.ratio ℓ * Real.log (g.t ℓ) ≤ g.explorationLevel (g.t ℓ) := by
  sorry
