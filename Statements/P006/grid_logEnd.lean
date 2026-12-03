/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid

/-! # P006, `lem:grid`(iii): logarithmic ends and ratios

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Lemma `lem:grid`(iii)] For every grid `g`: `L_ℓ ≥ log 2 > 0` for `ℓ ≥ 1`,
`ℓ ↦ L_ℓ` is strictly increasing, `x_ℓ > 1` for `ℓ ≥ 2`, and for `ℓ ≥ 2`
`L_ℓ = L_1 ∏_{k=2}^{ℓ} x_k` and `t_ℓ = t_{ℓ-1}^{x_ℓ}`.

Differences of form with the paper:
* `L_ℓ = log t_ℓ` is `g.logEnd ℓ` and `x_ℓ` is `g.ratio ℓ` [INC-P006, Definition `def:logratio`];
  both are defined for every `ℓ ∈ ℕ` (junk values at `ℓ = 0`), so "strictly increasing" is
  `StrictMonoOn` on `ℓ ≥ 1`, where the paper defines `L_ℓ`.
* `t_{ℓ-1}^{x_ℓ}` is the real power `(t (ℓ - 1) : ℝ) ^ x_ℓ`.
* A grid is a `Grid K`, for any number of arms `K`. -/
theorem Incognita.Statements.P006.grid_logEnd {K : ℕ} (g : Incognita.BatchedBandits.Grid K) :
    (∀ ℓ, 1 ≤ ℓ → Real.log 2 ≤ g.logEnd ℓ) ∧ 0 < Real.log 2 ∧
      StrictMonoOn g.logEnd (Set.Ici 1) ∧
      (∀ ℓ, 2 ≤ ℓ → 1 < g.ratio ℓ) ∧
      (∀ ℓ, 2 ≤ ℓ → g.logEnd ℓ = g.logEnd 1 * ∏ k ∈ Finset.Icc 2 ℓ, g.ratio k) ∧
      (∀ ℓ, 2 ≤ ℓ → (g.t ℓ : ℝ) = (g.t (ℓ - 1) : ℝ) ^ g.ratio ℓ) := by
  sorry
