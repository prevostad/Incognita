/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # P004, `lem:grid`: a grid for the dual variable

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:grid`] Let `c > 0`, `s ≥ 1`, `z_1, …, z_s ≤ c`,
`Q(λ) = ∏_{l=1}^s (1 - λ z_l)` for `λ ∈ [0, 1/c]`, and `λ_k = k/(2cs)` for `k = 0, …, 2s`. Then
`max_{λ ∈ [0, 1/c]} Q(λ) ≤ e max_{0 ≤ k ≤ 2s} Q(λ_k)`.

Differences of form with the paper:
* The points are `z : Fin s → ℝ` (the paper's `z_l` is `z (l - 1)`).
* The inequality between the two maxima is written pointwise: for every `λ ∈ [0, 1/c]` there is a
  grid point `k ≤ 2s` with `Q(λ) ≤ e Q(λ_k)`. This is equivalent (the grid is finite, and `Q`,
  continuous on the compact `[0, 1/c]`, attains its maximum), and does not need the maxima to be
  named. -/
theorem Incognita.Statements.P004.grid_max_le {c : ℝ} (hc : 0 < c) {s : ℕ} (hs : 1 ≤ s)
    {z : Fin s → ℝ} (hz : ∀ l, z l ≤ c) :
    ∀ lam ∈ Set.Icc 0 (1 / c), ∃ k : ℕ, k ≤ 2 * s ∧
      ∏ l, (1 - lam * z l) ≤ Real.exp 1 * ∏ l, (1 - k / (2 * c * s) * z l) := by
  sorry
