/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic

/-! # P000, `lem:chain`: chain

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:chain`] Let `Y ≥ 0`, `δ' < 1`, `D_max > 0`, `(w_j)` non-decreasing reals
and `S` a finite non-empty set of integers with `0 < D_j ≤ D_max` and `w_(j+1) D_j ≥ Y` for
`j ∈ S`. Then either some `j ∈ S` has `w_j D_j ≥ (1 - δ') Y`, or
`w_(j'+1) ≥ (1 - δ')^(-(|S| - 1)) Y / D_max` for every `j' ≥ max S`.

Differences of form with the paper:
* The indices are integers, as in the paper: `S : Finset ℤ`, `w D : ℤ → ℝ`, `w` monotone on `ℤ`;
  `max S` is `S.max' hS` and `|S|` is `S.card`. The exponent `-(|S| - 1)` is an integer power
  (`zpow`) of `1 - δ' > 0`. -/
theorem Incognita.Statements.P000.chain {Y δ' Dmax : ℝ} (hY : 0 ≤ Y) (hδ' : δ' < 1)
    (hDmax : 0 < Dmax) {w D : ℤ → ℝ} (hw : Monotone w) (S : Finset ℤ) (hS : S.Nonempty)
    (hD : ∀ j ∈ S, 0 < D j ∧ D j ≤ Dmax) (hwD : ∀ j ∈ S, Y ≤ w (j + 1) * D j) :
    (∃ j ∈ S, (1 - δ') * Y ≤ w j * D j) ∨
      ∀ j' : ℤ, S.max' hS ≤ j' →
        (1 - δ') ^ (-((S.card : ℤ) - 1)) * Y / Dmax ≤ w (j' + 1) := by
  sorry
