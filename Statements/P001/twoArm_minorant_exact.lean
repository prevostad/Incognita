/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmScheme

/-! # P001, `prop:K2-Lexact`: the exact output of the minorant scheme is a lower bound

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:K2-Lexact`] For all inputs of Definition `def:K2-inf` (`d, λ > 0`,
`n ≥ 2`, the grid `u_j = -u_max + jh`, `j = 0, …, N`, and every margin `δ_fp ≥ 0`), the output of
Definition `def:K2-inf`, computed in exact real arithmetic, is at most `L_ε(d, λ)`, `ε = 1/n`.

Differences of form with the paper:

* The grid is given by `h > 0` and `u_max > 0` with `N = 2u_max/h` a natural number (the setting
  of the hat functions of Appendix `sec:K2-scheme`; `u_max > 0` is a half-width, see
  `twoArm_step_monotone`).
* The output in exact arithmetic is `TwoArm.minorantOutput d lam n umax h N δ`, the margin
  `δ_fp` is `δ`; `L_ε(d, λ)` is `TwoArm.revealValue d lam n`. -/
theorem Incognita.Statements.P001.twoArm_minorant_exact
    (d lam : ℝ) (hd : 0 < d) (hlam : 0 < lam) (n : ℕ) (hn : 2 ≤ n)
    (umax h : ℝ) (hh : 0 < h) (humax : 0 < umax) (N : ℕ) (hN : (N : ℝ) = 2 * umax / h)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    Incognita.StochasticBandits.TwoArm.minorantOutput d lam n umax h N δ ≤
      Incognita.StochasticBandits.TwoArm.revealValue d lam n := by
  sorry
