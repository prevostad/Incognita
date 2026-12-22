/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # P009, `thm:lower`(i): the constant of the Gaussian family

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:lower`(i), last sentence] For the Gaussian family with `w₀ = 1`,
`C_LB ≤ 31`, where `C_LB = log (8 / c₁)`, `c₁ = c'_E(r) v₋ w₀² e^{-ι₀} / (64 √2 e⁴)`,
`ι₀ = v₊ w₀² / 2` and `c'_E(r) = 0.0526 e^{-10.98 - 4.2r} / (r (1 + 2r)^{1.1})`.

Differences of form with the paper: the constants are written out as in `lower_segment`, at
`v₋ = v₊ = r = 1` (`ψ'' = 1` for the Gaussian family; the witness of `lower_segment` checks that it
has these constants) and `w₀ = 1`. -/
theorem Incognita.Statements.P009.lower_constant_gaussian :
    let vm : ℝ := 1
    let vp : ℝ := 1
    let w₀ : ℝ := 1
    let r := vp / vm
    let ι₀ := vp * w₀ ^ 2 / 2
    let cE' := 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ))
    let c₁ := cE' * vm * w₀ ^ 2 * Real.exp (-ι₀) / (64 * √2 * Real.exp 4)
    Real.log (8 / c₁) ≤ 31 := by
  sorry
