/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # P009, `lem:mixture`, last sentence: the constants of the Gaussian family

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:mixture`, last sentence] For the Gaussian family `r = 1`,
`c_E(1) ≥ 2.5 · 10⁻⁵` and `c'_E(1) ≥ 4.0 · 10⁻⁹`, where `c_E(r) = κ₀ e^{-5r} / √r`,
`κ₀ = 3 e^{-3.5} / (4 · 2.4 · √(2π))` and `c'_E(r) = 0.0526 e^{-10.98 - 4.2r} / (r (1 + 2r)^{1.1})`.

Differences of form with the paper: the constants are written out at `r = 1` (the formulas of
`mixture_lower` and `mixture_lower_localized`); "`r = 1` for the Gaussian family" (`ψ'' = 1`) is
not part of the statement. -/
theorem Incognita.Statements.P009.mixture_constants_gaussian :
    let r : ℝ := 1
    let κ₀ := 3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi))
    let cE := κ₀ * Real.exp (-(5 * r)) / √r
    let cE' := 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ))
    2.5e-5 ≤ cE ∧ 4.0e-9 ≤ cE' := by
  sorry
