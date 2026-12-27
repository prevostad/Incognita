/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Mathlib.NumberTheory.Real.GoldenRatio

/-! # P017, `prop:value`(iii): the anytime value against the value for a known horizon -/

@[expose] public section

/-- [INC-P017, Proposition `prop:value`(iii)] For every `K ≥ 2`,
`0 < V_K ≤ W_K ≤ φ^{5/2} V_K < ∞`, where `φ = (1 + √5)/2`, and `φ^{5/2} < 3.34`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* `V_K` and `W_K` are `LimitGame.value α` and `LimitGame.anytimeValue α` (Definitions `def:risk` and
  `def:anytime`), in `[0, ∞]`; `φ` is Mathlib's `Real.goldenRatio`, equal to `(1 + √5)/2` by
  definition, and `φ^{5/2}` is a real power, embedded by `ENNReal.ofReal`. -/
theorem Incognita.Statements.P017.value_bounds
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    0 < Incognita.StochasticBandits.LimitGame.value α ∧
      Incognita.StochasticBandits.LimitGame.value α ≤
        Incognita.StochasticBandits.LimitGame.anytimeValue α ∧
      Incognita.StochasticBandits.LimitGame.anytimeValue α ≤
        ENNReal.ofReal (Real.goldenRatio ^ (5 / 2 : ℝ)) *
          Incognita.StochasticBandits.LimitGame.value α ∧
      ENNReal.ofReal (Real.goldenRatio ^ (5 / 2 : ℝ)) *
          Incognita.StochasticBandits.LimitGame.value α < ⊤ ∧
      Real.goldenRatio ^ (5 / 2 : ℝ) < 3.34 := by
  sorry
