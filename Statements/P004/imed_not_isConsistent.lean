/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED

/-! # P004, `cor:pareto`(a): IMED is not consistent on `𝒮_{1+p}` with two arms, `p ∈ (0, 1)`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Corollary `cor:pareto`(a), not consistent] For every `p ∈ (0, 1)`, IMED, with any
tie rule, is not consistent on `𝒮_{1+p}` with two arms.

Differences of form with the paper:
* "Two arms" is a type `α` with two distinct arms `a₁ ≠ a₂` and no other, with
  `[Finite α] [DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* IMED with any tie rule is `IsIMED alg` (Definition `def:imed`). `𝒮_{1+p}^α` is
  `productClass (fun _ ↦ semiBoundedMomentLaws (1 + p))`, and consistency is LMLExplore's
  `IsConsistent` (Definition `def:classes`). -/
theorem Incognita.Statements.P004.imed_not_isConsistent {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    ¬ LMLExplore.Bandits.IsConsistent alg
      (Incognita.StochasticBandits.productClass fun _ : α ↦
        Incognita.StochasticBandits.semiBoundedMomentLaws (1 + p)) := by
  sorry
