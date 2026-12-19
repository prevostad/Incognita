/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:price`(i): a class with the constant `B Δ_a^{-p}` needs `c ≥ -3/2 - p`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:price`(i)] For the Gaussian family, `K ≥ 2` and `p ≥ 0`: if a
horizon-dependent learner is in the class `𝒞_{T₀}(c, p, B)` for some `B ≥ 0` and `T₀ ≥ 3`, then
`c ≥ -3/2 - p`. Equivalently: for `c < -3/2 - p`, `B ≥ 0` and `T₀ ≥ 3`, the class `𝒞_{T₀}(c, p, B)`
is empty.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4 and 7):
* The statement is the contrapositive of the paper's implication, in the form of `thm:main`'s
  "`𝒰_c = ∅`" (`uniformClass_eq_empty`): "no learner is in `𝒞_{T₀}(c, p, B)` when `c < -3/2 - p`"
  is "every learner of `𝒞_{T₀}(c, p, B)` has `c ≥ -3/2 - p`".
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons); a horizon-dependent learner is `π : ℕ → Algorithm Unit α ℝ`, `π T` used at the
  horizon `T`.
* `𝒞_{T₀}(c, p, B)` is `polyConstClass T₀ c p B` (Definition `def:price`, fixed to the Gaussian
  family `expFamilyBandit (gaussianReal 0 1) θ`, `θ ∈ ℝ^K`); the ranges `p ≥ 0`, `B ≥ 0`, `T₀ ≥ 3`
  of the paper are hypotheses. -/
theorem Incognita.Statements.P009.polyConstClass_eq_empty :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ p : ℝ, 0 ≤ p → ∀ c : ℝ, c < -3 / 2 - p →
      ∀ B : ℝ, 0 ≤ B → ∀ T₀ : ℕ, 3 ≤ T₀ →
        Incognita.StochasticBandits.polyConstClass (α := α) T₀ c p B = ∅ := by
  sorry
