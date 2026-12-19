/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:price`(ii): an anytime learner with the constant `B Δ_a^{-p}` needs `c ≥ -1/2 - p`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:price`(ii)] For the Gaussian family, `K ≥ 2` and `p ≥ 0`: if an anytime
learner is in the class `𝒞_{T₀}(c, p, B)` (the bound at every round `t ≥ T₀`) for some `B ≥ 0` and
`T₀ ≥ 3`, then `c ≥ -1/2 - p`. Equivalently: for `c < -1/2 - p`, `B ≥ 0` and `T₀ ≥ 3`, the anytime
class `𝒞_{T₀}(c, p, B)` is empty.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4 and 7):
* The statement is the contrapositive of the paper's implication, in the form of `thm:main`'s
  "`𝒰_c^any = ∅`" (`uniformClassAnytime_eq_empty`).
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons); the anytime learner is one `Algorithm Unit α ℝ`.
* The anytime class `𝒞_{T₀}(c, p, B)` is `polyConstClassAnytime T₀ c p B` (Definition `def:price`,
  fixed to the Gaussian family `expFamilyBandit (gaussianReal 0 1) θ`, `θ ∈ ℝ^K`); the ranges
  `p ≥ 0`, `B ≥ 0`, `T₀ ≥ 3` of the paper are hypotheses. -/
theorem Incognita.Statements.P009.polyConstClassAnytime_eq_empty :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ p : ℝ, 0 ≤ p → ∀ c : ℝ, c < -1 / 2 - p →
      ∀ B : ℝ, 0 ≤ B → ∀ T₀ : ℕ, 3 ≤ T₀ →
        Incognita.StochasticBandits.polyConstClassAnytime (α := α) T₀ c p B = ∅ := by
  sorry
