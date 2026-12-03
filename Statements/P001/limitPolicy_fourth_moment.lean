/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # P001, `lem:g-compact`(ii): fourth moments of the increments

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-compact`(ii)] There is a universal constant `C₄` such that
`E_Q[(X_k(t) - X_k(u))⁴] ≤ C₄ (t - u)²` for every limit policy `Q`, every arm `k` and every
`u ≤ t`.

Differences of form with the paper:

* "Universal": `C₄` is chosen before the arms, so it does not depend on `K`. The arms are any
  type `α : Type u` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; the statement is universe-polymorphic in `u`.
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`); times are in
  `unitInterval`.
* The expectation is a Bochner integral; the statement also asserts that the fourth power is
  integrable, which the paper's finite bound on the expectation of a nonnegative variable
  contains. -/
theorem Incognita.Statements.P001.limitPolicy_fourth_moment.{w} :
    ∃ C₄ : ℝ, ∀ (α : Type w) [Fintype α] [Nontrivial α] [DecidableEq α]
      (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      ∀ (k : α) (u t : unitInterval), u ≤ t →
        MeasureTheory.Integrable (fun ω ↦ (ω.1 t k - ω.1 u k) ^ 4) Q ∧
          ∫ ω, (ω.1 t k - ω.1 u k) ^ 4 ∂Q ≤ C₄ * ((t : ℝ) - u) ^ 2 := by
  sorry
