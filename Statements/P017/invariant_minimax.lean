/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.PosteriorStates

/-! # P017, `lem:invariant`(ii): the value as a supremum over the priors -/

@[expose] public section

/-- [INC-P017, Lemma `lem:invariant`(ii)] `V_K = sup_ρ b(ρ)` over the finitely supported
exchangeable probabilities `ρ` on `S = {g | ∑_k g_k = 0}`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* `V_K` is P001's `LimitGame.value α` (Definition `def:risk`), and `b(ρ)` is
  `LimitGame.invariantBayesValue α ρ` (Definition `def:bayes`); the equality is in `[0, ∞]`.
* "Exchangeable on `S`" is `LimitGame.IsExchangeablePrior ρ`. "Finitely supported" is: the
  complement of some finite set has measure `0`, as in Lemma `lem:escape`. -/
theorem Incognita.Statements.P017.invariant_minimax
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.value α =
      ⨆ (ρ : MeasureTheory.Measure (α → ℝ)) (_ : MeasureTheory.IsProbabilityMeasure ρ)
        (_ : ∃ F : Finset (α → ℝ), ρ (↑F)ᶜ = 0)
        (_ : Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ),
        Incognita.StochasticBandits.LimitGame.invariantBayesValue α ρ := by
  sorry
