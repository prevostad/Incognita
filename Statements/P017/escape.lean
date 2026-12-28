/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.PosteriorStates

/-! # P017, `lem:escape`: the mass of the priors does not escape -/

@[expose] public section

/-- [INC-P017, Lemma `lem:escape`] Let `K ≥ 2` with `V_K > V_{K-1}`, where `V_1 := 0`, and let
`d := V_K - V_{K-1}`. There are `0 < α < β` and `c > 0` such that every finitely supported
exchangeable probability `ρ` on `S = {g | ∑_k g_k = 0}` with `b(ρ) ≥ V_K - d/4` satisfies
`ρ({g : α ≤ sp(g) ≤ β}) ≥ c`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`. The
  paper's constants `α < β` are `a < b`.
* `V_K` is P001's `LimitGame.value α` (Definition `def:risk`), in `[0, ∞]`, and `V_{K-1}` is the
  value for the arms `Fin (|α| - 1)`: the value depends on the number of arms only, and for `K = 2`
  there is one arm, whose value is `0`, the paper's `V_1`.
* "Exchangeable on `S`" is `LimitGame.IsExchangeablePrior ρ`, and `b(ρ)` is
  `LimitGame.invariantBayesValue α ρ` (Definition `def:bayes`), in `[0, ∞]`. "Finitely supported"
  is: the complement of some finite set has measure `0`.
* `b(ρ) ≥ V_K - d/4` is written `V_K ≤ b(ρ) + d/4`. The difference `d` is that of `[0, ∞]`; it is
  the real one, since `V_{K-1} < V_K < ∞`.
* The spread `sp(g)` is `(⨆ k, g k) - ⨅ k, g k` (Definition `def:spread`). -/
theorem Incognita.Statements.P017.escape
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (hV : Incognita.StochasticBandits.LimitGame.value (Fin (Fintype.card α - 1)) <
      Incognita.StochasticBandits.LimitGame.value α) :
    ∃ a b c : ℝ, 0 < a ∧ a < b ∧ 0 < c ∧
      ∀ ρ : MeasureTheory.Measure (α → ℝ), MeasureTheory.IsProbabilityMeasure ρ →
        (∃ F : Finset (α → ℝ), ρ (↑F)ᶜ = 0) →
        Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ →
        Incognita.StochasticBandits.LimitGame.value α ≤
          Incognita.StochasticBandits.LimitGame.invariantBayesValue α ρ +
            (Incognita.StochasticBandits.LimitGame.value α -
              Incognita.StochasticBandits.LimitGame.value (Fin (Fintype.card α - 1))) / 4 →
        ENNReal.ofReal c ≤ ρ {g | a ≤ (⨆ k, g k) - ⨅ k, g k ∧ (⨆ k, g k) - ⨅ k, g k ≤ b} := by
  sorry
