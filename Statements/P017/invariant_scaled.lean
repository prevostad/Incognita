/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Incognita.StochasticBandits.PosteriorStates

/-! # P017, `lem:invariant`(iii): the Bayes risk at the horizon `t` -/

@[expose] public section

/-- [INC-P017, Lemma `lem:invariant`(iii)] For `t ∈ (0, 1]` and a finitely supported exchangeable
probability `ρ` on `S = {g | ∑_k g_k = 0}`, `∫ r_t(Q, g) ρ_t(dg) ≥ √t b(ρ)` for every `Q ∈ 𝒲^inv`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* "`ρ` as in (ii)": `ρ` is a probability, the complement of some finite set has measure `0`, and
  `LimitGame.IsExchangeablePrior ρ`.
* `𝒲^inv` is `LimitGame.IsInvariantPolicy α` (Definition `def:invariant`), `b(ρ)` and `ρ_t` are
  `LimitGame.invariantBayesValue α ρ` and `LimitGame.scaledPrior t ρ` (Definition `def:bayes`), and
  `r_t(Q, g)` is `LimitGame.riskAt Q g t` (Definition `def:risk`). The risks are in `[0, ∞]`, so the
  integral is a lower Lebesgue integral. -/
theorem Incognita.Statements.P017.invariant_scaled
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {t : unitInterval} (ht : 0 < t)
    {ρ : MeasureTheory.Measure (α → ℝ)} [MeasureTheory.IsProbabilityMeasure ρ]
    (hfin : ∃ F : Finset (α → ℝ), ρ (↑F)ᶜ = 0)
    (hρ : Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ)
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsInvariantPolicy α Q) :
    ENNReal.ofReal (Real.sqrt (t : ℝ)) *
        Incognita.StochasticBandits.LimitGame.invariantBayesValue α ρ ≤
      ∫⁻ g, Incognita.StochasticBandits.LimitGame.riskAt Q g t
        ∂Incognita.StochasticBandits.LimitGame.scaledPrior (t : ℝ) ρ := by
  sorry
