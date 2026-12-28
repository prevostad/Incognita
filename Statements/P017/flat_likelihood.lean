/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Incognita.StochasticBandits.PosteriorStates

/-! # P017, `lem:flat`(i), first claim: the likelihood when the average mean is unknown -/

@[expose] public section

/-- [INC-P017, Lemma `lem:flat`(i), first claim] Let `Q ∈ 𝒲^inv` and `u ∈ (0, 1]`. For every
`g ∈ ℝ^K` and every `𝒥_u`-measurable `φ ≥ 0`, `E_Q[ℓ_g(u) φ] = E_Q[Λ_g(u) φ]`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the paper's convention) and
  `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* `𝒲^inv`, `𝒥_u` and `Λ_g(u)` are `LimitGame.IsInvariantPolicy α`,
  `LimitGame.invariantFiltration α u` and `LimitGame.invariantLikelihood g u`
  (Definition `def:invariant`); `ℓ_g(u)` is `LimitGame.likelihoodAt g u` (Definition `def:risk`).
* `φ` has values in `[0, ∞]`, so it includes the nonnegative real functions of the paper, and the
  expectations are lower Lebesgue integrals. -/
theorem Incognita.Statements.P017.flat_likelihood
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsInvariantPolicy α Q)
    {u : unitInterval} (hu : 0 < u) (g : α → ℝ)
    {φ : Incognita.StochasticBandits.LimitGame.Omega α → ENNReal}
    (hφ : @Measurable _ _ (Incognita.StochasticBandits.LimitGame.invariantFiltration α u) _ φ) :
    ∫⁻ ω, ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.likelihoodAt g u ω) * φ ω ∂Q =
      ∫⁻ ω, ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.invariantLikelihood g u ω) *
        φ ω ∂Q := by
  sorry
