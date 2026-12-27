/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame

/-! # P017, `prop:value`(i): the minima of the anytime game are attained -/

@[expose] public section

/-- [INC-P017, Proposition `prop:value`(i)] For every `K ≥ 2`, the minima that define `W_K` and
`W_K^η`, `η ∈ (0, 1]`, are attained.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`; `ℝ^K` is
  `α → ℝ`.
* `W_K` and `W_K^η` are `LimitGame.anytimeValue α` and `LimitGame.windowValue α η` (Definition
  `def:anytime`), infima in `[0, ∞]`. "Attained" says that some policy of `𝒲_∞`
  (`IsHalfLinePolicy`), or of `𝒲` (`IsLimitPolicy`), has a supremum equal to the infimum. -/
theorem Incognita.Statements.P017.value_attained
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    (∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α),
      Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q ∧
      ⨆ (t : NNReal) (_ : 0 < t), ⨆ h : α → ℝ,
          Incognita.StochasticBandits.LimitGame.riskAt Q h t / ENNReal.ofReal (Real.sqrt t) =
        Incognita.StochasticBandits.LimitGame.anytimeValue α) ∧
    ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ⨆ (t : unitInterval) (_ : η ≤ t), ⨆ h : α → ℝ,
            Incognita.StochasticBandits.LimitGame.riskAt Q h t /
              ENNReal.ofReal (Real.sqrt (t : ℝ)) =
          Incognita.StochasticBandits.LimitGame.windowValue α η := by
  sorry
