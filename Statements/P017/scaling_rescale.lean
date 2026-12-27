/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame

/-! # P017, `lem:scaling`(i): the rescaled policies and their risk -/

@[expose] public section

/-- [INC-P017, Lemma `lem:scaling`(i)] If `Q ∈ 𝒲_∞` and `t > 0`, or `Q ∈ 𝒲` and `t ∈ (0, 1]`, then
`Q^{[t]} ∈ 𝒲`, and `r_t(Q, h) = √t r_1(Q^{[t]}, √t h)` for every `h ∈ ℝ^K`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the paper's convention) and
  `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* The two cases are two claims: `𝒲_∞` is `LimitGame.IsHalfLinePolicy α`, with
  `Q^{[t]} = rescaleHalfLine α t Q`, and `𝒲` is `LimitGame.IsLimitPolicy α`, with
  `Q^{[t]} = rescaleUnit α t Q` (Definition `def:rescaled`).
* `r_t(Q, h)` is `LimitGame.riskAt Q h t`, and `r_1` on `𝒲` is P001's `LimitGame.risk`, equal to
  `riskAt` at `1` by definition; they are in `[0, ∞]`. -/
theorem Incognita.Statements.P017.scaling_rescale
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    (∀ (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α))
      (t : NNReal), Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q → 0 < t →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
          (Incognita.StochasticBandits.LimitGame.rescaleHalfLine α t Q) ∧
        ∀ h : α → ℝ, Incognita.StochasticBandits.LimitGame.riskAt Q h t =
          ENNReal.ofReal (Real.sqrt t) * Incognita.StochasticBandits.LimitGame.risk α
            (Incognita.StochasticBandits.LimitGame.rescaleHalfLine α t Q)
            (Real.sqrt t • h)) ∧
    ∀ (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
      (t : unitInterval), Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q → 0 < t →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
          (Incognita.StochasticBandits.LimitGame.rescaleUnit α t Q) ∧
        ∀ h : α → ℝ, Incognita.StochasticBandits.LimitGame.riskAt Q h t =
          ENNReal.ofReal (Real.sqrt (t : ℝ)) * Incognita.StochasticBandits.LimitGame.risk α
            (Incognita.StochasticBandits.LimitGame.rescaleUnit α t Q)
            (Real.sqrt (t : ℝ) • h) := by
  sorry
