/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TieWindows
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # P017, `lem:oneleader`: there is almost always one leader -/

@[expose] public section

/-- [INC-P017, Lemma `lem:oneleader`] Under Assumption `ass:good`, for almost every `u ∈ (0, 1)`,
`Q`-almost surely, `L(st(u))` has exactly one element.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* Assumption `ass:good` is `LimitGame.IsGoodPolicy α Q`, and `ρ` is any measure given by Lemma
  `lem:prior`, `LimitGame.IsLeastFavourableLimit α ρ` (the paper fixes one after that lemma). No
  policy satisfies `ass:good`, by Theorem `thm:strict`; the lemma is a step of its proof by
  contradiction and is frozen as printed, without a satisfiability witness.
* "Almost every `u ∈ (0, 1)`" is for the Lebesgue measure of `[0, 1]`, for which the end points are
  negligible. `L(st(u))` is `LimitGame.leaders ρ (LimitGame.pathState u ω)` (Definition
  `def:leaders`). -/
theorem Incognita.Statements.P017.one_leader
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ) :
    ∀ᵐ u : unitInterval, ∀ᵐ ω ∂Q, ∃ k,
      Incognita.StochasticBandits.LimitGame.leaders ρ
        (Incognita.StochasticBandits.LimitGame.pathState u ω) = {k} := by
  sorry
