/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TieWindows
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # P017, `lem:follow`: a policy that is good at all times follows the leader -/

@[expose] public section

/-- [INC-P017, Lemma `lem:follow`] Under Assumption `ass:good`, for almost every `t ∈ (0, 1)`,
`Q`-almost surely, the derivatives `τ_k'(t)` exist, and `τ_k'(t) = 0` for every `k ∉ L(st(t))`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* Assumption `ass:good` is `LimitGame.IsGoodPolicy α Q`, and `ρ` is any measure given by Lemma
  `lem:prior`, `LimitGame.IsLeastFavourableLimit α ρ` (the paper fixes one after that lemma). No
  policy satisfies `ass:good`, by Theorem `thm:strict`; the lemma is a step of its proof by
  contradiction and is frozen as printed, without a satisfiability witness.
* "Almost every `t ∈ (0, 1)`" is for the Lebesgue measure of `[0, 1]`, for which the end points are
  negligible. The derivative at `t` is that of `r ↦ τ_k(r)` extended to `ℝ` by its values at `0` and
  `1` (`Set.IccExtend`); at `t ∈ (0, 1)` the extension changes nothing.
* `L(st(t))` is `LimitGame.leaders ρ (LimitGame.pathState t ω)` (Definition `def:leaders`). -/
theorem Incognita.Statements.P017.follow
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ) :
    ∀ᵐ t : unitInterval, ∀ᵐ ω ∂Q, ∃ d : α → ℝ,
      (∀ k, HasDerivAt (Set.IccExtend zero_le_one fun r : unitInterval ↦ ω.2 r k) (d k) (t : ℝ)) ∧
      ∀ k, k ∉ Incognita.StochasticBandits.LimitGame.leaders ρ
        (Incognita.StochasticBandits.LimitGame.pathState t ω) → d k = 0 := by
  sorry
