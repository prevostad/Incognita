/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TieWindows

/-! # P017, `lem:ends`: the clocks of the tied arms at the end of an excursion -/

@[expose] public section

/-- [INC-P017, Lemma `lem:ends`] Under Assumption `ass:good`, almost surely: (i) at least one
excursion ends before time `1`; (ii) if an excursion with leader `j` ends at `β < 1`, then `τ_j(β) ≠
τ_k(β)` for every `k ∈ L(st(β))` with `k ≠ j`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* Assumption `ass:good` is `LimitGame.IsGoodPolicy α Q`, and `ρ` is any measure given by Lemma
  `lem:prior`, `LimitGame.IsLeastFavourableLimit α ρ` (the paper fixes one after that lemma). No
  policy satisfies `ass:good`, by Theorem `thm:strict`; the lemma is a step of its proof by
  contradiction and is frozen as printed, without a satisfiability witness.
* `𝒪` is `LimitGame.oneLeaderTimes ρ ω` (Definition `def:excursion`). The excursion that contains
  `u ∈ 𝒪` is the connected component of `u` in `𝒪`, its leader is the only element of `L(st(u))`,
  and it ends at `LimitGame.excursionEnd ρ ω u`, the supremum of this component. -/
theorem Incognita.Statements.P017.ends
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ) :
    ∀ᵐ ω ∂Q,
      (∃ u ∈ Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω,
        Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u < 1) ∧
      ∀ u ∈ Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω, ∀ j,
        Incognita.StochasticBandits.LimitGame.leaders ρ
          (Incognita.StochasticBandits.LimitGame.pathState u ω) = {j} →
        Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u < 1 →
        ∀ k ∈ Incognita.StochasticBandits.LimitGame.leaders ρ
            (Incognita.StochasticBandits.LimitGame.pathState
            (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω), k ≠ j →
          ω.2 (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) j ≠
            ω.2 (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) k := by
  sorry
