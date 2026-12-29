/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TieWindows

/-! # P017, `lem:minimal`: near a tie of minimal size, the limit is a spider -/

@[expose] public section

/-- [INC-P017, Lemma `lem:minimal`] Under Assumption `ass:good`, for `J ⊆ [K]` let `E_J` be the
event that some excursion ends at a time `β < 1` with `L(st(β)) = J`. Let `J` have the smallest
cardinal among the sets with `Q(E_J) > 0`. Let `s₀ = (y⁰, a⁰)` be a state with `|a⁰| < 1` and `L(s₀)
= J` such that, for every `δ > 0`, with positive probability some excursion ends at a time `β < 1`
with `L(st(β)) = J` and `|st(β) - s₀| < δ`. Then there are `ζ_i`, `u_i` and `F_i` as in Definition
`def:windows` such that every limit point of `(R_i)` is a spider of the local game at `s₀`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`.
* Assumption `ass:good` is `LimitGame.IsGoodPolicy α Q`, and `ρ` is any measure given by Lemma
  `lem:prior`, `LimitGame.IsLeastFavourableLimit α ρ` (the paper fixes one after that lemma). No
  policy satisfies `ass:good`, by Theorem `thm:strict`; the lemma is a step of its proof by
  contradiction and is frozen as printed, without a satisfiability witness.
* `𝒪` is `LimitGame.oneLeaderTimes ρ ω` (Definition `def:excursion`). The excursion that contains
  `u ∈ 𝒪` is the connected component of `u` in `𝒪`, its leader is the only element of `L(st(u))`,
  and it ends at `LimitGame.excursionEnd ρ ω u`, the supremum of this component.
* The sets `J` are `Finset`s. "Positive probability" is `0 < Q {ω | …}`, the outer measure of the
  set. `|st(β) - s₀|` is `LimitGame.stateDist`, the Euclidean distance.
* The windows are `LimitGame.IsTieWindows Q ρ s₀ J ζ u F` and a limit point of `(R_i)` is
  `LimitGame.IsWindowLimit Q ζ u F R`. The local game at `s₀` has the arms `J` and the vectors
  `LimitGame.stateVector ρ s₀ j`, `j ∈ J`. "`R` is a spider" of this game says that `R` pulls no
  arm outside `J` (almost surely their clocks are `0`), and that `R`, seen as a policy for the arms
  `J` by `LimitGame.restrictArms J`, is `LimitGame.IsSpider` for the weights `w` of the game; the
  weights exist and are unique, by Lemma `lem:affine`, and the statement is for every `w` with
  `LimitGame.IsLocalWeights`. -/
theorem Incognita.Statements.P017.minimal
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ)
    {J : Finset α}
    (hJ : 0 < Q {ω | ∃ u ∈ Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω,
      Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u < 1 ∧
      Incognita.StochasticBandits.LimitGame.leaders ρ
          (Incognita.StochasticBandits.LimitGame.pathState
        (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω) = J})
    (hmin : ∀ J' : Finset α,
      0 < Q {ω | ∃ u ∈ Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω,
        Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u < 1 ∧
        Incognita.StochasticBandits.LimitGame.leaders ρ
          (Incognita.StochasticBandits.LimitGame.pathState
          (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω) = J'} →
      J.card ≤ J'.card)
    {s₀ : (α → ℝ) × (α → ℝ)} (hs₀ : s₀ ∈ Incognita.StochasticBandits.LimitGame.stateSpace α)
    (hs₀' : ∑ k, s₀.2 k < 1)
    (hlead : Incognita.StochasticBandits.LimitGame.leaders ρ s₀ = J)
    (hnear : ∀ δ : ℝ, 0 < δ →
      0 < Q {ω | ∃ u ∈ Incognita.StochasticBandits.LimitGame.oneLeaderTimes ρ ω,
        Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u < 1 ∧
        Incognita.StochasticBandits.LimitGame.leaders ρ
          (Incognita.StochasticBandits.LimitGame.pathState
          (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω) = J ∧
        Incognita.StochasticBandits.LimitGame.stateDist
          (Incognita.StochasticBandits.LimitGame.pathState
          (Incognita.StochasticBandits.LimitGame.excursionEnd ρ ω u) ω) s₀ < δ}) :
    ∃ (ζ : ℕ → ℝ) (u : ℕ → unitInterval)
      (F : ℕ → Set (Incognita.StochasticBandits.LimitGame.Omega α)),
      Incognita.StochasticBandits.LimitGame.IsTieWindows Q ρ s₀ J ζ u F ∧
      ∀ R : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsWindowLimit Q ζ u F R →
        (∀ᵐ p ∂R, ∀ k, k ∉ J → ∀ r : unitInterval, p.2 r k = 0) ∧
        ∀ w : J → ℝ,
          Incognita.StochasticBandits.LimitGame.IsLocalWeights
            (fun j : J ↦ Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ j) w →
          Incognita.StochasticBandits.LimitGame.IsSpider
            (fun j : J ↦ Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ j) w
            (R.map (Incognita.StochasticBandits.LimitGame.restrictArms J)) := by
  sorry
