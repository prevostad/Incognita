/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LocalGame
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # P017, `lem:spider`(iv): the payoff of a spider -/

@[expose] public section

/-- [INC-P017, Lemma `lem:spider`(iv)] Let `R` be a spider, and suppose that `w` is not one of the
`e_j`. There is a sign `θ ∈ {-1, 1}` such that, for all `r ∈ [0, 1]`, `Γ_r(R) = Υ G(r)`, with
`Υ = (θ / ∑_l |w_l|) ∑_j w_j |v_j - v̂|²` and `G(r) = ∫_0^r √(2 s / π) ds`.

Differences of form with the paper:

* The set `J` of at least two arms is a type `α` with `[Fintype α] [Nontrivial α]` and
  `[DecidableEq α]`; `𝒲_J` is `LimitGame.IsLimitPolicy α`, and `e_j` is `Pi.single j 1`.
* The vectors `(v_j)` are an affinely independent family in a real inner product space `E`, of any
  dimension; the paper's space is Euclidean.
* `w` is the vector of the weights, `LimitGame.IsLocalWeights v w` (Definition `def:local`), `v̂` is
  written `∑_l w_l v_l`, and `R` is a spider, `LimitGame.IsSpider v w R` (Definition `def:spider`).
  The payoff `Γ_r(R)` is `LimitGame.localPayoff v r R`, also at `r = 0`, where it is an integral
  over the empty set. -/
theorem Incognita.Statements.P017.spider_payoff
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : α → E} (hv : AffineIndependent ℝ v) {w : α → ℝ}
    (hw : Incognita.StochasticBandits.LimitGame.IsLocalWeights v w)
    (hne : ∀ j : α, w ≠ Pi.single j 1)
    {R : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hR : Incognita.StochasticBandits.LimitGame.IsSpider v w R) :
    ∃ θ : ℝ, (θ = -1 ∨ θ = 1) ∧ ∀ r : unitInterval,
      Incognita.StochasticBandits.LimitGame.localPayoff v r R =
        θ / (∑ l, |w l|) * (∑ j, w j * ‖v j - ∑ l, w l • v l‖ ^ 2) *
          ∫ s in (0 : ℝ)..r, Real.sqrt (2 * s / Real.pi) := by
  sorry
