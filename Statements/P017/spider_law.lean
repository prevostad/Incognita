/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LocalGame
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # P017, `lem:spider`(i)-(iii): the ties and the clocks of a spider -/

@[expose] public section

/-- [INC-P017, Lemma `lem:spider`, (i), (ii) and (iii)] Let `R` be a spider, and suppose that `w` is
not one of the `e_j`. Then: (i) almost surely, the set `{s : χ(s) ∈ ℝ w}` has Lebesgue measure `0`;
(ii) almost surely, for every `r > 0`, `ω_j(r) > 0` for all `j` with `w_j ≠ 0`, and `ω_j(r) = 0` for
all `j` with `w_j = 0`; (iii) `E_R[ω_j(r)] = π_j r` for all `j` and `r ∈ [0, 1]`, with
`π_j = |w_j| / ∑_l |w_l|`.

Differences of form with the paper:

* The set `J` of at least two arms is a type `α` with `[Fintype α] [Nontrivial α]` and
  `[DecidableEq α]`; `𝒲_J` is `LimitGame.IsLimitPolicy α`, and `e_j` is `Pi.single j 1`.
* The vectors `(v_j)` are an affinely independent family in a real inner product space `E`, of any
  dimension; the paper's space is Euclidean.
* `w` is the vector of the weights, `LimitGame.IsLocalWeights v w` (Definition `def:local`), and `R`
  is a spider, `LimitGame.IsSpider v w R` (Definition `def:spider`). `(χ, ω)` is the point `p` of
  `LimitGame.Omega α`, and `ℝ w` is `Submodule.span ℝ {w}`. -/
theorem Incognita.Statements.P017.spider_law
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : α → E} (hv : AffineIndependent ℝ v) {w : α → ℝ}
    (hw : Incognita.StochasticBandits.LimitGame.IsLocalWeights v w)
    (hne : ∀ j : α, w ≠ Pi.single j 1)
    {R : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hR : Incognita.StochasticBandits.LimitGame.IsSpider v w R) :
    (∀ᵐ p ∂R, MeasureTheory.volume {s : unitInterval | p.1 s ∈ Submodule.span ℝ {w}} = 0) ∧
    (∀ᵐ p ∂R, ∀ r : unitInterval, 0 < r → ∀ j : α,
      (w j ≠ 0 → 0 < p.2 r j) ∧ (w j = 0 → p.2 r j = 0)) ∧
    ∀ (j : α) (r : unitInterval), ∫ p, p.2 r j ∂R = |w j| / (∑ l, |w l|) * r := by
  sorry
