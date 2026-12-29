/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LocalGame
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # P017, `lem:optspider`: an optimal spider uses only the most informative arms -/

@[expose] public section

/-- [INC-P017, Lemma `lem:optspider`] Let `R` be a spider such that `Γ_r(R) = max_{𝒲_J} Γ_r` for
every `r ∈ (0, 1]`. Then: (i) almost surely, the set `{s : χ(s) ∈ ℝ w}` has Lebesgue measure `0`;
(ii) `w_j ≥ 0` for all `j`, and `w_j > 0` for at least two arms `j`; (iii) if `w_j > 0`, then
`|v_j| = max_k |v_k|`, and `ω_j(r) > 0` almost surely for all `r > 0`.

Differences of form with the paper:

* The set `J` of at least two arms is a type `α` with `[Fintype α] [Nontrivial α]` and
  `[DecidableEq α]`; `𝒲_J` is `LimitGame.IsLimitPolicy α`.
* The vectors `(v_j)` are an affinely independent family in a real inner product space `E`, of any
  dimension; the paper's space is Euclidean.
* `w` is the vector of the weights, `LimitGame.IsLocalWeights v w` (Definition `def:local`), and `R`
  is a spider, `LimitGame.IsSpider v w R` (Definition `def:spider`). `(χ, ω)` is the point `p` of
  `LimitGame.Omega α`, and `ℝ w` is `Submodule.span ℝ {w}`.
* `Γ_r(R) = max_{𝒲_J} Γ_r` is said by its meaning: `Γ_r(R') ≤ Γ_r(R)` for every `R' ∈ 𝒲_J`. In the
  same way, `|v_j| = max_k |v_k|` is `|v_k| ≤ |v_j|` for every `k`.
* In (iii), the event of probability `1` is the same for all `r`. This is equivalent to the paper's
  sentence with one event for each `r`, since the clocks are nondecreasing. -/
theorem Incognita.Statements.P017.optspider
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : α → E} (hv : AffineIndependent ℝ v) {w : α → ℝ}
    (hw : Incognita.StochasticBandits.LimitGame.IsLocalWeights v w)
    {R : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hR : Incognita.StochasticBandits.LimitGame.IsSpider v w R)
    (hmax : ∀ r : unitInterval, 0 < r →
      ∀ R' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α R' →
          Incognita.StochasticBandits.LimitGame.localPayoff v r R' ≤
            Incognita.StochasticBandits.LimitGame.localPayoff v r R) :
    (∀ᵐ p ∂R, MeasureTheory.volume {s : unitInterval | p.1 s ∈ Submodule.span ℝ {w}} = 0) ∧
    ((∀ j : α, 0 ≤ w j) ∧ ∃ j k : α, j ≠ k ∧ 0 < w j ∧ 0 < w k) ∧
    ∀ j : α, 0 < w j → (∀ k : α, ‖v k‖ ≤ ‖v j‖) ∧
      ∀ᵐ p ∂R, ∀ r : unitInterval, 0 < r → 0 < p.2 r j := by
  sorry
