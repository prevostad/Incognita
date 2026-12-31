/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `prop:regular`(ii): regular pairs of a one-parameter family

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal

/-- [INC-P019, Proposition `prop:regular`(ii)] Let `F = {P_θ : θ ∈ Θ}` be a class, for an open
interval `Θ`, such that `θ ↦ m(P_θ)` is continuous and strictly increasing on `Θ`,
`(θ, θ') ↦ KL(P_θ, P_θ')` is finite and continuous on `Θ × Θ`, and non-decreasing in `θ'` on
`{θ' ≥ θ}`. Let `P_θ ∈ F` and `u > m(P_θ)` with `u = m(P_ϑ)` for some `ϑ ∈ Θ`. Then `(P_θ, u)` is
regular in `F` and `𝒦(P_θ, u) = KL(P_θ, P_ϑ)`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* An open interval, bounded or not, is an open order-connected set. It is not empty, since
  `θ ∈ Θ`.
* The family is a function `p` on `ℝ`, of which only the values on `Θ` are used. The element `P` of
  `F` is written `p θ`, and `u` is written `(p ϑ)[id]`. -/
theorem Incognita.Statements.P019.regular_family {Θ : Set ℝ} (hΘ : IsOpen Θ)
    (hΘ' : Θ.OrdConnected) {p : ℝ → Measure ℝ} (hF : IsLawClass (p '' Θ))
    (hcont : ContinuousOn (fun θ ↦ (p θ)[id]) Θ) (hmono : StrictMonoOn (fun θ ↦ (p θ)[id]) Θ)
    (hfin : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, InformationTheory.klDiv (p θ) (p θ') ≠ ∞)
    (hkl : ContinuousOn (fun q : ℝ × ℝ ↦ InformationTheory.klDiv (p q.1) (p q.2)) (Θ ×ˢ Θ))
    (hkl' : ∀ θ ∈ Θ, MonotoneOn (fun θ' ↦ InformationTheory.klDiv (p θ) (p θ')) (Θ ∩ Set.Ici θ))
    {θ ϑ : ℝ} (hθ : θ ∈ Θ) (hϑ : ϑ ∈ Θ) (hu : (p θ)[id] < (p ϑ)[id]) :
    IsRegularPair (p '' Θ) (p θ) (p ϑ)[id] ∧
      LMLExplore.Bandits.dInf (p '' Θ) (p θ) (p ϑ)[id] =
        InformationTheory.klDiv (p θ) (p ϑ) := by
  sorry
