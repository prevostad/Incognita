/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `prop:dual`(iii): the dual set

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:dual`(iii)] Let `κ > 1`. `Λ` is a compact convex subset of
`[-κ^{-1/2}, κ^{-1/2}] × [0, 1/(κ(κ - 1))]` with non-empty interior, and
`Λ = {(λ₁, λ₂) : 0 ≤ λ₂ ≤ 1/(κ(κ - 1)), |λ₁| ≤ L(λ₂)}`.

Differences of form with the paper:
* `λ = (λ₁, λ₂)` is a pair `lam : ℝ × ℝ` (`lam.1`, `lam.2`), with the product topology of `ℝ × ℝ`
  (the topology of `ℝ²`); `Λ` is `kurtDualSet κ` and `L` is `kurtDualHalfWidth κ`.
* `κ^{-1/2}` is `(√κ)⁻¹`. -/
theorem Incognita.Statements.P005.dual_set {κ : ℝ} (hκ : 1 < κ) :
    IsCompact (Incognita.StochasticBandits.kurtDualSet κ) ∧
      Convex ℝ (Incognita.StochasticBandits.kurtDualSet κ) ∧
      Incognita.StochasticBandits.kurtDualSet κ ⊆
        Set.Icc (-(√κ)⁻¹) (√κ)⁻¹ ×ˢ Set.Icc 0 (1 / (κ * (κ - 1))) ∧
      (interior (Incognita.StochasticBandits.kurtDualSet κ)).Nonempty ∧
      Incognita.StochasticBandits.kurtDualSet κ =
        {lam : ℝ × ℝ | 0 ≤ lam.2 ∧ lam.2 ≤ 1 / (κ * (κ - 1)) ∧
          |lam.1| ≤ Incognita.StochasticBandits.kurtDualHalfWidth κ lam.2} := by
  sorry
