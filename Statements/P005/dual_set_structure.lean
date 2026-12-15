/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:lambda`: the dual set

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:lambda`(a); Lemma `lem:lambda`(b); Lemma `lem:lambda`(c);
Lemma `lem:lambda`(d)] Let `κ > 1`.
(a) `Λ` is closed and convex, and it is contained in the rectangle
`[-κ^{-1/2}, κ^{-1/2}] × [0, 1/(κ(κ - 1))]`; hence it is compact.
(b) `Λ = {(λ₁, λ₂) : 0 ≤ λ₂ ≤ 1/(κ(κ - 1)), |λ₁| ≤ L(λ₂)}`, and `L` is concave and positive on
`(0, 1/(κ(κ - 1)))`; hence `Λ` has non-empty interior.
(c) For every `λ ∈ int Λ`: `λ₂ > 0` and `inf_{y ∈ ℝ} h_λ(y) > 0`.
(d) `C_Λ := sup_{λ ∈ Λ, y ∈ ℝ} h_λ(y)/(1 + y⁴) < ∞`.

Differences of form with the paper:
* `λ = (λ₁, λ₂)` is a pair `lam : ℝ × ℝ`, with the topology of `ℝ × ℝ`; `Λ` is `kurtDualSet κ`,
  `L` is `kurtDualHalfWidth κ`, `h_λ` is `kurtDualIntegrand κ λ`; `κ^{-1/2}` is `(√κ)⁻¹`.
* The four items are the four conjuncts, in order.
* `inf_y h_λ(y) > 0` is: some `ε > 0` has `ε ≤ h_λ(y)` for every `y`; `C_Λ < ∞` is: some real `C`
  bounds `h_λ(y)/(1 + y⁴)` for every `λ ∈ Λ` and every `y` (`Λ` is non-empty). -/
theorem Incognita.Statements.P005.dual_set_structure {κ : ℝ} (hκ : 1 < κ) :
    (IsClosed (Incognita.StochasticBandits.kurtDualSet κ) ∧
      Convex ℝ (Incognita.StochasticBandits.kurtDualSet κ) ∧
      Incognita.StochasticBandits.kurtDualSet κ ⊆
        Set.Icc (-(√κ)⁻¹) (√κ)⁻¹ ×ˢ Set.Icc 0 (1 / (κ * (κ - 1))) ∧
      IsCompact (Incognita.StochasticBandits.kurtDualSet κ)) ∧
    (Incognita.StochasticBandits.kurtDualSet κ =
        {lam : ℝ × ℝ | 0 ≤ lam.2 ∧ lam.2 ≤ 1 / (κ * (κ - 1)) ∧
          |lam.1| ≤ Incognita.StochasticBandits.kurtDualHalfWidth κ lam.2} ∧
      ConcaveOn ℝ (Set.Ioo 0 (1 / (κ * (κ - 1))))
        (Incognita.StochasticBandits.kurtDualHalfWidth κ) ∧
      (∀ t ∈ Set.Ioo 0 (1 / (κ * (κ - 1))), 0 < Incognita.StochasticBandits.kurtDualHalfWidth κ t) ∧
      (interior (Incognita.StochasticBandits.kurtDualSet κ)).Nonempty) ∧
    (∀ lam ∈ interior (Incognita.StochasticBandits.kurtDualSet κ), 0 < lam.2 ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ, ε ≤ Incognita.StochasticBandits.kurtDualIntegrand κ lam y) ∧
    ∃ C : ℝ, ∀ lam ∈ Incognita.StochasticBandits.kurtDualSet κ, ∀ y : ℝ,
      Incognita.StochasticBandits.kurtDualIntegrand κ lam y / (1 + y ^ 4) ≤ C := by
  sorry
