/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:twolevel`(iii): when `C_∂ = C`, `C_x = x² C`; and `C_1 = C`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:twolevel`(iii)] Let `Θ` satisfy Assumption `ass:class`, `θ ∈ Θ` and
`x ∈ [1, ∞)`. If `C_∂(θ) = C(θ)`, then `C_x(θ) = x² C(θ)`; and `C_1(θ) = C(θ)`.

Differences of form with the paper: those of `Incognita.Statements.P012.twoLevelConstant_bounds`.
The two claims of the item are the two sides of the conjunction; the second does not depend on
`C_∂(θ) = C(θ)`. -/
theorem Incognita.Statements.P012.twoLevelConstant_eq_of_boundary_eq {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) {x : ℝ} (hx : 1 ≤ x) :
    (Incognita.BatchedBandits.boundaryConstant Θ θ =
        Incognita.BatchedBandits.structuredConstant Θ θ →
      Incognita.BatchedBandits.twoLevelConstant Θ x θ =
        ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ) ∧
    Incognita.BatchedBandits.twoLevelConstant Θ 1 θ =
      Incognita.BatchedBandits.structuredConstant Θ θ := by
  sorry
