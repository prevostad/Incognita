/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:twolevel`(ii): without alternatives at the boundary, `C_x = x C`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:twolevel`(ii)] Let `Θ` satisfy Assumption `ass:class`, `θ ∈ Θ` and
`x ∈ [1, ∞)`. If `∂Λ(θ)` is empty, in particular if `Θ` is finite, then `C_x(θ) = x C(θ)`.

Differences of form with the paper: those of `Incognita.Statements.P012.twoLevelConstant_bounds`.
"`∂Λ(θ)` is empty, in particular if `Θ` is finite" is the hypothesis
`boundaryAlternatives Θ θ = ∅ ∨ Θ.Finite`, so that both cases of the item are stated. -/
theorem Incognita.Statements.P012.twoLevelConstant_eq_of_boundary_empty {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) {x : ℝ} (hx : 1 ≤ x)
    (hempty : Incognita.BatchedBandits.boundaryAlternatives Θ θ = ∅ ∨ Θ.Finite) :
    Incognita.BatchedBandits.twoLevelConstant Θ x θ =
      ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ θ := by
  sorry
