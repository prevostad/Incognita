/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:twolevel`(iv): `C_∂(θ) > 0` when `θ` has an alternative at the boundary

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:twolevel`(iv)] Let `Θ` satisfy Assumption `ass:class` and `θ ∈ Θ`. If
`∂Λ(θ)` is not empty, then `C_∂(θ) > 0`.

Differences of form with the paper: those of the class, listed in the docstring of
`Incognita.Statements.P012.boundary_le_structured`. The number `x` of the preamble of the lemma does
not occur in this item and is omitted. `C_∂(θ)` is in `ℝ≥0∞`. -/
theorem Incognita.Statements.P012.boundaryConstant_pos {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ)
    (hne : (Incognita.BatchedBandits.boundaryAlternatives Θ θ).Nonempty) :
    0 < Incognita.BatchedBandits.boundaryConstant Θ θ := by
  sorry
