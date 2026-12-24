/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:boundary`(ii): a finite class has no alternative at the boundary

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:boundary`(ii)] Let `Θ` satisfy Assumption `ass:class` and `θ ∈ Θ`. If
`Θ` is finite, then `∂Λ(θ)` is empty and `C_∂(θ) = 0`.

Differences of form with the paper: those common to the frozen statements of P012, listed in the
docstring of `Incognita.Statements.P012.boundary_le_structured` (arms, Assumption `ass:class` as
`IsStructuredClass Θ`, `a⋆(θ) = bestArm θ`, constants in `ℝ≥0∞`). `∂Λ(θ)` is
`boundaryAlternatives Θ θ`, whose members are families of laws of `𝓜` written as kernels
`Kernel α ℝ`; "`Θ` is finite" is `Θ.Finite`. -/
theorem Incognita.Statements.P012.boundary_of_finite {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) (hfin : Θ.Finite)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) :
    Incognita.BatchedBandits.boundaryAlternatives Θ θ = ∅ ∧
      Incognita.BatchedBandits.boundaryConstant Θ θ = 0 := by
  sorry
