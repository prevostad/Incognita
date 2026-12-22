/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:path`: a condition for `C_∂ = C`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:path`] Let `Θ` satisfy Assumption `ass:class` and `θ ∈ Θ`. Assume that
for every confusing instance `λ ∈ Λ(θ)` there is an alternative at the boundary `λ⁰ ∈ ∂Λ(θ)` with
`KL(θ_b, λ⁰_b) ≤ KL(θ_b, λ_b)` for every arm `b`. Then `C_∂(θ) = C(θ)`.

Differences of form with the paper: those common to the frozen statements of P012, listed in the
docstring of `Incognita.Statements.P012.boundary_le_structured` (arms, Assumption `ass:class` as
`IsStructuredClass Θ`, `a⋆(θ) = bestArm θ`, constants in `ℝ≥0∞`). `Λ(θ)` is `confusing Θ θ`,
`∂Λ(θ)` is `boundaryAlternatives Θ θ`, `KL` is Mathlib's `klDiv` (in `ℝ≥0∞`). -/
theorem Incognita.Statements.P012.boundary_eq_structured_of_path {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ)
    (hpath : ∀ l ∈ Incognita.BatchedBandits.confusing Θ θ,
      ∃ l0 ∈ Incognita.BatchedBandits.boundaryAlternatives Θ θ,
        ∀ b, InformationTheory.klDiv (θ b) (l0 b) ≤ InformationTheory.klDiv (θ b) (l b)) :
    Incognita.BatchedBandits.boundaryConstant Θ θ =
      Incognita.BatchedBandits.structuredConstant Θ θ := by
  sorry
