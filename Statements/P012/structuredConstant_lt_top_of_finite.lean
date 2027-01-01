/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, after `prop:lower`: `C(θ)` is finite when there are finitely many confusing instances

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`), for the entry
SC7 of its `statement-corrections.md`; its docstring gives the statement in words and every
difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Proposition `prop:lower`, the finiteness of `C(θ)` in the text after it] Let
`Θ ⊆ 𝒫` satisfy Assumption `ass:class` (finite or not) and let `θ ∈ Θ`. If `Λ(θ)` is finite, then
`C(θ)` is finite.

Differences of form with the paper: those common to the frozen statements of P012, listed in the
docstring of `Incognita.Statements.P012.boundary_le_structured` (arms, Assumption `ass:class` as
`IsStructuredClass Θ`, `C(θ)` as `structuredConstant Θ θ ∈ ℝ≥0∞`). `Λ(θ)` is `confusing Θ θ`, and
"finite" for `C(θ)` is `< ∞`. The reason that the paper gives ("each `λ ∈ Λ(θ)` differs from `θ` on
some arm, whose divergence is positive") is a step of the proof, not a conclusion. -/
theorem Incognita.Statements.P012.structuredConstant_lt_top_of_finite {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ)
    (hfin : (Incognita.BatchedBandits.confusing Θ θ).Finite) :
    Incognita.BatchedBandits.structuredConstant Θ θ < ⊤ := by
  sorry
