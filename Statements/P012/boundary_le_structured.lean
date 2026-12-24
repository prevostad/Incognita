/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:boundary`(i): the boundary constant is at most the structured constant

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:boundary`(i)] Let `Θ` satisfy Assumption `ass:class` and `θ ∈ Θ`. Then
`C_∂(θ) ≤ C(θ)`.

Differences of form with the paper (common to the frozen statements of P012):
* Arms: a finite type `α` (`Fintype α`) with `K = |α| ≥ 2` (`Nontrivial α`, which also gives the
  `Nonempty α` needed by `bestArm`); instances are kernels `Kernel α ℝ` (arm `b` has the law
  `θ b`).
* Assumption `ass:class` is `IsStructuredClass Θ`: `Θ ⊆ 𝒫` (`unitBandits α`) and every instance
  of `Θ` has a unique optimal arm (`0 < gap θ b` for every other arm `b`); the optimal arm `a⋆(θ)`
  is LML's `bestArm θ`.
* `C(θ)` is `structuredConstant Θ θ` (P007's Graves–Lai constant of the instances of `Θ` that keep
  the law of `a⋆(θ)`, whose alternatives are the confusing instances `Λ(θ)`) and `C_∂(θ)` is
  `boundaryConstant Θ θ`; both are values in `ℝ≥0∞`, with the paper's conventions `0 · ∞ = 0` and
  `inf ∅ = ∞`. `structuredConstant` lets the weights take the value `∞`, which does not change
  the infimum under Assumption `ass:class` (the weight of `a⋆(θ)` meets no constraint, an infinite
  weight on another arm costs `∞`; P007's `gravesLai_reduction`). -/
theorem Incognita.Statements.P012.boundary_le_structured {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) :
    Incognita.BatchedBandits.boundaryConstant Θ θ ≤
      Incognita.BatchedBandits.structuredConstant Θ θ := by
  sorry
