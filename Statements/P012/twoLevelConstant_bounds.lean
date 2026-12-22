/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:twolevel`(i): the two-level constant between `x C` and `x² C`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:twolevel`(i)] Let `Θ` satisfy Assumption `ass:class`, `θ ∈ Θ` and
`x ∈ [1, ∞)`. Then `max(x C(θ), x² C_∂(θ)) ≤ C_x(θ) ≤ x² C(θ)`.

Differences of form with the paper: those common to the frozen statements of P012, listed in the
docstring of `Incognita.Statements.P012.boundary_le_structured` (arms, Assumption `ass:class` as
`IsStructuredClass Θ`, `C(θ)` as `structuredConstant Θ θ`, `C_∂(θ)` as `boundaryConstant Θ θ`,
values in `ℝ≥0∞`). `C_x(θ)` is `twoLevelConstant Θ x θ`; `x` and `x²` multiply the constants as
`ENNReal.ofReal x` and `ENNReal.ofReal (x ^ 2)`. The paper's context (a class satisfying Assumption
`ass:class`, in which Definition `def:twolevel` is made) is the hypothesis `hΘ`. -/
theorem Incognita.Statements.P012.twoLevelConstant_bounds {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) {x : ℝ} (hx : 1 ≤ x) :
    max (ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ θ)
        (ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.boundaryConstant Θ θ) ≤
        Incognita.BatchedBandits.twoLevelConstant Θ x θ ∧
      Incognita.BatchedBandits.twoLevelConstant Θ x θ ≤
        ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ := by
  sorry
