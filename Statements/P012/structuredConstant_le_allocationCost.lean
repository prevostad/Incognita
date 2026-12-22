/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:chernoff`(iv): the cost of a covering allocation bounds the structured constant

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:chernoff`(iv), the bound; Theorem `thm:main`(iii), first claim] Let `Θ`
satisfy Assumption `ass:class` and be finite. Every covering allocation `w` for `Θ` satisfies
`C(θ) ≤ c_w(θ) < ∞` for every `θ ∈ Θ`.

Differences of form with the paper: those common to the frozen statements of P012, listed in the
docstring of `Incognita.Statements.P012.boundary_le_structured` (arms, Assumption `ass:class` as
`IsStructuredClass Θ`, `C(θ)` as `structuredConstant Θ θ ∈ ℝ≥0∞`). A covering allocation is
`w : α → ℝ≥0` with `IsCovering Θ w`; its cost `c_w(θ)` is the real `allocationCost w θ`, compared
with `C(θ)` through `ENNReal.ofReal` (the cost is `≥ 0`, gaps being `≥ 0`); `c_w(θ) < ∞` holds
because the cost is a real number, and is not written. In Theorem `thm:main`(iii) this claim is
made under the hypotheses of the theorem (a margin `ε > 0`, `x ≥ 1`, a grid with ratio limit `x`),
which it does not use: they are omitted. The laws `P, Q` and the order `s` of the preamble of
Lemma `lem:chernoff` do not occur in this item and are omitted. -/
theorem Incognita.Statements.P012.structuredConstant_le_allocationCost {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) (hfin : Θ.Finite)
    {w : α → NNReal} (hw : Incognita.BatchedBandits.IsCovering Θ w)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) :
    Incognita.BatchedBandits.structuredConstant Θ θ ≤
      ENNReal.ofReal (Incognita.BatchedBandits.allocationCost w θ) := by
  sorry
