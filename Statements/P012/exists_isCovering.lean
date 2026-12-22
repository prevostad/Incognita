/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:chernoff`(iv): a finite class has a covering allocation

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:chernoff`(iv), existence] Let `Θ` satisfy Assumption `ass:class`. If `Θ`
is finite, a covering allocation for `Θ` exists.

Differences of form with the paper: those common to the frozen statements of P012, listed in the
docstring of `Incognita.Statements.P012.boundary_le_structured` (arms, Assumption `ass:class` as
`IsStructuredClass Θ`, `a⋆(θ) = bestArm θ`). A covering allocation is `w : α → ℝ≥0` with
`IsCovering Θ w` (Definition `def:covering`). The laws `P, Q` and the order `s` of the lemma's
preamble do not occur in this item and are omitted. The lemma's context ("`Θ` satisfying
Assumption `ass:class`", the setting of Definition `def:covering`) is the hypothesis `hΘ`. -/
theorem Incognita.Statements.P012.exists_isCovering {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) (hfin : Θ.Finite) :
    ∃ w : α → NNReal, Incognita.BatchedBandits.IsCovering Θ w := by
  sorry
