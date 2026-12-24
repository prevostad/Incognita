/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitStacks

/-! # P003: size rules on the stacks with values in `[0,1]` and on the real stacks

Statement correction SC2 of [INC-P003]. The paper's source space `Ω'` has stacks with values in
`[0,1]`; the Lean source space `SourceSpace α` has real stacks. A map `N` on `Ω'` satisfies the
condition of def:size-rule there if and only if it is the restriction to `Ω'` of a size rule on the
real stacks. So the frozen statements about every size rule on the real stacks (thm:main (a),
prop:stopped-games (b)) speak of every size rule of the paper.

Form: `Ω'` is the subset `unitSourceSpace α` of `SourceSpace α`; `IsUnitSizeRule N` is def:size-rule
for `N : Ω' → ℕ^K`, with the σ-algebras `𝒢_n` of `Ω'` (the traces of those of the real stacks);
arms are a finite type `α` with `2 ≤ Fintype.card α` (the paper's `K ≥ 2`). The entry SC2 asks for
the implication from left to right (truncate the stacks to `[0,1]`); the converse says that a size
rule on the real stacks always restricts to a size rule of the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

namespace Incognita.Statements.P003

/-- [INC-P003, Theorem `thm:main`(a), the size rules of the paper; Proposition
`prop:stopped-games`(b), the size rules of the paper; Lemma `lem:lookahead`, the condition of a size
rule] A map on the stacks with values in `[0,1]` is a size rule there if and only if it is the
restriction of a size rule on the real stacks. -/
theorem isUnitSizeRule_iff_exists_isSizeRule {α : Type*} [Fintype α] (hK : 2 ≤ Fintype.card α)
    (N : unitSourceSpace α → α → ℕ) :
    IsUnitSizeRule N ↔
      ∃ N' : SourceSpace α → α → ℕ, IsSizeRule N' ∧ ∀ ω : unitSourceSpace α, N' ω = N ω := by
  sorry

end Incognita.Statements.P003
