/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftFailures

/-! # P019, `lem:chain`(iii): the mean costs are non-decreasing

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Incognita.BatchedBandits

/-- [INC-P019, Lemma `lem:chain`(iii)] For two arms `c ≠ d`, `j ↦ ξ_j(c, d)` is non-decreasing on
the levels `j ≥ 1`.

The conventions are in the docstring of `Incognita.Statements.P019.chain_law`. `ξ_j(c, d)` is
`Lift.expectedCost box β₀ ν j c d`; the box is any learner for two arms and `ν` any instance. -/
theorem Incognita.Statements.P019.chain_cost_mono {α : Type*} [MeasurableSpace α]
    (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    {c d : α} (hcd : c ≠ d) :
    MonotoneOn (fun j ↦ Lift.expectedCost box β₀ ν j c d) (Set.Ici 1) := by
  sorry
