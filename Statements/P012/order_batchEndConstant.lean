/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `cor:order`: `x² C_∂(θ) ≤ C_x(θ) ≤ κ(θ) ≤ x² C_𝒫(θ)`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:order`, the bounds on `κ`] Let `Θ ⊆ 𝒫` satisfy Assumption
`ass:class`, `x ∈ [1, ∞)`, a grid with ratio limit `x`, and `θ ∈ Θ`. Then
`x² C_∂(θ) ≤ C_x(θ) ≤ κ(θ) ≤ x² C_𝒫(θ)`. In particular, if `C_∂(θ) > 0`, then
`C_∂(θ) ≤ κ(θ) / x² ≤ C_𝒫(θ)`: the optimal batch-end constant grows exactly as `x²`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`. `C_∂(θ)`, `C_x(θ)`,
`κ(θ)` and `C_𝒫(θ)` are `boundaryConstant Θ θ`, `twoLevelConstant Θ x θ`, `batchEndConstant Θ g θ`
(which depends on the grid) and `allLawsConstant θ`, all in `ℝ≥0∞`, where the quotient by
`x² ∈ [1, ∞)` is taken. The second display is for every `x ≥ 1` and every grid with ratio limit
`x`, as the whole statement. "Grows exactly as `x²`" is this display, whose bounds do not depend on
`x` nor on the grid, with `0 < C_𝒫(θ) < ∞` (`Incognita.Statements.P012.order_hy`). -/
theorem Incognita.Statements.P012.order_batchEndConstant {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    (ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.boundaryConstant Θ θ ≤
        Incognita.BatchedBandits.twoLevelConstant Θ x θ ∧
      Incognita.BatchedBandits.twoLevelConstant Θ x θ ≤
        Incognita.BatchedBandits.batchEndConstant Θ g θ ∧
      Incognita.BatchedBandits.batchEndConstant Θ g θ ≤
        ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.allLawsConstant θ) ∧
    (0 < Incognita.BatchedBandits.boundaryConstant Θ θ →
      Incognita.BatchedBandits.boundaryConstant Θ θ ≤
          Incognita.BatchedBandits.batchEndConstant Θ g θ / ENNReal.ofReal (x ^ 2) ∧
        Incognita.BatchedBandits.batchEndConstant Θ g θ / ENNReal.ofReal (x ^ 2) ≤
          Incognita.BatchedBandits.allLawsConstant θ) := by
  sorry
