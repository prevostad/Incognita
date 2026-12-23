/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `thm:struct-upper`: `κ(θ) = x² C(θ)` when `C_∂(θ) = C(θ)`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:struct-upper`, last claim] Let `Θ ⊆ Θ_B`, `x ∈ (1, ∞)` and a grid with
ratio limit `x`. At every regular instance `θ ∈ Θ` with `C_∂(θ) = C(θ)`, the optimal batch-end
constant is `κ(θ) = x² C(θ)`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`; "regular" is
`IsRegularIn Θ θ` and `κ(θ)` is `batchEndConstant Θ g θ ∈ ℝ≥0∞` (Definition `def:kappa`), which
depends on the grid. The margin `ε` of the preamble does not occur in this claim. -/
theorem Incognita.Statements.P012.batchEndConstant_eq_of_regular {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hr : Incognita.BatchedBandits.IsRegularIn Θ θ)
    (hC : Incognita.BatchedBandits.boundaryConstant Θ θ =
      Incognita.BatchedBandits.structuredConstant Θ θ) :
    Incognita.BatchedBandits.batchEndConstant Θ g θ =
      ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ := by
  sorry
