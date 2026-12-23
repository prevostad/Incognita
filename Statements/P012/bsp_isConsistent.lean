/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `thm:struct-upper`(i): `BSP(ε)` is consistent on `Θ`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:struct-upper`(i)] Let `Θ ⊆ Θ_B` and `ε ∈ (0, 1)`. For every `x ∈ (1, ∞)`
and every grid with ratio limit `x`, `BSP(ε)` is consistent at the batch ends on `Θ` (regularity
is not assumed).

Differences of form with the paper: those listed in the docstring of
`Incognita.Statements.P012.bsp_infoModel_zero`. -/
theorem Incognita.Statements.P012.bsp_isConsistent {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    Incognita.BatchedBandits.IsConsistentAtBatchEnds
      (Incognita.BatchedBandits.bsp Θ e ε g) g Θ := by
  sorry
