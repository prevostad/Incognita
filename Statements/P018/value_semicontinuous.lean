/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredModel

/-! # P018, `lem:usc`: semicontinuity of the values in the parameter -/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal NNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:usc`] Let `c ∈ [0, ∞)^𝒥` and `g ∈ [0, 1]`. The function `θ ↦ Φ^g_θ(c)` is
upper semicontinuous on `Θ_1`. In particular `θ ↦ V̄_θ(c)` is, and `V_θ(c) ≤ V^♯_θ(c) ≤ V̄_θ(c)` for
every `θ ∈ Θ_1`. -/
theorem value_semicontinuous {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) (c : ι → ℝ≥0) {g : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    UpperSemicontinuousOn (fun θ ↦ M.toleranceValue θ g fun j ↦ (c j : ℝ≥0∞)) M.uniqueOptimal ∧
      UpperSemicontinuousOn (fun θ ↦ M.closedValue θ fun j ↦ (c j : ℝ≥0∞)) M.uniqueOptimal ∧
      ∀ θ ∈ M.uniqueOptimal,
        (M.value θ fun j ↦ (c j : ℝ≥0∞)) ≤ M.valueEnvelope θ (fun j ↦ (c j : ℝ≥0∞)) ∧
        M.valueEnvelope θ (fun j ↦ (c j : ℝ≥0∞)) ≤ M.closedValue θ fun j ↦ (c j : ℝ≥0∞) := by
  sorry

end Incognita.Statements.P018
