/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredModel

/-! # P018, `lem:value`(d): continuity of the programme -/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:value`(d)] Let `θ ∈ Θ_1` and let `𝒟 ⊂ 𝓐̄_θ` be closed. The function
`W_θ(𝒟; ·)` is continuous on `[0, ∞]^𝒥`. -/
theorem value_continuous {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) {D : Set Θ} (hD : D ⊆ M.closedAlternatives θ) (hDc : IsClosed D) :
    Continuous (M.programme θ D) := by
  sorry

end Incognita.Statements.P018
