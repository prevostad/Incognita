/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredModel

/-! # P018, `lem:regular`: a sufficient condition for a regular parameter -/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:regular`] Let `θ ∈ Θ_1`. If, for every `S ⊂ 𝒥`, the alternatives of `𝓐_θ`
that keep the laws of the sources of `S` are dense in those of the closed set `𝓐̄_θ` that keep them,
then `θ` is regular. In particular `θ` is regular if `𝓐_θ = 𝓐̄_θ`, or if `Θ` is finite.

Form: `A ⊆ B` is dense in `B` when `B ⊆ closure A`; the closure is taken in `Θ`. -/
theorem regular_of_dense {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) :
    ((∀ S : Set ι, {ϑ ∈ M.closedAlternatives θ | ∀ j ∈ S, M.sourceKL j θ ϑ = 0} ⊆
        closure {ϑ ∈ M.alternatives θ | ∀ j ∈ S, M.sourceKL j θ ϑ = 0}) → M.IsRegular θ) ∧
      (M.alternatives θ = M.closedAlternatives θ → M.IsRegular θ) ∧
      (Finite Θ → M.IsRegular θ) := by
  sorry

end Incognita.Statements.P018
