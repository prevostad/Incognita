/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredModel

/-! # P018, `lem:value`(a): every alternative is informative -/

@[expose] public section

open Bandits Incognita.TransferBandits

namespace Incognita.Statements.P018

open Classical in
/-- [INC-P018, Lemma `lem:value`(a)] Let `θ ∈ Θ_1`. For every `ϑ ∈ 𝓐̄_θ`,
`∑_{k ≠ k⋆} κ_k(θ, ϑ) ≥ 2 Δ_min²`.

Form: the inequality is in `[0, ∞]`; `k⋆` is `bestArm (M.target θ)`, and `Δ_min` is `minGap`, the
smallest positive gap, which is the smallest gap of the arms `k ≠ k⋆` since `θ ∈ Θ_1`. -/
theorem information_ge {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) {ϑ : Θ} (hϑ : ϑ ∈ M.closedAlternatives θ) :
    ENNReal.ofReal (2 * BatchedBandits.minGap (M.target θ) ^ 2) ≤
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), M.targetKL k θ ϑ := by
  sorry

end Incognita.Statements.P018
