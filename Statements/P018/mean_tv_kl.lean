/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredModel

/-! # P018, `lem:cont`, first claim: means, total variation and divergence -/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:cont`, the two inequalities] For all `θ, ϑ ∈ Θ` and every arm `k`,
`|μ_k(θ) - μ_k(ϑ)| ≤ TV(ν_{θ,k}, ν_{ϑ,k}) ≤ √(κ_k(θ, ϑ) / 2)`.

Form: the paper's `TV(P, Q) = sup_E |P(E) - Q(E)|` is half of Mathlib's `tvDist P Q`, the total mass
of `|P - Q|`. The divergence is finite by `ass:model`, so its `toReal` is exact. -/
theorem mean_tv_kl {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) (θ ϑ : Θ) (k : α) :
    |(M.target θ k)[id] - (M.target ϑ k)[id]| ≤ tvDist (M.target θ k) (M.target ϑ k) / 2 ∧
      tvDist (M.target θ k) (M.target ϑ k) / 2 ≤ √((M.targetKL k θ ϑ).toReal / 2) := by
  sorry

end Incognita.Statements.P018
