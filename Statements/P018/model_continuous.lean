/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredModel

/-! # P018, `lem:cont`, the other claims: continuity in the parameter -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:cont`, the continuity claims and the bound] The maps `θ ↦ ν_{θ,k}` and
`θ ↦ ν'_{θ,j}` are continuous in total variation, the means `μ_k` and `μ⋆` are continuous, the sets
`𝓑_k` and `Θ_1` are open, and `κ̄ = 1 + max_{k,j} max_{Θ×Θ} (κ_k ∨ κ'_j)` is finite.

Form: continuity in total variation at `θ` is `tvDist (ν_{ϑ,k}) (ν_{θ,k}) → 0` as `ϑ → θ`; Mathlib's
`tvDist` is twice the paper's distance, which changes nothing. `μ⋆` is `bestMean`, and `κ̄` is
`divergenceBound`, a supremum in `[0, ∞]`. -/
theorem model_continuous {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) :
    (∀ k θ, Tendsto (fun ϑ ↦ tvDist (M.target ϑ k) (M.target θ k)) (𝓝 θ) (𝓝 0)) ∧
      (∀ j θ, Tendsto (fun ϑ ↦ tvDist (M.source ϑ j) (M.source θ j)) (𝓝 θ) (𝓝 0)) ∧
      (∀ k, Continuous fun θ ↦ (M.target θ k)[id]) ∧
      (Continuous fun θ ↦ bestMean (M.target θ)) ∧
      (∀ k, IsOpen (M.suboptimalAt k)) ∧ IsOpen M.uniqueOptimal ∧ M.divergenceBound ≠ ∞ := by
  sorry

end Incognita.Statements.P018
