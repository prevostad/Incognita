/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredModel

/-! # P018, `cor:product`: the value when the arms have no common parameter -/

@[expose] public section

open ProbabilityTheory Bandits Incognita.TransferBandits

open scoped ENNReal NNReal

namespace Incognita.Statements.P018

open Classical in
/-- [INC-P018, Corollary `cor:product`] Let `Θ = ∏_k Θ^{(k)}` and `𝒥 = [K]`, where the laws of the
arm `k` and of the source `k` depend on `θ` only through its coordinate `θ^{(k)}`. For `θ ∈ Θ_1` and
`c ∈ [0, ∞)^K`, `V_θ(c) = ∑_{k ≠ k⋆} Δ_k sup {(1 - c_k κ'_k(θ, ϑ))_+ / κ_k(θ, ϑ) : ϑ ∈ Θ, μ_k(ϑ) >
μ⋆(θ)}`.

Form: the equality is in `[0, ∞]`, where `sup ∅ = 0` and the subtraction is truncated at `0`. The
divergence `κ_k(θ, ϑ)` is positive and finite on the set of the supremum. Each `Θ^{(k)}` is a
compact metric space, and `Θ` has the product topology. -/
theorem product_value {α : Type*} {Θ' : α → Type*} [∀ k, MetricSpace (Θ' k)]
    [∀ k, CompactSpace (Θ' k)] [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {M : StructuredModel (∀ k, Θ' k) α α}
    (hM : M.HasContinuousDivergences)
    (hprod : ∀ k θ ϑ, θ k = ϑ k → M.target θ k = M.target ϑ k ∧ M.source θ k = M.source ϑ k)
    {θ : ∀ k, Θ' k} (hθ : θ ∈ M.uniqueOptimal) (c : α → ℝ≥0) :
    (M.value θ fun k ↦ (c k : ℝ≥0∞)) = ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
      ENNReal.ofReal (gap (M.target θ) k) *
        ⨆ ϑ ∈ {ϑ | bestMean (M.target θ) < (M.target ϑ k)[id]},
          (1 - c k * M.sourceKL k θ ϑ) / M.targetKL k θ ϑ := by
  sorry

end Incognita.Statements.P018
