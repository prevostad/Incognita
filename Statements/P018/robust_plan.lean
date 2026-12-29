/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredModel

/-! # P018, `lem:plan`: a plan that excludes all the alternatives -/

@[expose] public section

open Bandits Incognita.TransferBandits

open scoped ENNReal NNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:plan`] Let `θ ∈ Θ_1`, let `𝒟 ⊂ cl 𝓑_{k⋆}` be closed and
`𝒟_0 = {ϑ ∈ 𝒟 : κ_{k⋆}(θ, ϑ) = 0}`. For every `ε > 0` there are `w_ε, X_ε, ζ_ε > 0` such that, for
every `w ≥ w_ε` and every `c ∈ [0, ∞]^𝒥`, there is `x ∈ [0, X_ε]^{[K] ∖ {k⋆}}` with
`∑_{k ≠ k⋆} Δ_k x_k ≤ W_θ(𝒟_0; c) + ε` and, for every `ϑ ∈ 𝒟`,
`w κ_{k⋆}(θ, ϑ) + ∑_{k ≠ k⋆} x_k κ_k(θ, ϑ) + ∑_j (c_j ∧ w) κ'_j(θ, ϑ) ≥ 1 + ζ_ε`.

Form: the last two sums are the `information` of `x` and of the sizes `c_j ∧ w`. The variables `x`
are indexed by all the arms; the coordinate `k⋆` enters neither the information nor the cost, and
is not bounded. The inequalities are in `[0, ∞]`. -/
theorem robust_plan {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) {D : Set Θ}
    (hD : D ⊆ closure (M.suboptimalAt (bestArm (M.target θ)))) (hDc : IsClosed D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ X ζ : ℝ, 0 < w₀ ∧ 0 < X ∧ 0 < ζ ∧ ∀ w ≥ w₀, ∀ c : ι → ℝ≥0∞, ∃ x : α → ℝ≥0,
      (∀ k ≠ bestArm (M.target θ), (x k : ℝ) ≤ X) ∧
      ENNReal.ofReal (BatchedBandits.allocationCost x (M.target θ)) ≤
        M.programme θ {ϑ ∈ D | M.targetKL (bestArm (M.target θ)) θ ϑ = 0} c +
          ENNReal.ofReal ε ∧
      ∀ ϑ ∈ D, 1 + ENNReal.ofReal ζ ≤
        ENNReal.ofReal w * M.targetKL (bestArm (M.target θ)) θ ϑ +
          M.information θ x (fun j ↦ min (c j) (ENNReal.ofReal w)) ϑ := by
  sorry

end Incognita.Statements.P018
