/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredModel

/-! # P018, `lem:value`(b): the programme is bounded, monotone and attained -/

@[expose] public section

open Bandits Incognita.TransferBandits

open scoped ENNReal NNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:value`(b)] Let `θ ∈ Θ_1` and `𝒟 ⊂ 𝓐̄_θ`. The function `W_θ(𝒟; ·)` is
nonincreasing in each coordinate, takes values in `[0, H_θ]`, and is attained at an `x` with
`x_k ≤ H_θ / Δ_min` for every `k ≠ k⋆`.

Form: `Antitone` is for the coordinatewise order on `[0, ∞]^𝒥`. The variables `x` are indexed by all
the arms; the coordinate `k⋆` enters neither the constraints nor the cost. `Δ_min` is `minGap`, and
`H_θ` is `valueBound`. -/
theorem value_attained {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) {D : Set Θ} (hD : D ⊆ M.closedAlternatives θ) :
    Antitone (M.programme θ D) ∧ ∀ c : ι → ℝ≥0∞,
      M.programme θ D c ≤ ENNReal.ofReal (M.valueBound θ) ∧
      ∃ x : α → ℝ≥0, (∀ ϑ ∈ D, 1 ≤ M.information θ x c ϑ) ∧
        ENNReal.ofReal (BatchedBandits.allocationCost x (M.target θ)) = M.programme θ D c ∧
        ∀ k ≠ bestArm (M.target θ),
          (x k : ℝ) ≤ M.valueBound θ / BatchedBandits.minGap (M.target θ) := by
  sorry

end Incognita.Statements.P018
