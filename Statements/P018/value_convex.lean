/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredModel

/-! # P018, `lem:value`(c): convexity and lower semicontinuity of the programme -/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal NNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:value`(c)] Let `θ ∈ Θ_1` and `𝒟 ⊂ 𝓐̄_θ`. The function `W_θ(𝒟; ·)` is
convex on `[0, ∞)^𝒥` and lower semicontinuous on `[0, ∞]^𝒥`.

Form: the points of `[0, ∞)^𝒥` are the functions `ι → ℝ≥0`, and the convexity is with coefficients
in `ℝ≥0` and values in `[0, ∞]`, where the values are finite (`lem:value`(b)). -/
theorem value_convex {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) {D : Set Θ} (hD : D ⊆ M.closedAlternatives θ) :
    ConvexOn ℝ≥0 Set.univ (fun c : ι → ℝ≥0 ↦ M.programme θ D fun j ↦ (c j : ℝ≥0∞)) ∧
      LowerSemicontinuous (M.programme θ D) := by
  sorry

end Incognita.Statements.P018
