/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredGame

/-! # P018, `lem:truncated`: the lower bound with truncated sizes -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

open Classical in
/-- [INC-P018, Lemma `lem:truncated`] Let the sizes be size rules and `θ ∈ Θ_1`. For `B > 0` let
`c^B_T` be the vector with the coordinates `c_{T,j}` if `c_{T,j} ≤ B` and `∞` otherwise. For every
consistent learner and every `ε > 0`, `ℙ_θ(R_T < (V_θ(c^B_T) - ε) log T) → 0` as `T → ∞`.

Form: `c_T` is `sizeRatio T x.1`, in `[0, ∞]`. The value is at most `H_θ` (`lem:value`(b)), so its
`toReal` is exact. The regret `R_T` is `onlineRegret`, the sum `∑_k Δ_k N_k(T)`. -/
theorem lower_truncated {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hπ : M.IsConsistentLearner (M.sourcePrior ρ) π)
    {B : ℝ} (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T
      {x | onlineRegret (M.target θ) x.2 < ((M.value θ fun j ↦
          if sizeRatio T x.1 j ≤ ENNReal.ofReal B then sizeRatio T x.1 j else ∞).toReal - ε) *
        Real.log T}) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P018
