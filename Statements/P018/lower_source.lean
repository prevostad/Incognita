/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredGame

/-! # P018, `lem:lower`: the lower bounds for source data -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:lower`] Let the sizes be size rules, `θ ∈ Θ_1` and `ε > 0`. For every
consistent learner:
(a) for every `B > 0`, `ℙ_θ(R_T < (V_θ(c_T) - ε) log T and max_j c_{T,j} ≤ B) → 0` as `T → ∞`;
(b) if `θ` is regular, `ℙ_θ(R_T < (V_θ(c_T) - ε) log T) → 0` as `T → ∞`.

Form: `c_T` is `sizeRatio T x.1`, in `[0, ∞]`, and `max_j c_{T,j} ≤ B` is written for every `j` (it
holds when there is no source). The value is at most `H_θ` (`lem:value`(b)), so its `toReal` is
exact. -/
theorem lower_source {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hπ : M.IsConsistentLearner (M.sourcePrior ρ) π)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ B : ℝ, 0 < B → Tendsto (fun T : ℕ ↦
      priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T
        {x | onlineRegret (M.target θ) x.2 <
            ((M.value θ (sizeRatio T x.1)).toReal - ε) * Real.log T ∧
          ∀ j, sizeRatio T x.1 j ≤ ENNReal.ofReal B}) atTop (𝓝 0)) ∧
    (M.IsRegular θ → Tendsto (fun T : ℕ ↦
      priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T
        {x | onlineRegret (M.target θ) x.2 <
          ((M.value θ (sizeRatio T x.1)).toReal - ε) * Real.log T}) atTop (𝓝 0)) := by
  sorry

end Incognita.Statements.P018
