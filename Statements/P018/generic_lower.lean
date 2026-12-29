/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredExamples
public import Incognita.TransferBandits.StructuredGame

/-! # P018, `thm:generic`: what one learner must pay -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Theorem `thm:generic`] Let the sizes `N'(T)` be deterministic with
`c_T → c ∈ [0, ∞)^𝒥`. For every consistent learner, the set of the `θ ∈ Θ_1` with
`limsup_T E_θ[R_T] / log T < V^♯_θ(c)` is meagre in `Θ_1`.

Form: the sizes are `n T`, and `c_T = n T / log T`. The set is a set of points of the subtype
`Θ_1`, with its topology, and "meagre" is Mathlib's `IsMeagre`. The upper limit is in `[0, ∞]`,
where the ratio, nonnegative, may be unbounded. -/
theorem generic_lower {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {n : ℕ → ι → ℕ} {c : ι → ℝ≥0}
    (hn : ∀ j, Tendsto (fun T : ℕ ↦ (n T j : ℝ) / Real.log T) atTop (𝓝 (c j)))
    {π : ℕ → PriorDataAlgorithm (Source ι) α}
    (hπ : M.IsConsistentLearner (M.sourcePrior fun T ↦ constSize (n T)) π) :
    IsMeagre {θ : M.uniqueOptimal | limsup (fun T : ℕ ↦ ENNReal.ofReal
        ((∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame
          (M.sourcePrior (fun T ↦ constSize (n T)) T θ) (M.target θ) (π T) T)) /
            Real.log T)) atTop <
      M.valueEnvelope θ fun j ↦ (c j : ℝ≥0∞)} := by
  sorry

end Incognita.Statements.P018
