/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredGame

/-! # P018, `lem:lower-finite`: the lower bound for finite classes -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:lower-finite`] Let `Θ` be finite, `(Z_T)` arbitrary prior data, `θ ∈ Θ_1`
and `ε > 0`. For every consistent learner, `ℙ_θ(R_T < v_T(Z_T) - ε log T) → 0` as `T → ∞`.

Form: the realised value `v_T(Z_T)` is in `[0, ∞]`, and may be `∞` on a null set; the event is
written `R_T + ε log T < v_T(Z_T)`, with nonnegative terms. `λ_T(ϑ)` is `priorLogRatio (P T θ) (P T
ϑ)` at the prior data; as `Θ` is finite, other versions of the densities change `v_T(Z_T)` on a
`ℙ_θ`-null set only. A finite metric space is compact and discrete, so `ass:model` only says that
the divergences are finite. -/
theorem lower_finite {Θ α ι : Type*} [MetricSpace Θ] [Finite Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal)
    {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)] {P : (T : ℕ) → Θ → Measure (𝒵 T)}
    [∀ T ϑ, IsProbabilityMeasure (P T ϑ)] {π : (T : ℕ) → PriorDataAlgorithm (𝒵 T) α}
    (hπ : M.IsConsistentLearner P π) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ priorGame (P T θ) (M.target θ) (π T) T
      {x | ENNReal.ofReal (onlineRegret (M.target θ) x.2) + ENNReal.ofReal (ε * Real.log T) <
        M.realisedValue θ T fun ϑ ↦ priorLogRatio (P T θ) (P T ϑ) x.1}) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P018
