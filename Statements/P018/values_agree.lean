/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredGame

/-! # P018, `lem:agree`: the realised value agrees with the value -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:agree`] Let `Θ` be finite, let the prior data be source data whose sizes
are size rules, and let `θ ∈ Θ_1`. Then `E_θ |v_T(Z_T) / log T - V_θ(c_T)| → 0` as `T → ∞`.

Form: both values are in `[0, ∞]`, and `|a - b|` is written `(a - b) + (b - a)` with the truncated
subtraction of `[0, ∞]`; the expectation is a lower integral, over the source data `s`. `v T s` is
the ratio `v_T / log T` at `s`, where `λ_T(ϑ)` is `priorLogRatio` between the laws of the source
data, and `c_T` is `sizeRatio T s`. -/
theorem values_agree {Θ α ι : Type*} [MetricSpace Θ] [Finite Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    {v : ℕ → Source ι → ℝ≥0∞} (hv : ∀ T s, v T s = (M.realisedValue θ T fun ϑ ↦
      priorLogRatio (M.sourcePrior ρ T θ) (M.sourcePrior ρ T ϑ) s) / ENNReal.ofReal (Real.log T)) :
    Tendsto (fun T : ℕ ↦ ∫⁻ s, ((v T s - M.value θ (sizeRatio T s)) +
      (M.value θ (sizeRatio T s) - v T s)) ∂(M.sourcePrior ρ T θ)) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P018
