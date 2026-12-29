/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PurchasePrice
public import Incognita.TransferBandits.StructuredGame

/-! # P018, `thm:price`(i): one anytime learner pays at most `Γ_{K-1}` times the value -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Theorem `thm:price`(i)] Let `K ≥ 2` and let the prior data be source data. There is
an anytime learner, which depends neither on `θ` nor on the size rule, that is consistent for
every size rule and satisfies, for every size rule and every `θ ∈ Θ_1`,
`E_θ[(R_T / log T - Γ_{K-1} V̄_θ(c_T))_+] → 0` as `T → ∞`.

Form: an anytime learner is one learner `π` for all the horizons, the constant sequence
`fun _ ↦ π`; it is chosen before the size rules `ρ` and before `θ`. The positive part is the
truncated subtraction of `[0, ∞]`, and the expectation a lower integral. -/
theorem price_upper {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) :
    ∃ π : PriorDataAlgorithm (Source ι) α,
      ∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
        M.IsConsistentLearner (M.sourcePrior ρ) (fun _ ↦ π) ∧
        ∀ θ ∈ M.uniqueOptimal, Tendsto (fun T : ℕ ↦
          ∫⁻ x, (ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T) -
              priceOfGoods (Fintype.card α - 1) * M.closedValue θ (sizeRatio T x.1))
            ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) π T)) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P018
