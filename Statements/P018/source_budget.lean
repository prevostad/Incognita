/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, `cor:budget`: deterministic sizes are best -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Corollary `cor:budget`] Let `θ` be regular and `b ∈ [0, ∞)^𝒥` (the paper's `c̄`). If
the sizes are size rules with `E_θ[N'_j(T)] ≤ b_j log T` for all `j` and `T ≥ 2`, then every
consistent learner satisfies `liminf_T E_θ[R_T] / log T ≥ V_θ(b)`. With the sizes `⌊b_j log T⌋`,
`Plan-Test-Commit` attains this value.

Form: the mean size is an integral in `[0, ∞]` over the source space, so that a size that is not
integrable does not satisfy the bound. The ratios `E_θ[R_T] / log T` and their limits are in
`[0, ∞]`. "Attains this value" is: the ratio tends to `V_θ(b)`; the learner is consistent for these
sizes by `thm:main`(ii) (`exact_upper`). It has the evidence of the source data and the tolerance
`0`, and the claim holds for every slow schedule `S`, not only for that of `lem:schedule`, and for
every order `e` of the arms. -/
theorem source_budget {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ} (hθ : M.IsRegular θ) (b : ι → ℝ≥0) :
    (∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
      (∀ j, ∀ T : ℕ, 2 ≤ T → ∫⁻ ω, (ρ T ω j : ℝ≥0∞) ∂(sourceMeasure (M.source θ)) ≤
        ENNReal.ofReal (b j * Real.log T)) →
      ∀ π : ℕ → PriorDataAlgorithm (Source ι) α, M.IsConsistentLearner (M.sourcePrior ρ) π →
        (M.value θ fun j ↦ (b j : ℝ≥0∞)) ≤ liminf (fun T : ℕ ↦ ENNReal.ofReal
          ((∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ)
            (π T) T)) / Real.log T)) atTop) ∧
    ∀ S : Schedule α, M.IsSlowSchedule S → ∀ e : Fin (Fintype.card α) ≃ α,
      Tendsto (fun T : ℕ ↦ ENNReal.ofReal
        ((∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame
          (M.sourcePrior (fun T ↦ constSize fun j ↦ ⌊b j * Real.log T⌋₊) T θ) (M.target θ)
            (M.sourcePlanTestCommit e S 0 T) T)) / Real.log T))
        atTop (𝓝 (M.value θ fun j ↦ (b j : ℝ≥0∞))) := by
  sorry

end Incognita.Statements.P018
