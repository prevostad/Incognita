/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, `cor:noprior`: no prior data -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Corollary `cor:noprior`] Let `𝒥 = ∅` and `θ ∈ Θ_1`. Every consistent learner
satisfies `liminf_T E_θ[R_T] / log T ≥ V_θ`, and `Plan-Test-Commit` satisfies
`limsup_T E_θ[R_T] / log T ≤ V̄_θ`. If `θ` is regular, the regret of `Plan-Test-Commit` divided by
`log T` converges to `V_θ` in `L¹(ℙ_θ)`.

Form: the type `ι` of the sources is empty, so the source data are trivial, the sizes `0` are the
only ones, and the argument `0` of the values is the only one. The limits of the ratios are in
`[0, ∞]`, where a consistent learner may have an unbounded ratio. `Plan-Test-Commit` has the
tolerance `0`, and the claims hold for every slow schedule `S`, not only for that of `lem:schedule`,
and for every order `e` of the arms. The value is at most `H_θ` (`lem:value`(b)), so its `toReal` is
exact. -/
theorem no_prior_data {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [IsEmpty ι]
    [MeasurableSpace ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) :
    (∀ π : ℕ → PriorDataAlgorithm (Source ι) α,
      M.IsConsistentLearner (M.sourcePrior fun _ ↦ constSize 0) π →
        M.value θ 0 ≤ liminf (fun T : ℕ ↦ ENNReal.ofReal
          ((∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame
            (M.sourcePrior (fun _ ↦ constSize 0) T θ) (M.target θ) (π T) T)) / Real.log T))
          atTop) ∧
    ∀ S : Schedule α, M.IsSlowSchedule S → ∀ e : Fin (Fintype.card α) ≃ α,
      limsup (fun T : ℕ ↦ ENNReal.ofReal
        ((∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame
          (M.sourcePrior (fun _ ↦ constSize 0) T θ) (M.target θ)
            (M.sourcePlanTestCommit e S 0 T) T)) / Real.log T)) atTop ≤ M.closedValue θ 0 ∧
      (M.IsRegular θ → Tendsto (fun T : ℕ ↦
        ∫⁻ x, ENNReal.ofReal |onlineRegret (M.target θ) x.2 / Real.log T - (M.value θ 0).toReal|
          ∂(priorGame (M.sourcePrior (fun _ ↦ constSize 0) T θ) (M.target θ)
            (M.sourcePlanTestCommit e S 0 T) T)) atTop (𝓝 0)) := by
  sorry

end Incognita.Statements.P018
