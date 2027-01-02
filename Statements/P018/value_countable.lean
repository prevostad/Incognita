/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, after `thm:almost`: one learner at every parameter when `Θ_1` is countable -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Theorem `thm:almost`, the sentence "In particular, if `Θ_1` is countable…" after it]
Let `Θ_1` be countable. One learner attains `V_θ` at every `θ ∈ Θ_1`: there are tolerances
`g_T → 0`, which depend only on the model, such that `Plan-Test-Commit` with these tolerances is
consistent for every size rule and, for every `θ ∈ Θ_1` and every size rule,
`E_θ[(R_T / log T - V_θ(c_T))_+] → 0`.

Form: that of `value_almost`, and "attains" has the sense of `thm:almost`. The tolerances are chosen
before the size rule, `θ` and the order `e` of the arms; they may depend on the slow schedule `S`,
which `lem:schedule` chooses from the model. -/
theorem value_countable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) (hc : M.uniqueOptimal.Countable) {S : Schedule α}
    (hS : M.IsSlowSchedule S) :
    ∃ g : ℕ → ℝ, (∀ T, g T ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ e : Fin (Fintype.card α) ≃ α, ∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
        M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S g) ∧
        ∀ θ ∈ M.uniqueOptimal, Tendsto (fun T : ℕ ↦
          ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
              (M.value θ (sizeRatio T x.1)).toReal)
            ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S g T) T))
          atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P018
