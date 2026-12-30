/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, `thm:pointwise`: the value is attained at each parameter -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Theorem `thm:pointwise`] Let the prior data be source data whose sizes are size
rules. For every `θ ∈ Θ_1` there are tolerances `g_T → 0` such that `Plan-Test-Commit` with these
tolerances is consistent and `E_θ[(R_T / log T - V_θ(c_T))_+] → 0`.

Form: that of `exact_upper`: every slow schedule `S`, every order `e` of the arms, the evidence of
the source data; `ENNReal.ofReal` is the positive part, and the `toReal` of the value is exact. The
tolerances are in `[0, 1]`, as in `def:ptc`. -/
theorem value_pointwise {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    {S : Schedule α} (hS : M.IsSlowSchedule S) (e : Fin (Fintype.card α) ≃ α)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) :
    ∃ g : ℕ → ℝ, (∀ T, g T ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto g atTop (𝓝 0) ∧
      M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S g) ∧
      Tendsto (fun T : ℕ ↦
        ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
            (M.value θ (sizeRatio T x.1)).toReal)
          ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S g T) T))
        atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P018
