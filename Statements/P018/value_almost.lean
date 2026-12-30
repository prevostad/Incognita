/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit

/-! # P018, `thm:almost`: the value is attained almost everywhere -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P018

/-- [INC-P018, Theorem `thm:almost`] Let `π` be a finite Borel measure on `Θ_1`. There are
tolerances `g_T → 0`, which depend only on the model and on `π`, such that `Plan-Test-Commit` with
these tolerances is consistent for every size rule and, for `π`-almost every `θ ∈ Θ_1` and every
size rule, `E_θ[(R_T / log T - V_θ(c_T))_+] → 0`.

Form: that of `exact_upper` and `value_pointwise`. The measure `π` is `μ`, on the subtype `Θ_1`. The
tolerances are chosen before the size rule and the order `e` of the arms; they may depend on the
slow schedule `S`, which `lem:schedule` chooses from the model. The null set of parameters does not
depend on the size rule. -/
theorem value_almost {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    [MeasurableSpace Θ] [BorelSpace Θ] {S : Schedule α} (hS : M.IsSlowSchedule S)
    (μ : Measure M.uniqueOptimal) [IsFiniteMeasure μ] :
    ∃ g : ℕ → ℝ, (∀ T, g T ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ e : Fin (Fintype.card α) ≃ α,
        (∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
          M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S g)) ∧
        ∀ᵐ θ : M.uniqueOptimal ∂μ, ∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
          Tendsto (fun T : ℕ ↦
            ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
                (M.value θ (sizeRatio T x.1)).toReal)
              ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S g T) T))
            atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P018
