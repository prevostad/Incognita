/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.MeanRegret
import Incognita.TransferBandits.Checks

/-! # P018, `cor:noprior`: no prior data

## Main statements

* `no_prior_data` [INC-P018, cor:noprior]. -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P018

/-- [INC-P018, Corollary `cor:noprior`] Let `𝒥 = ∅` and `θ ∈ Θ_1`. Every consistent learner
satisfies `liminf_T E_θ[R_T] / log T ≥ V_θ`, and `Plan-Test-Commit` satisfies
`limsup_T E_θ[R_T] / log T ≤ V̄_θ`. If `θ` is regular, the regret of `Plan-Test-Commit` divided by
`log T` converges to `V_θ` in `L¹(ℙ_θ)`. -/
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
  have hc : ∀ (T : ℕ) (s : Source ι), sizeRatio T s = 0 := fun _ _ ↦ Subsingleton.elim _ _
  have hρ : IsSourceStrategy fun _ ↦ constSize (0 : ι → ℕ) := fun _ ↦ isSizeRule_constSize 0
  have hE := fun (π : ℕ → PriorDataAlgorithm (Source ι) α) ↦ funext fun T : ℕ ↦
    ofReal_integral_onlineRegret_div (M := M) θ (priorGame
      (M.sourcePrior (fun _ ↦ constSize 0) T θ) (M.target θ) (π T) T) (Real.log_natCast_nonneg T)
  refine ⟨fun π hπ ↦ ?_, fun S hS e ↦ ⟨?_, fun hr ↦ ?_⟩⟩
  · rw [hE π]
    refine le_liminf_lintegral (V := fun _ _ ↦ M.value θ 0) ENNReal.ofReal_ne_top
      (fun _ _ ↦ value_le_valueBound hK hM hθ 0) (fun ε hε ↦ ?_) (.of_forall fun T ↦ by simp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((lower_source hK hM hθ hρ hπ hε).1 1 one_pos) (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    refine measure_mono fun x hx ↦ ⟨?_, fun j ↦ isEmptyElim j⟩
    have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
    rw [hc]
    exact (div_lt_iff₀ hL).1 (by linarith [Set.mem_ofPred.1 hx])
  · rw [hE (M.sourcePlanTestCommit e S 0)]
    refine limsup_lintegral_le (V := fun _ _ ↦ M.closedValue θ 0) (fun _ ↦ measurable_const)
      (fun _ _ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (closedValue_le_valueBound hK hM hθ 0))
      ?_ (by simp)
    simpa only [hc] using (exact_upper hK hM hS e hρ).2.1 θ hθ
  · simpa only [hc] using (exact_upper hK hM hS e hρ).2.2 θ hr

end Incognita.P018
