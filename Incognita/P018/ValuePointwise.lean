/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExactUpper
import Incognita.P016.LearnerRate

/-! # P018, `thm:pointwise`: the value is attained at each parameter

For one parameter no measure on `Θ_1` is needed: with the constant tolerance `1 / (q + 1)` the
regret is at most the value, up to `1 / (q + 1)`, from some horizon on, and a diagonal argument
gives the tolerances.

## Main statements

* `value_pointwise` [INC-P018, thm:pointwise]. -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P018

/-- [INC-P018, Theorem `thm:pointwise`] Let the prior data be source data whose sizes are size
rules. For every `θ ∈ Θ_1` there are tolerances `g_T → 0` such that `Plan-Test-Commit` with these
tolerances is consistent and `E_θ[(R_T / log T - V_θ(c_T))_+] → 0`. -/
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
  have hpos : ∀ q : ℕ, (0 : ℝ) < 1 / ((q : ℝ) + 1) := fun q ↦ by positivity
  have hIcc : ∀ q : ℕ, 1 / ((q : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := fun q ↦
    ⟨(hpos q).le, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) q])⟩
  obtain ⟨q, -, hq, h⟩ := P016.exists_monotone_tendsto_eventually fun q : ℕ ↦
    eventually_exists_bad_event hK hM hS hρ e hθ (hIcc q) (hpos q)
  have hg0 : Tendsto (fun T ↦ 1 / ((q T : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hq
  refine ⟨fun T ↦ 1 / ((q T : ℝ) + 1), fun T ↦ hIcc (q T), hg0,
    isConsistentLearner_sourcePlanTestCommit hK hM hS hρ e (fun T ↦ hIcc (q T)) hg0,
    tendsto_lintegral_posPart hK hM hS hρ e (fun T ↦ hIcc (q T)) hg0 θ
      (V := fun T s ↦ M.value θ (sizeRatio T s))
      (fun T s ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (value_le_valueBound hK hM hθ _))
      fun ε hε ↦ ?_⟩
  filter_upwards [h, hg0.eventually_le_const hε] with T ⟨F, hFm, hF⟩ hT
  refine ⟨F, hFm, fun x hx ↦ ⟨(hF x hx).1.trans ?_, (hF x hx).2⟩⟩
  gcongr
  exact StructuredModel.toleranceValue_le_value θ (hpos (q T)) _

end Incognita.P018
