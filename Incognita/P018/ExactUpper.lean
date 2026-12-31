/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.BadEventCost
public import Incognita.P018.LowerSource

/-! # P018, `thm:main` (ii) and (iii): the regret of `Plan-Test-Commit`

## Main statements

* `value_le_valueBound`, `closedValue_le_valueBound`: the values are bounded, hence finite.
* `tendsto_priorGame_value_sub_le`: `lem:lower`(b) for `R_T / log T - V_θ(c_T)`.
* `exact_upper` [INC-P018, thm:main]: claim (ii) and the second claim of (iii). -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P018

section Bounds

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
  [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι}

/-- [INC-P018, Lemma `lem:value`(b)] The closed value is at most `H_θ`. -/
lemma closedValue_le_valueBound (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) (c : ι → ℝ≥0∞) :
    M.closedValue θ c ≤ ENNReal.ofReal (M.valueBound θ) :=
  ((value_attained hK hM hθ subset_rfl).2 c).1

/-- [INC-P018, Lemma `lem:value`(b)] The value is at most `H_θ`. -/
lemma value_le_valueBound (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) (c : ι → ℝ≥0∞) :
    M.value θ c ≤ ENNReal.ofReal (M.valueBound θ) :=
  (M.value_le_closedValue θ c).trans (closedValue_le_valueBound hK hM hθ c)

/-- [INC-P018, Lemma `lem:lower`(b)] For a consistent learner and a regular parameter,
`R_T / log T - V_θ(c_T) ≥ -ε` with probability tending to `1`. -/
lemma tendsto_priorGame_value_sub_le (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    {θ : Θ} (hθ : M.IsRegular θ) {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hπ : M.IsConsistentLearner (M.sourcePrior ρ) π)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T
      {x | onlineRegret (M.target θ) x.2 / Real.log T - (M.value θ (sizeRatio T x.1)).toReal < -ε})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((lower_source hK hM hθ.1 hρ hπ hε).2 hθ) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with T hT
  refine measure_mono fun x hx ↦ ?_
  have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  exact (div_lt_iff₀ hL).1 (by linarith [Set.mem_ofPred.1 hx])

end Bounds

/-- [INC-P018, Theorem `thm:main`, claim (ii) and second claim of (iii)] Let the prior data be
source data. The learner `Plan-Test-Commit`, with the evidence of the source data, the tolerance `0`
and a slow schedule, is consistent for every size rule, and
(ii) `E_θ[(R_T / log T - V̄_θ(c_T))_+] → 0` for every `θ ∈ Θ_1`;
(iii) if `θ` is regular, `E_θ|R_T / log T - V_θ(c_T)| → 0`. -/
theorem exact_upper {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    {S : Schedule α} (hS : M.IsSlowSchedule S) (e : Fin (Fintype.card α) ≃ α)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ) :
    M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S 0) ∧
    (∀ θ ∈ M.uniqueOptimal, Tendsto (fun T : ℕ ↦
      ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
          (M.closedValue θ (sizeRatio T x.1)).toReal)
        ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S 0 T) T))
      atTop (𝓝 0)) ∧
    ∀ θ, M.IsRegular θ → Tendsto (fun T : ℕ ↦
      ∫⁻ x, ENNReal.ofReal |onlineRegret (M.target θ) x.2 / Real.log T -
          (M.value θ (sizeRatio T x.1)).toReal|
        ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S 0 T) T))
      atTop (𝓝 0) := by
  have h0 : ∀ _ : ℕ, (0 : ℕ → ℝ) 0 ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hcons : M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S 0) :=
    isConsistentLearner_sourcePlanTestCommit hK hM hS hρ e h0 tendsto_const_nhds
  have hii : ∀ θ ∈ M.uniqueOptimal, Tendsto (fun T : ℕ ↦
      ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
          (M.closedValue θ (sizeRatio T x.1)).toReal)
        ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S 0 T) T))
      atTop (𝓝 0) := fun θ hθ ↦ by
    refine tendsto_lintegral_posPart hK hM hS hρ e h0 tendsto_const_nhds θ
      (V := fun T s ↦ M.closedValue θ (sizeRatio T s))
      (fun T s ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (closedValue_le_valueBound hK hM hθ _)) fun ε hε ↦ ?_
    simpa only [StructuredModel.toleranceValue_zero, Pi.zero_apply] using
      eventually_exists_bad_event hK hM hS hρ e hθ ⟨le_rfl, zero_le_one⟩ hε
  refine ⟨hcons, hii, fun θ hθ ↦ ?_⟩
  refine tendsto_lintegral_abs (H := (ENNReal.ofReal (M.valueBound θ)).toReal) (fun T x ↦ ?_) ?_
    fun ε hε ↦ tendsto_priorGame_value_sub_le hK hM hθ hρ hcons hε
  · have h1 : 0 ≤ onlineRegret (M.target θ) x.2 / Real.log T :=
      div_nonneg (onlineRegret_nonneg _ _) (Real.log_natCast_nonneg T)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (value_le_valueBound hK hM hθ.1 (sizeRatio T x.1))
    linarith
  · simp only [hθ.2]
    exact hii θ hθ.1

end Incognita.P018
