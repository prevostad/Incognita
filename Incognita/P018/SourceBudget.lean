/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.MeanRegret
public import Incognita.P018.ValueJensen
import Incognita.TransferBandits.Checks

/-! # P018, `cor:budget`: deterministic sizes are best

## Main statements

* `lintegral_comp_sourceData`, `measurable_sizeRatio`: the sizes under the law of the game.
* `source_budget` [INC-P018, cor:budget]. -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P018

/-- A function of the source data, integrated under the law of the game, is integrated over the
source space. -/
lemma lintegral_comp_sourceData {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    (M : StructuredModel Θ α ι) {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    (π : ℕ → PriorDataAlgorithm (Source ι) α) (T : ℕ) (θ : Θ) {f : Source ι → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x.1 ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T) =
      ∫⁻ ω, f (sourceData (ρ T) ω) ∂(sourceMeasure (M.source θ)) := by
  rw [← lintegral_map hf measurable_fst, ← Measure.fst, priorGame, Measure.fst_compProd,
    StructuredModel.sourcePrior, sourceLaw,
    lintegral_map hf (measurable_sourceData (hρ T).measurable)]

/-- The ratio `c_T` of the source data, on the source space. -/
lemma sizeRatio_sourceData {ι : Type*} (N : SourceSpace ι → ι → ℕ) (T : ℕ)
    (ω : SourceSpace ι) :
    sizeRatio T (sourceData N ω) = fun j ↦ ENNReal.ofReal (N ω j / Real.log T) := by
  funext j
  rw [sizeRatio, sourceCount_sourceData]

lemma measurable_sizeRatio {ι : Type*} (T : ℕ) :
    Measurable (sizeRatio T : Source ι → ι → ℝ≥0∞) := by
  refine .of_eval fun j ↦ ?_
  exact (measurable_from_top (f := fun n : ℕ ↦ ENNReal.ofReal (n / Real.log T))).comp
    ((measurable_pi_apply j).comp measurable_fst)

/-- [INC-P018, proof of Corollary `cor:budget`] **The lower bound**: a consistent learner whose
sizes have means of at most `b_j log T` pays at least the value at `b`, by Jensen's inequality. -/
lemma closedValue_le_liminf_of_budget {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ} (hθ : M.IsRegular θ) {b : ι → ℝ≥0}
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    (hb : ∀ j, ∀ T : ℕ, 2 ≤ T → ∫⁻ ω, (ρ T ω j : ℝ≥0∞) ∂(sourceMeasure (M.source θ)) ≤
      ENNReal.ofReal (b j * Real.log T))
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hπ : M.IsConsistentLearner (M.sourcePrior ρ) π) :
    (M.closedValue θ fun j ↦ (b j : ℝ≥0∞)) ≤ liminf (fun T : ℕ ↦
      ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T)
        ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T)) atTop := by
  have h : ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦
      priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T
        {x | onlineRegret (M.target θ) x.2 / Real.log T -
          (M.closedValue θ (sizeRatio T x.1)).toReal < -ε}) atTop (𝓝 0) := fun ε hε ↦ by
    simpa only [hθ.2] using tendsto_priorGame_value_sub_le hK hM hθ hρ hπ hε
  refine le_liminf_lintegral (W := fun T : ℕ ↦ priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T)
    (Y := fun T x ↦ onlineRegret (M.target θ) x.2 / Real.log T)
    (V := fun T x ↦ M.closedValue θ (sizeRatio T x.1)) (H := ENNReal.ofReal (M.valueBound θ))
    ENNReal.ofReal_ne_top (fun T x ↦ closedValue_le_valueBound hK hM hθ.1 (sizeRatio T x.1)) h ?_
  filter_upwards [eventually_ge_atTop 2] with T hT
  rw [lintegral_comp_sourceData M hρ π T θ (f := fun s ↦ M.closedValue θ (sizeRatio T s))
    ((continuous_closedValue hK hM hθ.1).measurable.comp (measurable_sizeRatio T))]
  simp only [sizeRatio_sourceData]
  exact closedValue_le_lintegral hK hM hθ.1 (hρ T).measurable
    (Real.log_pos (by exact_mod_cast hT)) fun j ↦ hb j T hT

/-- [INC-P018, proof of Corollary `cor:budget`] With the sizes `⌊b_j log T⌋`, the mean of the value
tends to the value at `b`. -/
lemma tendsto_lintegral_closedValue_floor {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    {M : StructuredModel Θ α ι} (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) (b : ι → ℝ≥0) (π : ℕ → PriorDataAlgorithm (Source ι) α) :
    Tendsto (fun T : ℕ ↦ ∫⁻ x, M.closedValue θ (sizeRatio T x.1)
      ∂(priorGame (M.sourcePrior (fun T ↦ constSize fun j ↦ ⌊b j * Real.log T⌋₊) T θ) (M.target θ)
        (π T) T)) atTop (𝓝 (M.closedValue θ fun j ↦ (b j : ℝ≥0∞))) := by
  have hcont := continuous_closedValue hK hM hθ
  have hE : ∀ T : ℕ, ∫⁻ x, M.closedValue θ (sizeRatio T x.1)
      ∂(priorGame (M.sourcePrior (fun T ↦ constSize fun j ↦ ⌊b j * Real.log T⌋₊) T θ) (M.target θ)
        (π T) T) =
      M.closedValue θ fun j ↦ ENNReal.ofReal (⌊b j * Real.log T⌋₊ / Real.log T) := fun T ↦ by
    rw [lintegral_comp_sourceData M (fun _ ↦ isSizeRule_constSize _) π T θ
      (f := fun s ↦ M.closedValue θ (sizeRatio T s))
      (hcont.measurable.comp (measurable_sizeRatio T))]
    simp only [sizeRatio_sourceData, constSize, lintegral_const, measure_univ, mul_one]
  simp_rw [hE]
  refine (hcont.tendsto _).comp (tendsto_pi_nhds.2 fun j ↦ ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_nat_floor_mul_div_atTop
    (b j).coe_nonneg).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- [INC-P018, Corollary `cor:budget`] Let `θ` be regular and `b ∈ [0, ∞)^𝒥` (the paper's `c̄`). If
the sizes are size rules with `E_θ[N'_j(T)] ≤ b_j log T` for all `j` and `T ≥ 2`, then every
consistent learner satisfies `liminf_T E_θ[R_T] / log T ≥ V_θ(b)`. With the sizes `⌊b_j log T⌋`,
`Plan-Test-Commit` attains this value. -/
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
  have hE := fun (ρ : ℕ → SourceSpace ι → ι → ℕ) (π : ℕ → PriorDataAlgorithm (Source ι) α) ↦
    funext fun T : ℕ ↦ ofReal_integral_onlineRegret_div (M := M) θ (priorGame
      (M.sourcePrior ρ T θ) (M.target θ) (π T) T) (Real.log_natCast_nonneg T)
  rw [hθ.2]
  refine ⟨fun ρ hρ hb π hπ ↦ ?_, fun S hS e ↦ ?_⟩
  · rw [hE ρ π]
    exact closedValue_le_liminf_of_budget hK hM hθ hρ hb hπ
  have hρ : IsSourceStrategy fun T : ℕ ↦ constSize fun j ↦ ⌊b j * Real.log T⌋₊ :=
    fun _ ↦ isSizeRule_constSize _
  have hex := exact_upper hK hM hS e hρ
  have hVm : ∀ T : ℕ, Measurable fun x : Source ι × (Fin T → α × ℝ) ↦
      M.closedValue θ (sizeRatio T x.1) := fun T ↦
    (continuous_closedValue hK hM hθ.1).measurable.comp
      ((measurable_sizeRatio T).comp measurable_fst)
  have hb : ∀ j, ∀ T : ℕ, 2 ≤ T → ∫⁻ _ : SourceSpace ι, ((⌊b j * Real.log T⌋₊ : ℕ) : ℝ≥0∞)
      ∂(sourceMeasure (M.source θ)) ≤ ENNReal.ofReal (b j * Real.log T) := fun j T _ ↦ by
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal
      (Nat.floor_le (mul_nonneg (b j).coe_nonneg (Real.log_natCast_nonneg T)))
  have hlow := closedValue_le_liminf_of_budget hK hM hθ hρ hb hex.1
  have hup := limsup_lintegral_le
    (W := fun T : ℕ ↦ priorGame
      (M.sourcePrior (fun T ↦ constSize fun j ↦ ⌊b j * Real.log T⌋₊) T θ) (M.target θ)
      (M.sourcePlanTestCommit e S 0 T) T)
    (Y := fun T x ↦ onlineRegret (M.target θ) x.2 / Real.log T)
    (V := fun T x ↦ M.closedValue θ (sizeRatio T x.1)) hVm
    (fun T x ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (closedValue_le_valueBound hK hM hθ.1 (sizeRatio T x.1))) (hex.2.1 θ hθ.1)
    (tendsto_lintegral_closedValue_floor hK hM hθ.1 b _)
  rw [hE _ (M.sourcePlanTestCommit e S 0)]
  exact tendsto_of_le_liminf_of_limsup_le hlow hup

end Incognita.P018
