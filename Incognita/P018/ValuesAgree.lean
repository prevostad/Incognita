/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.FiniteUpper
import Incognita.P018.SlowSchedule
import Incognita.P018.SourceBudget

/-! # P018, `lem:agree`: the two values agree for source data

Each inequality compares one learner with the two values: `Plan-Test-Commit` with the evidence of
the source data attains the value, and the realised value is a lower bound for it; with the mixture
evidence it attains the realised value, and the value is a lower bound for it.

## Main statements

* `tendsto_measure_of_tendsto_lintegral`: Markov's inequality along spaces that vary.
* `values_agree` [INC-P018, lem:agree]. -/

@[expose] public section

open MeasureTheory Bandits Filter Incognita.TransferBandits

open Incognita.BatchedBandits (minGap)

open scoped ENNReal NNReal Topology

namespace Incognita.P018

/-- Convergence in mean gives convergence in probability, on spaces that vary. -/
lemma tendsto_measure_of_tendsto_lintegral {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {W : ∀ T, Measure (Ω T)} {f : ∀ T, Ω T → ℝ≥0∞} (hf : ∀ T, Measurable (f T))
    (h : Tendsto (fun T ↦ ∫⁻ x, f T x ∂(W T)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T ↦ W T {x | ENNReal.ofReal ε ≤ f T x}) atTop (𝓝 0) := by
  have hε0 : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  have h1 := ENNReal.Tendsto.div_const h (.inr hε0)
  rw [ENNReal.zero_div] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun T ↦ meas_ge_le_lintegral_div (hf T).aemeasurable hε0 ENNReal.ofReal_ne_top

/-- The law of the prior data in the game. -/
lemma priorGame_preimage_fst {𝒵 α : Type*} [MeasurableSpace 𝒵] [MeasurableSpace α]
    (P : Measure 𝒵) [IsProbabilityMeasure P] (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (π : PriorDataAlgorithm 𝒵 α) (T : ℕ) {A : Set 𝒵}
    (hA : MeasurableSet A) : priorGame P ν π T (Prod.fst ⁻¹' A) = P A := by
  rw [← Measure.fst_apply hA, priorGame, Measure.fst_compProd]

/-- [INC-P018, Lemma `lem:agree`] Let `Θ` be finite, let the prior data be source data whose sizes
are size rules, and let `θ ∈ Θ_1`. Then `E_θ |v_T(Z_T) / log T - V_θ(c_T)| → 0` as `T → ∞`. -/
theorem values_agree {Θ α ι : Type*} [MetricSpace Θ] [Finite Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal) {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    {v : ℕ → Source ι → ℝ≥0∞} (hv : ∀ T s, v T s = (M.realisedValue θ T fun ϑ ↦
      priorLogRatio (M.sourcePrior ρ T θ) (M.sourcePrior ρ T ϑ) s) / ENNReal.ofReal (Real.log T)) :
    Tendsto (fun T : ℕ ↦ ∫⁻ s, ((v T s - M.value θ (sizeRatio T s)) +
      (M.value θ (sizeRatio T s) - v T s)) ∂(M.sourcePrior ρ T θ)) atTop (𝓝 0) := by
  cases nonempty_fintype Θ
  have : Nonempty Θ := ⟨θ⟩
  have hreg : M.IsRegular θ := (regular_of_dense hK hM hθ).2.2 inferInstance
  obtain ⟨S, hS⟩ := slow_schedule hK hM
  let e := (Fintype.equivFin α).symm
  -- the two values are measurable
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Source ι → ℝ≥0∞, ∀ T s, u T s = M.realisedValue θ T fun ϑ ↦
      priorLogRatio (M.sourcePrior ρ T θ) (M.sourcePrior ρ T ϑ) s := ⟨_, fun _ _ ↦ rfl⟩
  have hum (T : ℕ) : Measurable (u T) := by
    rw [funext (hu T)]
    exact measurable_realisedValue fun ϑ ↦ P016.measurable_priorLogRatio _ _
  have hvu (T : ℕ) (s : Source ι) : v T s = u T s / ENNReal.ofReal (Real.log T) := by rw [hv, hu]
  have hvm (T : ℕ) : Measurable (v T) := by
    rw [funext (hvu T)]
    exact (hum T).div_const _
  have hVm (T : ℕ) : Measurable fun s : Source ι ↦ M.value θ (sizeRatio T s) := by
    simp only [hreg.2]
    exact (continuous_closedValue hK hM hθ).measurable.comp (measurable_sizeRatio T)
  have hVtop (T : ℕ) (s : Source ι) : M.value θ (sizeRatio T s) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (value_le_valueBound hK hM hθ _)
  have hlog : ∀ᶠ T : ℕ in atTop, 0 < Real.log T :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  have hRm (T : ℕ) : Measurable fun x : Source ι × (Fin T → α × ℝ) ↦
      onlineRegret (M.target θ) x.2 := (measurable_onlineRegret (M.target θ) T).comp measurable_snd
  -- the realised value is not much larger than the value
  have hA {ε : ℝ} (hε : 0 < ε) : Tendsto (fun T : ℕ ↦ M.sourcePrior ρ T θ
      {s | M.value θ (sizeRatio T s) + ENNReal.ofReal ε < v T s}) atTop (𝓝 0) := by
    obtain ⟨hcons, -, habs⟩ := exact_upper hK hM hS e hρ
    have h1 := lower_finite hK hM hθ hcons (half_pos hε)
    have h2 := tendsto_measure_of_tendsto_lintegral (fun T ↦ (((hRm T).div_const _).sub
      ((hVm T).comp measurable_fst).ennreal_toReal).abs.ennreal_ofReal) (habs θ hreg) (half_pos hε)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hlog] with T hL
    rw [← priorGame_preimage_fst (M.sourcePrior ρ T θ) (M.target θ)
      (M.sourcePlanTestCommit e S 0 T) T (measurableSet_lt ((hVm T).add_const _) (hvm T))]
    refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have h4 := not_lt.1 fun h ↦ hcon.1 (Set.mem_ofPred.2 h)
    have h5 : |onlineRegret (M.target θ) x.2 / Real.log T -
        (M.value θ (sizeRatio T x.1)).toReal| < ε / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).1 (not_le.1 fun h ↦ hcon.2 (Set.mem_ofPred.2 h))
    rw [← hu] at h4
    refine (Set.mem_ofPred.1 (Set.mem_preimage.1 hx)).not_ge ?_
    rw [hvu, ENNReal.div_le_iff (by simpa using hL) ENNReal.ofReal_ne_top]
    refine h4.trans ?_
    rw [← ENNReal.ofReal_toReal (hVtop T x.1), ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (onlineRegret_nonneg _ _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : onlineRegret (M.target θ) x.2 / Real.log T <
        (M.value θ (sizeRatio T x.1)).toReal + ε / 2 := by linarith [(abs_lt.1 h5).2]
    rw [div_lt_iff₀ hL] at h6
    linarith
  -- the value is not much larger than the realised value
  have hB {ε : ℝ} (hε : 0 < ε) : Tendsto (fun T : ℕ ↦ M.sourcePrior ρ T θ
      {s | v T s + ENNReal.ofReal ε < M.value θ (sizeRatio T s)}) atTop (𝓝 0) := by
    obtain ⟨-, hcons, habs⟩ := finite_upper hK hM hS e (P := M.sourcePrior ρ)
    have h1 := tendsto_priorGame_value_sub_le hK hM hreg hρ hcons (half_pos hε)
    have h2 : Tendsto (fun T : ℕ ↦ ∫⁻ x, ((ENNReal.ofReal (onlineRegret (M.target θ) x.2) -
        u T x.1) + (u T x.1 - ENNReal.ofReal (onlineRegret (M.target θ) x.2))) /
          ENNReal.ofReal (Real.log T) ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ)
            (M.planTestCommit e S 0 (fun T ↦ mixtureEvidence (M.sourcePrior ρ T)) T) T)) atTop
        (𝓝 0) := by
      refine (habs θ hθ u hu).congr' ?_
      filter_upwards [hlog] with T hL
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (by simpa using hL)]
    have h3 := h1.add (tendsto_measure_of_tendsto_lintegral (fun T ↦
      (((hRm T).ennreal_ofReal.sub ((hum T).comp measurable_fst)).add
        (((hum T).comp measurable_fst).sub (hRm T).ennreal_ofReal)).div_const _) h2 (half_pos hε))
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hlog] with T hL
    have hL0 : ENNReal.ofReal (Real.log T) ≠ 0 := by simpa using hL
    rw [← priorGame_preimage_fst (M.sourcePrior ρ T θ) (M.target θ)
      (M.planTestCommit e S 0 (fun T ↦ mixtureEvidence (M.sourcePrior ρ T)) T) T
      (measurableSet_lt ((hvm T).add_const _) (hVm T))]
    refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have h4 := not_lt.1 fun h ↦ hcon.1 (Set.mem_ofPred.2 h)
    have h5 := not_le.1 fun h ↦ hcon.2 (Set.mem_ofPred.2 h)
    refine (Set.mem_ofPred.1 (Set.mem_preimage.1 hx)).not_ge ?_
    have h6 : ENNReal.ofReal (onlineRegret (M.target θ) x.2) ≤
        u T x.1 + ENNReal.ofReal (ε / 2) * ENNReal.ofReal (Real.log T) := by
      rw [← tsub_le_iff_left, ← ENNReal.div_le_iff hL0 ENNReal.ofReal_ne_top]
      exact (ENNReal.div_le_div_right le_self_add _).trans h5.le
    have h7 : ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T) ≤
        v T x.1 + ENNReal.ofReal (ε / 2) := by
      rw [ENNReal.ofReal_div_of_pos hL, ENNReal.div_le_iff hL0 ENNReal.ofReal_ne_top, add_mul, hvu,
        ENNReal.div_mul_cancel hL0 ENNReal.ofReal_ne_top]
      exact h6
    have h8 : (M.value θ (sizeRatio T x.1)).toReal ≤
        onlineRegret (M.target θ) x.2 / Real.log T + ε / 2 := by linarith
    calc M.value θ (sizeRatio T x.1) = ENNReal.ofReal (M.value θ (sizeRatio T x.1)).toReal :=
          (ENNReal.ofReal_toReal (hVtop T x.1)).symm
      _ ≤ ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T) + ENNReal.ofReal (ε / 2) :=
          (ENNReal.ofReal_le_ofReal h8).trans ENNReal.ofReal_add_le
      _ ≤ v T x.1 + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
      _ = _ := by rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  -- the difference tends to `0` in probability, and is bounded up to a term that vanishes in mean
  obtain ⟨H, hHdef⟩ : ∃ H, H = ENNReal.ofReal
      ((∑ k, gap (M.target θ) k) / (2 * minGap (M.target θ) ^ 2)) := ⟨_, rfl⟩
  have hH : H ≠ ∞ := hHdef ▸ ENNReal.ofReal_ne_top
  refine tendsto_lintegral_of_tendsto_measure (H := H + ENNReal.ofReal (M.valueBound θ))
    (D := fun T s ↦ H * (∑ ϑ, EReal.exp (-priorLogRatio (M.sourcePrior ρ T θ)
      (M.sourcePrior ρ T ϑ) s)) / ENNReal.ofReal (Real.log T)) (by finiteness) ?_ ?_ fun ε hε ↦ ?_
  · filter_upwards [hlog] with T hL s
    have hL0 : ENNReal.ofReal (Real.log T) ≠ 0 := by simpa using hL
    have h1 : v T s ≤ H + H * (∑ ϑ, EReal.exp (-priorLogRatio (M.sourcePrior ρ T θ)
        (M.sourcePrior ρ T ϑ) s)) / ENNReal.ofReal (Real.log T) := by
      rw [hv, ENNReal.div_le_iff hL0 ENNReal.ofReal_ne_top, add_mul,
        ENNReal.div_mul_cancel hL0 ENNReal.ofReal_ne_top, ← mul_add, hHdef]
      exact realisedValue_le_mul_add_sum_exp hK hM hθ _
    calc _ ≤ v T s + M.value θ (sizeRatio T s) := add_le_add tsub_le_self tsub_le_self
      _ ≤ _ := add_le_add h1 (value_le_valueBound hK hM hθ _)
      _ = _ := by ring
  · have h0 : Tendsto (fun T : ℕ ↦ H * Fintype.card Θ / ENNReal.ofReal (Real.log T)) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.div tendsto_const_nhds (.inr ENNReal.top_ne_zero)
        (ENNReal.tendsto_ofReal_nhds_top.2 (Real.tendsto_log_atTop.comp
          tendsto_natCast_atTop_atTop)) (.inr (show H * Fintype.card Θ ≠ ∞ by finiteness))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hlog] with T hL
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by simpa using hL),
      lintegral_const_mul _ (measurable_sum_exp_neg (M.sourcePrior ρ T) θ)]
    gcongr
    exact lintegral_sum_exp_neg_le (M.sourcePrior ρ T) θ
  · have h1 := (hA hε).add (hB hε)
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun T ↦ (measure_mono fun s hs ↦ ?_).trans (measure_union_le _ _)
    rcases le_total (v T s) (M.value θ (sizeRatio T s)) with h | h
    · refine .inr (Set.mem_ofPred.2 (lt_tsub_iff_left.1 ?_))
      simpa [tsub_eq_zero_of_le h] using hs
    · refine .inl (Set.mem_ofPred.2 (lt_tsub_iff_left.1 ?_))
      simpa [tsub_eq_zero_of_le h] using hs

end Incognita.P018
