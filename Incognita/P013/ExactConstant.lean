/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P008.ChangeOfMeasure
public import Incognita.P013.LowerBound
public import Incognita.P013.RefinedUpperBound

/-! # P013: the refined learners attain the lower bound

`exact_constant` [INC-P013, Corollary `cor:exact`, consistency and counts]: the rounded learners
belong to `Cons(N')` for all deterministic sizes, by Theorem `thm:refined`(i) and
`𝒦_inf(ν_k, μ⋆) > 0`; their pulls of a suboptimal arm are `(D_a(c_a) + o(1)) log T`, by Theorem
`thm:refined`(ii) and Proposition `prop:lower`, which also bounds the pulls of every learner of
`Cons(N')`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-- [INC-P013, Corollary `cor:exact`, consistency] The rounded learners belong to `Cons(N')` for all
deterministic sizes `N'`: their pulls of a suboptimal arm are `O(log T)`. -/
lemma isConsistentOnSizes_roundedTransfer {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {M : ℕ → ℕ} {δ : ℕ → ℝ}
    (hM : IsRoundedSchedule M δ) (N' : ℕ → α → ℕ) :
    IsConsistentOnSizes (unitDriftClass 𝓕 L) N' (roundedTransfer 𝓕 L M δ) := by
  intro ν ν' hΘ k hk p hp
  have hν : ν ∈ unitBandits α := hΘ.1
  have hν' : ν' ∈ unitBandits α := hΘ.2.1
  have hd : ∀ k, unitIpm 𝓕 (ν k) (ν' k) < L k := hΘ.2.2
  have := hν.1
  have := hν'.1
  obtain ⟨i, hi⟩ : ∃ i, (ν i)[id] = bestMean ν := exists_eq_ciSup_of_finite
  have hup := limsup_pulls_div_log_le_inv hK h𝓕 hL hν hν' hi (hd i) hM
    (N' := fun T ↦ constSize (N' T)) (fun _ ↦ measurable_const) hk (P := ⟨ν k, inferInstance⟩) rfl
  set I := (kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
    ⟨ν k, inferInstance⟩ (bestMean ν))⁻¹
  have hfin : I ≠ ∞ := ENNReal.inv_ne_top.2 (kInfUpper_unitIntervalLaws_pos
    (P := ⟨ν k, inferInstance⟩) (mem_unitIntervalLaws_iff.2 (hν.2 k)) hk
    (hi ▸ (mean_mem_Icc hν i).2)).ne'
  have hB : I < ENNReal.ofReal (I.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)
  have hlim : Tendsto (fun T : ℕ ↦ (I.toReal + 1) * (Real.log T / (T : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (I.toReal + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun T ↦ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)) ?_
  filter_upwards [eventually_lt_of_limsup_lt (hup.trans_lt hB), eventually_ge_atTop 3] with T hT hT3
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  rw [P008.lintegral_onlineCount_eq_ofReal, ← ENNReal.ofReal_div_of_pos hlog,
    ENNReal.ofReal_lt_ofReal_iff'] at hT
  rw [← mul_div_assoc]
  gcongr
  exact ((div_lt_iff₀ hlog).1 hT.1).le

/-- [INC-P013, Corollary `cor:exact`, consistency and counts] The refined learners belong to
`Cons(N')` for all deterministic sizes, and their pulls of a suboptimal arm are
`(D_a(c_a) + o(1)) log T`, the least possible in `Cons(N')`. -/
theorem exact_constant {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {M : ℕ → ℕ} {δ : ℕ → ℝ}
    (hM : IsRoundedSchedule M δ) (N' : ℕ → α → ℕ) :
    IsConsistentOnSizes (unitDriftClass 𝓕 L) N' (roundedTransfer 𝓕 L M δ) ∧
    ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ unitDriftClass 𝓕 L → ∀ a, (ν a)[id] < bestMean ν →
      ∀ c : ℝ, 0 ≤ c → Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c) →
      let E : TransferAlgorithm α → ℕ → ℝ≥0∞ := fun π T ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν π T)) / ENNReal.ofReal (Real.log T)
      Tendsto (E (roundedTransfer 𝓕 L M δ)) atTop
        (𝓝 (ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c))) ∧
      ∀ π, IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π →
        ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c) ≤ liminf (E π) atTop := by
  have hcons := isConsistentOnSizes_roundedTransfer hK h𝓕 hL hM N'
  refine ⟨hcons, ?_⟩
  intro ν ν' hΘ a ha c hc hlim E
  have := hΘ.2.1.1
  -- the lower bound, with `c̄_a = c`
  have hlow (π : TransferAlgorithm α) (hπ : IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π) :
      ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c) ≤ liminf (E π) atTop := by
    have hsup := P002.limsup_div_log_eq_ofReal hlim
    have h := lower_bound hK h𝓕 hL N' hπ hΘ ha (by rw [hsup]; exact ENNReal.ofReal_lt_top)
    rwa [hsup, ENNReal.toReal_ofReal hc] at h
  refine ⟨tendsto_of_le_liminf_of_limsup_le (hlow _ hcons) ?_, hlow⟩
  -- the upper bound, with an optimal arm: constant sizes converge in measure
  obtain ⟨i, hi⟩ : ∃ i, (ν i)[id] = bestMean ν := exists_eq_ciSup_of_finite
  refine (refined_upper_bound hK h𝓕 hL hΘ.1 hΘ.2.1 hi (hΘ.2.2 i) hM
    (N' := fun T ↦ constSize (N' T)) (fun _ ↦ measurable_const) ha
      (P := ⟨ν a, hΘ.1.1.isProbabilityMeasure a⟩) rfl).2.2 c hc ?_
  exact tendstoInMeasure_of_tendsto_ae (f := fun (T : ℕ) _ ↦ (N' T a : ℝ) / Real.log T)
    (fun _ ↦ aestronglyMeasurable_const) (.of_forall fun _ ↦ hlim)

end Incognita.P013
