/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.UpperBound
public import Incognita.P010.Separation
public import Incognita.P013.EmptyIndexCount
public import Incognita.P013.SuboptimalArmConstant
public import Incognita.TransferBandits.EmpiricalTransfer
public import Incognita.TransferBandits.Examples
public import Incognita.TransferBandits.UnitStacks

/-! # P013, prop:naive: linear regret of the empirical index

[INC-P013, Proposition `prop:naive`]. For the total variation and laws without atoms, almost no
reward is one of the source values, so the two empirical laws of an arm have disjoint supports; when
the arm has more than `2 δ_T / (1 - L)` pulls and at least as many source values, `lem:empty` makes
its index `-∞` (`empiricalIndex_eq_bot`, Step 1 of the paper). Steps 2 and 3 are the count of
`Incognita.P013.EmptyIndexCount`, applied for almost every source data
(`ofReal_le_lintegral_onlineKernel_empiricalTransfer`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits LMLExplore.Identification

open scoped ENNReal Topology

namespace Incognita.P013

/-- The exploration rate is at least `1`. -/
lemma one_le_explorationRate (t : ℕ) : 1 ≤ explorationRate t := by
  have h : 1 < Real.log (max (t : ℝ) 3) :=
    ((Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith [Real.exp_one_lt_d9])).trans_le
      (Real.log_le_log (by norm_num) (le_max_right _ _))
  exact h.le.trans (le_add_of_nonneg_right (Real.log_nonneg h.le))

/-- The empirical law of a visited key is carried by the finite set of the outcomes. -/
lemma empiricalLaw_compl_image {ι κ : Type*} [DecidableEq κ] {u : Finset ι} {x : ι → κ} {y : ι → ℝ}
    {k : κ} (h : (u.filter fun i ↦ x i = k).card ≠ 0) :
    LMLExplore.empiricalLaw u x y k (↑(u.image y) : Set ℝ)ᶜ = 0 := by
  rw [LMLExplore.empiricalLaw_eq_smul_sum h, smul_apply, _root_.sum_apply,
    Finset.sum_eq_zero fun i hi ↦ ?_, smul_zero]
  rw [Measure.dirac_apply' _ (u.image y).measurableSet.compl]
  exact Set.indicator_of_notMem (not_not.2 (Finset.mem_coe.2
    (Finset.mem_image_of_mem y (Finset.mem_filter.1 hi).1))) _

section Bound

variable {α : Type*} [MeasurableSpace α] {l : ℝ}

omit [MeasurableSpace α] in
/-- [INC-P013, proof of Proposition `prop:naive`, Step 1] **An empty index.** If no reward of the
history is a source value of `k`, and the pulls and the source values of `k` are many enough, the
index of `k` is `-∞`. -/
lemma empiricalIndex_eq_bot (hl : l ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} {s : Source α}
    {h : Fin t → α × ℝ} {k : α} (hs : ∀ j < s.1 k, s.2 k j ∈ Set.Icc (0 : ℝ) 1)
    (hh : ∀ i, (h i).2 ∈ Set.Icc (0 : ℝ) 1) (hsh : ∀ i, ∀ j < s.1 k, (h i).2 ≠ s.2 k j)
    (hn : 1 ≤ onlineCount k h) (hn' : 1 ≤ s.1 k)
    (hsmall : explorationRate t / onlineCount k h + explorationRate t / s.1 k < 1 - l) :
    empiricalIndex unitTvClass (fun _ ↦ l) t (s, h) k = ⊥ := by
  classical
  have h1 : (Finset.univ.filter fun i ↦ (h i).1 = k).card ≠ 0 := by
    have : onlineCount k h = (Finset.univ.filter fun i ↦ (h i).1 = k).card := by
      unfold onlineCount
      congr
    omega
  have h2 : ((Finset.range (s.1 k)).filter fun _ ↦ (() : Unit) = ()).card ≠ 0 := by
    simp only [Finset.filter_true, Finset.card_range]
    omega
  have hP := empiricalLaw_compl_image (x := fun i ↦ (h i).1) (y := fun i ↦ (h i).2) h1
  have hP' := empiricalLaw_compl_image (x := fun _ ↦ ()) (y := s.2 k) h2
  have hpr := LMLExplore.isProbabilityMeasure_empiricalLaw_of_card_ne_zero
    (x := fun i ↦ (h i).1) (y := fun i ↦ (h i).2) h1
  have hpr' := LMLExplore.isProbabilityMeasure_empiricalLaw_of_card_ne_zero (x := fun _ ↦ ())
    (y := s.2 k) h2
  have hmem : ∀ y ∈ Finset.univ.image fun i ↦ (h i).2, y ∈ Set.Icc (0 : ℝ) 1 := by simpa using hh
  have hmem' : ∀ y ∈ (Finset.range (s.1 k)).image (s.2 k), y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa using hs
  have hbot := unitLawIndex_eq_bot (P := ⟨_, hpr⟩) (P' := ⟨_, hpr'⟩)
    (mem_unitIntervalLaws_of_compl_eq_zero hmem hP)
    (mem_unitIntervalLaws_of_compl_eq_zero hmem' hP') hP hP' (by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, not_exists, not_and]
      rintro _ ⟨i, rfl⟩ j hj hij
      exact hsh i j hj hij.symm) hn hn' (one_pos.trans_le (one_le_explorationRate t)) hl hsmall
  rw [← hbot]
  unfold empiricalIndex
  congr

variable [Fintype α] [Nonempty α] [MeasurableSingletonClass α] {ν : Kernel α ℝ}

/-- [INC-P013, proof of Proposition `prop:naive`] **The bound, given the source.** For source data
`s` with values in `[0, 1]` and at least `2 δ_T / (1 - L)` values for each arm, the expected number
of pulls of `a` is at least `T/2 - 4 δ_T / (1 - L) - 2`. -/
lemma ofReal_le_lintegral_onlineKernel_empiricalTransfer (hK : Fintype.card α = 2) {i a : α}
    (hia : i ≠ a) (hl : l ∈ Set.Ioo (0 : ℝ) 1) (hν : ν ∈ unitBandits α)
    (hatom : ∀ k x, ν k {x} = 0) (T : ℕ) {s : Source α}
    (hs : ∀ k, ∀ j < s.1 k, s.2 k j ∈ Set.Icc (0 : ℝ) 1)
    (hsize : ∀ k, 2 * explorationRate T / (1 - l) ≤ s.1 k) :
    ENNReal.ofReal ((T : ℝ) / 2 - 4 * explorationRate T / (1 - l) - 2) ≤
      ∫⁻ h, (onlineCount a h : ℝ≥0∞) ∂(onlineKernel
        (empiricalTransfer unitTvClass_mem_unitDistanceClasses fun _ : α ↦ l) ν T s) := by
  classical
  have := hν.1
  have hl1 : 0 < 1 - l := by linarith [hl.2]
  have hδ := one_le_explorationRate T
  set M := 2 * explorationRate T / (1 - l) with hM_def
  have hM : 1 ≤ M := by
    rw [hM_def, le_div_iff₀ hl1]
    linarith [hl.1]
  set m := ⌊M⌋₊ with hm_def
  have hm1 : 1 ≤ m := (Nat.one_le_floor_iff M).2 hM
  -- the points of `[0, 1]` that are not source values
  set V : Finset ℝ := Finset.univ.biUnion fun k ↦ (Finset.range (s.1 k)).image (s.2 k) with hV
  have hR (k : α) : ∀ᵐ x ∂(ν k), x ∈ Set.Icc (0 : ℝ) 1 \ (V : Set ℝ) := by
    have : NullSingletonClass (ν k) := ⟨hatom k⟩
    filter_upwards [hν.2 k, measure_eq_zero_iff_ae_notMem.1 (V.measure_zero (ν k))] with x h1 h2
    exact ⟨h1, h2⟩
  have hD (t : ℕ) := P010.ae_onlineKernel_reward_mem
    (empiricalTransfer unitTvClass_mem_unitDistanceClasses fun _ : α ↦ l) (ν := ν) s
      (R := fun _ ↦ Set.Icc (0 : ℝ) 1 \ (V : Set ℝ))
      (fun _ ↦ measurableSet_Icc.diff V.measurableSet) hR t
  have hcount := natCast_sub_le_lintegral_onlineCount hK hia
    (empiricalTransfer unitTvClass_mem_unitDistanceClasses fun _ : α ↦ l) ν s (le_refl (2 * m + 1))
    (fun t ↦ {h | ¬ ∀ i : Fin t, (h i).2 ∈ Set.Icc (0 : ℝ) 1 \ (V : Set ℝ)}) T
    (fun t ht htT h hh k j hkj hk ↦ by
      rw [Set.mem_ofPred_eq, not_not] at hh
      rw [empiricalTransfer_policy]
      refine inv_two_le_indexPolicyMeasure hK (by omega) hkj
        (empiricalIndex_eq_bot hl (hs k) (fun i ↦ (hh i).1) (fun i j hj hij ↦ (hh i).2 ?_)
          (by omega) ?_ ?_)
      · rw [hij]
        exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k,
          Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)⟩)
      · exact_mod_cast hM.trans (hsize k)
      · have hn : M < onlineCount k h :=
          (Nat.lt_floor_add_one M).trans_le (by exact_mod_cast hk)
        have hδt : explorationRate t ≤ explorationRate T := explorationRate_mono htT.le
        have key : explorationRate T / M = (1 - l) / 2 := by rw [hM_def]; field_simp
        have h1 : explorationRate t / onlineCount k h < (1 - l) / 2 := by
          rw [← key]
          exact div_lt_div₀' hδt hn (by linarith) (by linarith)
        have h2 : explorationRate t / s.1 k ≤ (1 - l) / 2 := by
          rw [← key]
          exact div_le_div₀ (by linarith) hδt (by linarith) (hsize k)
        linarith)
  rw [Finset.sum_eq_zero fun t _ ↦ ae_iff.1 (hD t), add_zero] at hcount
  set E := ∫⁻ h, (onlineCount a h : ℝ≥0∞) ∂(onlineKernel
    (empiricalTransfer unitTvClass_mem_unitDistanceClasses fun _ : α ↦ l) ν T s) with hE_def
  have hE : E ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top T) ?_
    refine (lintegral_mono fun h ↦ Nat.cast_le.2 (P002.onlineCount_le a h)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  rw [ENNReal.ofReal_le_iff_le_toReal hE]
  have h1 := ENNReal.toReal_mono (by finiteness) hcount
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hE (by finiteness), ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h1
  have h2 : (T : ℝ) ≤ (2 * m + 1 : ℕ) + (T - (2 * m + 1) : ℕ) := by
    exact_mod_cast (by omega : T ≤ 2 * m + 1 + (T - (2 * m + 1)))
  have h3 : (m : ℝ) ≤ M := Nat.floor_le (by linarith)
  have h4 : 4 * explorationRate T / (1 - l) = 2 * M := by rw [hM_def]; ring
  push_cast at h1 h2
  rw [h4]
  linarith

end Bound

/-- [INC-P013, Proposition `prop:naive`] With the total variation and laws without atoms, the
learner with the empirical index pulls the worse of two arms at least `T/2 - O(log T)` times in
expectation; it is not consistent. -/
theorem empirical_linear_regret {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : Fintype.card α = 2) {i a : α} (hia : i ≠ a)
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1) {ν : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hatom : ∀ k x, ν k {x} = 0) (hμ : (ν a)[id] < (ν i)[id]) :
    (ν, ν) ∈ unitDriftClass unitTvClass (fun _ : α ↦ l) ∧
    (∀ T : ℕ, 3 ≤ T → ∀ N : SourceSpace α → α → ℕ, Measurable N →
      (∀ᵐ ω ∂(sourceMeasure ν), ∀ k, 2 * explorationRate T / (1 - l) ≤ N ω k) →
      ENNReal.ofReal ((T : ℝ) / 2 - 4 * explorationRate T / (1 - l) - 2) ≤
        ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν N ν
          (empiricalTransfer unitTvClass_mem_unitDistanceClasses fun _ ↦ l) T)) ∧
    ∀ N' : ℕ → α → ℕ, (∀ T k, N' T k = ⌈2 * explorationRate T / (1 - l)⌉₊) →
      (∀ k, Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (2 / (1 - l)))) ∧
      ¬ IsConsistentOnSizes (unitDriftClass unitTvClass (fun _ : α ↦ l)) N'
        (empiricalTransfer unitTvClass_mem_unitDistanceClasses fun _ ↦ l) := by
  have := hν.1
  have hl1 : 0 < 1 - l := by linarith [hl.2]
  have hbound : ∀ T : ℕ, 3 ≤ T → ∀ N : SourceSpace α → α → ℕ, Measurable N →
      (∀ᵐ ω ∂(sourceMeasure ν), ∀ k, 2 * explorationRate T / (1 - l) ≤ N ω k) →
      ENNReal.ofReal ((T : ℝ) / 2 - 4 * explorationRate T / (1 - l) - 2) ≤
        ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν N ν
          (empiricalTransfer unitTvClass_mem_unitDistanceClasses fun _ ↦ l) T) := by
    intro T _ N hN hsize
    rw [lintegral_gameMeasure_eq hN ν ν _ T (f := fun x ↦ (onlineCount a x.2 : ℝ≥0∞))
      (measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd))]
    calc _ = ∫⁻ _, ENNReal.ofReal ((T : ℝ) / 2 - 4 * explorationRate T / (1 - l) - 2)
          ∂(sourceMeasure ν) := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsize, ae_mem_unitSourceSpace hν.2] with ω h1 h2
        refine ofReal_le_lintegral_onlineKernel_empiricalTransfer hK hia hl hν hatom T
          (fun k j hj ↦ ?_) h1
        simp only [sourceData] at hj ⊢
        rw [ite_eq_left hj]
        exact h2 k j
  refine ⟨mem_unitDriftClass_self (fun _ ↦ hl.1) hν, hbound, fun N' hN' ↦ ⟨fun k ↦ ?_, ?_⟩⟩
  · -- the ceiling does not change the limit
    have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun T : ℕ ↦ 2 * explorationRate T / (1 - l) / Real.log T) atTop
        (𝓝 (2 / (1 - l))) := by
      have h := P002.tendsto_explorationRate_div_log.const_mul (2 / (1 - l))
      rw [mul_one] at h
      exact h.congr fun T ↦ by ring
    have h2 := h1.add (tendsto_inv_atTop_zero.comp hlog)
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [hlog.eventually_gt_atTop 0] with T hT
      rw [hN']
      gcongr
      exact Nat.le_ceil _
    · filter_upwards [hlog.eventually_gt_atTop 0] with T hT
      rw [hN', Function.comp_apply, inv_eq_one_div, ← add_div]
      gcongr
      exact (Nat.ceil_lt_add_one (div_nonneg (by linarith [one_le_explorationRate T]) hl1.le)).le
  · refine not_isConsistentOnSizes_of_eventually_le (mem_unitDriftClass_self (fun _ ↦ hl.1) hν) hμ
      (ε := 1 / 4) (by norm_num) ?_
    -- `δ_T = o(T)`
    have hlim : Tendsto (fun T : ℕ ↦ 4 / (1 - l) * (explorationRate T / Real.log T *
        (Real.log T / T)) + 2 / T) atTop (𝓝 0) := by
      have h := ((P002.tendsto_explorationRate_div_log.mul
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop)).const_mul (4 / (1 - l))).add
            (tendsto_const_div_atTop_nhds_zero_nat 2)
      simpa using h
    filter_upwards [hlim.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num),
      eventually_ge_atTop 3] with T hT hT3
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hbound T hT3 _ measurable_const
      (.of_forall fun _ k ↦ by rw [constSize, hN']; exact Nat.le_ceil _))
    have hT0 : (0 : ℝ) < T := by positivity
    have hlogT : Real.log T ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < T))).ne'
    rw [div_mul_div_cancel₀ hlogT, mul_div_assoc', ← add_div, div_lt_iff₀ hT0] at hT
    have : 4 / (1 - l) * explorationRate T = 4 * explorationRate T / (1 - l) := by ring
    linarith

end Incognita.P013
