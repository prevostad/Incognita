/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.ConstantContinuity
public import Incognita.P013.RefinedUpperBound
public import Incognita.P016.InnerAlternative
public import Incognita.P016.SameLaws
public import Incognita.P016.StrictAlternatives

/-! # P016, thm:main: the sample-path lower bound

Proof of `Incognita.Statements.P016.sample_path_lower_bound` [INC-P016, Theorem `thm:main`],
following the paper.

* `tendsto_box` (Step 2): for `y < D_a(c)`, the event `N_a(T) < y log T`, `N'_a(T) ≤ c log T` has a
  probability that tends to `0`.
* `tendsto_bounded` (Step 1): item (i), by a partition of `[0, B]` into intervals of length `B/n`.
* `tendsto_not_critical` (Steps 3 and 4): item (ii).
* `sample_path_lower_bound`: the theorem; Step 5 is `eventually_lintegral_ofReal_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Identification
open Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P016

section Events

variable {α : Type*} [MeasurableSpace α]

/-- In both drift classes, the pair of laws of one arm can be replaced by a pair strictly inside the
drift bound. -/
lemma mem_class_of_update {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' νt νt' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {a : α} {R R' : Measure ℝ} (hd : unitIpm 𝓕 R R' < L a)
    (hνt : νt ∈ unitBandits α) (hνt' : νt' ∈ unitBandits α) (ha : νt a = R) (ha' : νt' a = R')
    (hk : ∀ k, k ≠ a → νt k = ν k) (hk' : ∀ k, k ≠ a → νt' k = ν' k) : (νt, νt') ∈ I := by
  rcases hI with rfl | rfl <;> refine ⟨hνt, hνt', fun k ↦ ?_⟩ <;> by_cases h : k = a
  · rw [h, ha, ha']
    exact hd.le
  · rw [hk k h, hk' k h]
    exact hνν'.2.2 k
  · rw [h, ha, ha']
    exact hd
  · rw [hk k h, hk' k h]
    exact hνν'.2.2 k

/-- Both drift classes are sets of pairs of instances on `[0, 1]`. -/
lemma class_subset {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) :
    I ⊆ unitBandits α ×ˢ unitBandits α := by
  rcases hI with rfl | rfl <;> exact fun _ hp ↦ ⟨hp.1, hp.2.1⟩

omit [MeasurableSpace α] in
/-- An event that asks `N_a(T) < y log T` with `y ≤ 0` is empty. -/
lemma not_onlineCount_lt {T : ℕ} (a : α) (h : Fin T → α × ℝ) {y : ℝ} (hy : y ≤ 0) :
    ¬ (onlineCount a h : ℝ) < y * Real.log T :=
  not_lt.2 ((mul_nonpos_of_nonpos_of_nonneg hy (Real.log_natCast_nonneg T)).trans
    (Nat.cast_nonneg _))

variable [Fintype α] [MeasurableSingletonClass α]

/-- [INC-P016, proof of Theorem `thm:main`, Step 2] **One alternative.** For `c > 0` and
`y < D_a(c)`, the probability that `N_a(T) < y log T` and `N'_a(T) ≤ c log T` tends to `0`. -/
lemma tendsto_box (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {L : α → ℝ} (hL : ∀ k, 0 < L k) {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {ρ : ℕ → SourceSpace α → α → ℕ}
    {π : ℕ → PriorDataAlgorithm (Source α) α} (hρπ : SourceAssumption I ν' ρ π) {a : α}
    (ha : (ν a)[id] < bestMean ν) (hμ1 : bestMean ν < 1) {y c : ℝ} (hc : 0 < c)
    (hy : y < unitArmConstant 𝓕 L ν ν' a c) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T {x | (onlineCount a x.2 : ℝ) < y * Real.log T ∧
      (sourceCount a x.1 : ℝ) ≤ c * Real.log T}) atTop (𝓝 0) := by
  have hν := (class_subset hI hνν').1
  have hν' := (class_subset hI hνν').2
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  rcases le_or_gt y 0 with hy0 | hy0
  · refine tendsto_const_nhds.congr fun T ↦ ?_
    refine ((congrArg _ ?_).trans measure_empty).symm
    exact Set.eq_empty_of_forall_notMem fun x hx ↦ not_onlineCount_lt a x.2 hy0 hx.1
  obtain ⟨P, hP⟩ : ∃ P : ProbabilityMeasure ℝ, (P : Measure ℝ) = ν a := ⟨⟨ν a, inferInstance⟩, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : ProbabilityMeasure ℝ, (P' : Measure ℝ) = ν' a :=
    ⟨⟨ν' a, inferInstance⟩, rfl⟩
  have hPm : P ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP ▸ hν.2 a)
  have hP'm : P' ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP' ▸ hν'.2 a)
  have hPP' : unitIpm 𝓕 P P' ≤ L a := by
    rw [hP, hP']
    rcases hI with rfl | rfl
    exacts [hνν'.2.2 a, (hνν'.2.2 a).le]
  -- an alternative pair of cost less than `1`
  have hJ : unitProgramme 𝓕 (L a) P P' (bestMean ν) y c < 1 := by
    by_contra h
    rw [hP, hP'] at h
    exact hy.not_ge (P013.unitDriftConstant_le hy0 (not_lt.1 h))
  obtain ⟨⟨Q, Q'⟩, ⟨hQ, hQ', hQμ, hQd⟩, hlt⟩ := by
    simpa only [unitProgramme, iInf_lt_iff, exists_prop] using hJ
  dsimp only at hQ hQ' hQμ hQd hlt
  have hfin : klDiv (P : Measure ℝ) Q ≠ ∞ := fun h ↦ by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hy0).ne', top_add] at hlt
    exact absurd hlt not_top_lt
  have hfin' : klDiv (P' : Measure ℝ) Q' ≠ ∞ := fun h ↦ by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', add_top] at hlt
    exact absurd hlt not_top_lt
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = y * (klDiv (P : Measure ℝ) Q).toReal +
      c * (klDiv (P' : Measure ℝ) Q').toReal := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hm1 : m < 1 := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hfin', ← ENNReal.ofReal_mul hy0.le,
      ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_add (by positivity) (by positivity), ← hm,
      ← ENNReal.ofReal_one] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).1 hlt
  -- the strict pair
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1 - m) / 2 / (y + c) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    have := sub_pos.2 hm1
    positivity
  have hηe : (y + c) * η = (1 - m) / 2 := by
    rw [hη]
    field_simp
  obtain ⟨R, hR, R', hR', hRμ, hRd, hRk, hRk'⟩ := strict_alternatives h𝓕 (hL a) hPm hP'm hPP'
    (hP ▸ ha) hμ1 hQ hQ' hQμ hQd hfin.lt_top hfin'.lt_top hη0
  have hreal : ∀ {u v : ℝ≥0∞}, v ≠ ∞ → u ≤ v + ENNReal.ofReal η → u < ∞ ∧ u.toReal ≤ v.toReal + η :=
    fun {u v} hv h ↦ by
      have htop : v + ENNReal.ofReal η ≠ ∞ := ENNReal.add_ne_top.2 ⟨hv, ENNReal.ofReal_ne_top⟩
      refine ⟨h.trans_lt htop.lt_top, (ENNReal.toReal_mono htop h).trans_eq ?_⟩
      rw [ENNReal.toReal_add hv ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη0.le]
  obtain ⟨hκ, hκle⟩ := hreal hfin hRk
  obtain ⟨hκ', hκ'le⟩ := hreal hfin' hRk'
  rw [hP] at hκ hκle
  rw [hP'] at hκ' hκ'le
  rw [hP, hP'] at hm
  refine tendsto_measure_zero_of_exchange hK (class_subset hI) hνν' hρπ ha hR hR'
    (fun νt νt' h1 h2 h3 h4 h5 h6 ↦ mem_class_of_update hI hνν' hRd h1 h2 h3 h4 h5 h6) hRμ hκ hκ'
    (δ := (1 - m) / 2) ⟨by linarith, by linarith⟩ (Eventually.of_forall fun T x hx ↦ ?_)
  obtain ⟨hx1, hx2⟩ := hx
  have hl := Real.log_natCast_nonneg T
  calc (klDiv (ν a) R).toReal * onlineCount a x.2 + (klDiv (ν' a) R').toReal * sourceCount a x.1
      ≤ (klDiv (ν a) R).toReal * (y * Real.log T) +
          (klDiv (ν' a) R').toReal * (c * Real.log T) := by gcongr
    _ ≤ ((klDiv (ν a) Q).toReal + η) * (y * Real.log T) +
          ((klDiv (ν' a) Q').toReal + η) * (c * Real.log T) := by gcongr
    _ = (m + (y + c) * η) * Real.log T := by rw [hm]; ring
    _ = (1 - (1 - m) / 2) * Real.log T := by rw [hηe]; ring

/-- [INC-P016, Theorem `thm:main`(i)], for `μ⋆ < 1`: Step 1 of the proof. -/
lemma tendsto_bounded (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {L : α → ℝ} (hL : ∀ k, 0 < L k) {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {ρ : ℕ → SourceSpace α → α → ℕ}
    {π : ℕ → PriorDataAlgorithm (Source α) α} (hρπ : SourceAssumption I ν' ρ π) {a : α}
    (ha : (ν a)[id] < bestMean ν) (hμ1 : bestMean ν < 1)
    (hD : ContinuousOn (unitArmConstant 𝓕 L ν ν' a) (Set.Ici 0)) {ε B : ℝ} (hε : 0 < ε)
    (hB : 0 < B) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T {x | (onlineCount a x.2 : ℝ) <
        (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T) - ε) * Real.log T ∧
      (sourceCount a x.1 : ℝ) ≤ B * Real.log T}) atTop (𝓝 0) := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hD.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) (2 * B) ⊆ Set.Ici 0))
  obtain ⟨d, hd0, hd⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (B / d + 1)
  have hBd : 0 < B / d := by positivity
  have hn1 : (1 : ℝ) < n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hstep : B / n < d := by
    rw [div_lt_iff₀ hn0]
    have := (div_lt_iff₀ hd0).1 (show B / d < n by linarith)
    linarith
  have hstepB : B / n ≤ B := div_le_self hB.le hn1.le
  -- the ends `c_r` of the intervals
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun r : ℕ ↦ ((r : ℝ) + 1) * (B / n) := ⟨_, rfl⟩
  have hc0 : ∀ r, 0 < c r := fun r ↦ by rw [hc]; positivity
  have hlim := tendsto_finsetSum (Finset.range (n + 1)) fun r _ ↦
    tendsto_box hK h𝓕 hL hI hνν' hρπ ha hμ1 (hc0 r)
      (y := unitArmConstant 𝓕 L ν ν' a (c r) - ε / 2) (by linarith)
  rw [Finset.sum_const_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 1] with T hT
  have hl : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  refine (measure_mono fun x hx ↦ ?_).trans (measure_biUnion_finset_le _ _)
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sourceCount a x.1 / Real.log T := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huB : u ≤ B := by rw [hu, div_le_iff₀ hl]; exact hx2
  have hux : (sourceCount a x.1 : ℝ) = u * Real.log T := by rw [hu, div_mul_cancel₀ _ hl.ne']
  have hBn : 0 < B / n := by positivity
  have hr1 : (⌊u / (B / n)⌋₊ : ℝ) * (B / n) ≤ u :=
    (le_div_iff₀ hBn).1 (Nat.floor_le (by positivity))
  have hr2 : u < c ⌊u / (B / n)⌋₊ := by
    rw [hc]
    exact (div_lt_iff₀ hBn).1 (Nat.lt_floor_add_one _)
  have hr3 : c ⌊u / (B / n)⌋₊ ≤ u + B / n := by
    rw [hc]
    linarith
  have hrn : ⌊u / (B / n)⌋₊ < n + 1 := by
    refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
    rw [div_le_iff₀ hBn, mul_div_cancel₀ _ hn0.ne']
    exact huB
  have hdist := hd u ⟨hu0, by linarith⟩ (c ⌊u / (B / n)⌋₊) ⟨(hc0 _).le, by linarith⟩
    (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist
  refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hrn)) ⟨?_, ?_⟩
  · rw [← hu] at hx1
    refine hx1.trans_le (mul_le_mul_of_nonneg_right ?_ hl.le)
    linarith [hdist.1]
  · rw [hux]
    exact mul_le_mul_of_nonneg_right hr2.le hl.le

/-- [INC-P016, Theorem `thm:main`(ii)], for `μ⋆ < 1`: Steps 3 and 4 of the proof. -/
lemma tendsto_not_critical (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {ρ : ℕ → SourceSpace α → α → ℕ}
    {π : ℕ → PriorDataAlgorithm (Source α) α} (hρπ : SourceAssumption I ν' ρ π) {a : α}
    (ha : (ν a)[id] < bestMean ν) (hμ1 : bestMean ν < 1)
    (hD : ContinuousOn (unitArmConstant 𝓕 L ν ν' a) (Set.Ici 0))
    (hanti : AntitoneOn (unitArmConstant 𝓕 L ν ν' a) (Set.Ici 0))
    (hcrit : ¬ IsCriticalArm 𝓕 L ν ν' a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T {x | (onlineCount a x.2 : ℝ) <
        (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T) - ε) * Real.log T})
      atTop (𝓝 0) := by
  have hν := (class_subset hI hνν').1
  have hν' := (class_subset hI hνν').2
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  obtain ⟨P, hP⟩ : ∃ P : ProbabilityMeasure ℝ, (P : Measure ℝ) = ν a := ⟨⟨ν a, inferInstance⟩, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : ProbabilityMeasure ℝ, (P' : Measure ℝ) = ν' a :=
    ⟨⟨ν' a, inferInstance⟩, rfl⟩
  have hPm : P ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP ▸ hν.2 a)
  have hP'm : P' ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP' ▸ hν'.2 a)
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0∞, k = unitLimitKinf 𝓕 (L a) (P : Measure ℝ) P' (bestMean ν) :=
    ⟨_, rfl⟩
  obtain ⟨hlow, hlim⟩ := P013.gain_many_samples h𝓕 (hL a) hPm hP'm (hP ▸ ha) hμ1
    (hk.trans (unitLimitKinf_eq_kInfUpper 𝓕 (L a) P P' (bestMean ν)))
  have hkinv : k⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlow 0 le_rfl)
  -- a level `B` beyond which `D_a` is at most `1/𝒦^∞_a + ε/2`
  obtain ⟨B, hBlt, hB⟩ := ((hlim.eventually_lt_const (ENNReal.lt_add_right hkinv
    (ENNReal.ofReal_pos.2 (half_pos hε)).ne')).and (eventually_gt_atTop 0)).exists
  have hDB : unitArmConstant 𝓕 L ν ν' a B < k⁻¹.toReal + ε / 2 := by
    rw [hP, hP', ← ENNReal.ofReal_toReal hkinv,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)] at hBlt
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hBlt
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = k⁻¹.toReal - ε / 2 := ⟨_, rfl⟩
  -- the event `N_a(T) < y log T`
  have hlarge : Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
      {x | (onlineCount a x.2 : ℝ) < y * Real.log T}) atTop (𝓝 0) := by
    rcases le_or_gt y 0 with hy0 | hy0
    · refine tendsto_const_nhds.congr fun T ↦ ?_
      refine ((congrArg _ ?_).trans measure_empty).symm
      exact Set.eq_empty_of_forall_notMem fun x hx ↦ not_onlineCount_lt a x.2 hy0 hx
    have hkb : k < (ENNReal.ofReal y)⁻¹ := by
      rw [← ENNReal.inv_lt_inv, inv_inv, ENNReal.ofReal_lt_iff_lt_toReal hy0.le hkinv]
      linarith
    have hinv : (ENNReal.ofReal y)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hy0).ne'
    have hktop : k < ∞ := hkb.trans hinv.lt_top
    -- the ceiling is above `μ⋆`, since the arm is not critical
    have hceil : bestMean ν < unitCeiling 𝓕 (L a) P' := by
      refine lt_of_le_of_ne ?_ fun h ↦ hcrit ⟨by rw [← hP', ← h], hμ1, by rwa [← hP, ← hP', ← hk]⟩
      obtain ⟨Q, ⟨hQ, hQd, hQμ⟩, -⟩ := by
        simpa only [hk, unitLimitKinf, iInf_lt_iff, exists_prop] using hktop
      exact hQμ.trans (le_csSup ⟨1, mem_upperBounds_unitCeiling 𝓕 (L a) P'⟩ ⟨Q, ⟨hQ, hQd⟩, rfl⟩)
    have hμ0 : 0 ≤ bestMean ν := (integral_id_mem_Icc_of_ae_mem_Icc (hν.2 a)).1.trans ha.le
    obtain ⟨R, hR, hRμ, hRd, hRk⟩ := exists_inner_alternative h𝓕 (hL a) P hP'm hμ0 hceil
      (hk ▸ hkb)
    rw [hP] at hRk
    have hRtop : klDiv (ν a) R < ∞ := hRk.trans hinv.lt_top
    have hκ0 : 0 ≤ (klDiv (ν a) R).toReal := ENNReal.toReal_nonneg
    have hκ : y * (klDiv (ν a) R).toReal < 1 := by
      have h := (ENNReal.toReal_lt_toReal hRtop.ne hinv).2 hRk
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hy0.le, ← one_div, lt_div_iff₀ hy0] at h
      linarith
    have hprod := mul_nonneg hy0.le hκ0
    refine tendsto_measure_zero_of_exchange hK (class_subset hI) hνν' hρπ ha hR hP'm
      (fun νt νt' h1 h2 h3 h4 h5 h6 ↦ mem_class_of_update hI hνν' hRd h1 h2 h3 h4 h5 h6) hRμ hRtop
      (by rw [hP', klDiv_self]; exact ENNReal.zero_lt_top)
      (δ := (1 - y * (klDiv (ν a) R).toReal) / 2) ⟨by linarith, by linarith⟩
      (Eventually.of_forall fun T x hx ↦ ?_)
    have hl := Real.log_natCast_nonneg T
    have h1 := mul_le_mul_of_nonneg_left (show (onlineCount a x.2 : ℝ) < y * Real.log T from hx).le
      hκ0
    rw [hP', klDiv_self, ENNReal.toReal_zero, zero_mul, add_zero]
    nlinarith
  have hsum := (tendsto_bounded hK h𝓕 hL hI hνν' hρπ ha hμ1 hD hε hB).add hlarge
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 1] with T hT
  have hl : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
  have hx' : (onlineCount a x.2 : ℝ) <
    (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T) - ε) * Real.log T := hx
  rcases le_or_gt (sourceCount a x.1 : ℝ) (B * Real.log T) with h | h
  · exact .inl ⟨hx', h⟩
  · refine .inr (hx'.trans_le (mul_le_mul_of_nonneg_right ?_ hl.le))
    have h1 : B ≤ sourceCount a x.1 / Real.log T := (le_div_iff₀ hl).2 h.le
    have h2 := hanti (Set.mem_Ici.2 hB.le) (Set.mem_Ici.2 (hB.le.trans h1)) h1
    linarith

omit [Fintype α] [MeasurableSingletonClass α] in
/-- If the ratios `N'_j(T)/log T` of a source stack `j` are tight, some level `B > 0` is exceeded
with probability at most `η`, at every horizon `T ≥ 2`. The stacks are indexed by any type. -/
lemma exists_level_of_hasTightRatio_stack {ι : Type*} [MeasurableSpace ι] {ν : Kernel α ℝ}
    {ν' : Kernel ι ℝ} [IsMarkovKernel ν] [IsMarkovKernel ν'] {ρ : ℕ → SourceSpace ι → ι → ℕ}
    (hρ : ∀ T, Measurable (ρ T)) (π : ℕ → PriorDataAlgorithm (Source ι) α) {j : ι}
    (htight : HasTightRatio ν' ρ j) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℕ, 2 ≤ T → sourceGame ν' ρ ν π T
      {x | B < sourceCount j x.1 / Real.log T} ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, hKle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  obtain ⟨B₀, hB₀⟩ := hK.bddAbove
  refine ⟨max B₀ 1, by positivity, fun T hT ↦ ?_⟩
  have hs : MeasurableSet {d : Source ι | max B₀ 1 < sourceCount j d / Real.log T} :=
    measurableSet_lt measurable_const ((measurable_from_top.comp
      ((measurable_pi_apply j).comp measurable_fst)).div_const _)
  have hg : Measurable fun ω ↦ (ρ T ω j : ℝ) / Real.log T :=
    (measurable_from_top.comp ((measurable_pi_apply j).comp (hρ T))).div_const _
  have hfst : (sourceGame ν' ρ ν π T).fst = sourceLaw ν' (ρ T) := by
    rw [sourceGame, priorGame, Measure.fst_compProd]
  calc sourceGame ν' ρ ν π T {x | max B₀ 1 < sourceCount j x.1 / Real.log T}
      = sourceLaw ν' (ρ T) {d | max B₀ 1 < sourceCount j d / Real.log T} := by
        rw [← hfst, Measure.fst_apply hs]
        rfl
    _ = sourceMeasure ν' {ω | max B₀ 1 < (ρ T ω j : ℝ) / Real.log T} := by
        rw [sourceLaw, Measure.map_apply (measurable_sourceData (hρ T)) hs]
        rfl
    _ ≤ (sourceMeasure ν').map (fun ω ↦ (ρ T ω j : ℝ) / Real.log T) Kᶜ := by
        refine le_trans (measure_mono ?_) (Measure.le_map_apply hg.aemeasurable _)
        exact fun ω hω h ↦ (lt_of_lt_of_le hω (hB₀ h)).not_ge (le_max_left _ _)
    _ ≤ _ := hKle _ ⟨T, hT, rfl⟩

omit [Fintype α] [MeasurableSingletonClass α] in
/-- [INC-P016, proof of Theorem `thm:main`, Step 5] If the ratios `N'_a(T)/log T` are tight, some
level `B > 0` is exceeded with probability at most `η`, at every horizon `T ≥ 2`. -/
lemma exists_level_of_hasTightRatio {ν ν' : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel ν']
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : ∀ T, Measurable (ρ T))
    (π : ℕ → PriorDataAlgorithm (Source α) α) {a : α} (htight : HasTightRatio ν' ρ a) {η : ℝ}
    (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℕ, 2 ≤ T → sourceGame ν' ρ ν π T
      {x | B < sourceCount a x.1 / Real.log T} ≤ ENNReal.ofReal η :=
  exists_level_of_hasTightRatio_stack hρ π htight hη

end Events

/-- [INC-P016, Theorem `thm:main`(i); Theorem `thm:main`(ii); Theorem `thm:main`(iii)] A learner
pulls a suboptimal arm at least `(D_a(c) - o(1)) log T` times on the runs where the source delivered
`c log T` samples of it: (i) for bounded `c`; (ii) for every `c` if the arm is not critical; (iii)
in expectation, if the arm is not critical or the ratios are tight. -/
theorem sample_path_lower_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {ρ : ℕ → SourceSpace α → α → ℕ}
    {π : ℕ → PriorDataAlgorithm (Source α) α} (hρπ : SourceAssumption I ν' ρ π) {a : α}
    (ha : (ν a)[id] < bestMean ν) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B → Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
        {x | (onlineCount a x.2 : ℝ) <
            (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T) - ε) * Real.log T ∧
          (sourceCount a x.1 : ℝ) ≤ B * Real.log T}) atTop (𝓝 0)) ∧
    (¬ IsCriticalArm 𝓕 L ν ν' a → ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
        {x | (onlineCount a x.2 : ℝ) <
          (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T) - ε) * Real.log T})
        atTop (𝓝 0)) ∧
    (¬ IsCriticalArm 𝓕 L ν ν' a ∨ HasTightRatio ν' ρ a → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      ∫⁻ x, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
          ∂(sourceGame ν' ρ ν π T) ≤
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) /
          ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε) := by
  have hν := (class_subset hI hνν').1
  have hν' := (class_subset hI hνν').2
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have hne : Nonempty α := ⟨a⟩
  have hρm : ∀ T, Measurable (ρ T) := fun T ↦ by
    rcases hρπ with h | h
    exacts [(h.1 T).measurable, h.1 T]
  have hgame : ∀ T, IsProbabilityMeasure (sourceGame ν' ρ ν π T) := fun T ↦ by
    unfold sourceGame
    infer_instance
  have hbest : bestMean ν ≤ 1 := P008.bestMean_le_one hν
  have hD0 : ∀ c, 0 ≤ unitArmConstant 𝓕 L ν ν' a c := fun c ↦
    Real.sInf_nonneg fun _ hx ↦ hx.1.le
  obtain ⟨P, hP⟩ : ∃ P : ProbabilityMeasure ℝ, (P : Measure ℝ) = ν a := ⟨⟨ν a, inferInstance⟩, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : ProbabilityMeasure ℝ, (P' : Measure ℝ) = ν' a :=
    ⟨⟨ν' a, inferInstance⟩, rfl⟩
  have hPm : P ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP ▸ hν.2 a)
  have hP'm : P' ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP' ▸ hν'.2 a)
  -- items (i) and (ii), and `D_a ≤ D_a(0)`
  obtain ⟨h1, h2, hle⟩ : (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B → Tendsto
      (fun T : ℕ ↦ sourceGame ν' ρ ν π T {x | (onlineCount a x.2 : ℝ) <
          (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T) - ε) * Real.log T ∧
        (sourceCount a x.1 : ℝ) ≤ B * Real.log T}) atTop (𝓝 0)) ∧
      (¬ IsCriticalArm 𝓕 L ν ν' a → ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
        {x | (onlineCount a x.2 : ℝ) <
          (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T) - ε) * Real.log T})
        atTop (𝓝 0)) ∧
      ∀ c, 0 ≤ c → unitArmConstant 𝓕 L ν ν' a c ≤ unitArmConstant 𝓕 L ν ν' a 0 := by
    rcases hbest.lt_or_eq with hμ1 | hμ1
    · obtain ⟨hcont, hanti⟩ := P013.constant_continuous h𝓕 (hL a) hPm hP'm (hP ▸ ha) hμ1
      rw [hP, hP'] at hcont hanti
      exact ⟨fun ε hε B hB ↦ tendsto_bounded hK h𝓕 hL hI hνν' hρπ ha hμ1 hcont hε hB,
        fun hcrit ε hε ↦ tendsto_not_critical hK h𝓕 hL hI hνν' hρπ ha hμ1 hcont hanti hcrit hε,
        fun c hc ↦ hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hc) hc⟩
    · -- for `μ⋆ = 1` the constant is `0`
      have hzero : ∀ c, unitArmConstant 𝓕 L ν ν' a c = 0 := fun c ↦ by
        refine le_antisymm (le_of_forall_pos_le_add fun x hx ↦ ?_) (hD0 c)
        rw [zero_add]
        refine P013.unitDriftConstant_le hx (le_iInf₂ fun p hp ↦ ?_)
        have h : klDiv (ν a) p.1 = ∞ := by
          have hP1 : (P : Measure ℝ)[id] < 1 := by rwa [hP, ← hμ1]
          rw [← hP, ← top_le_iff, ← P013.kInfUpper_one_eq_top hP1]
          exact kInfUpper_le hp.1 (hμ1 ▸ hp.2.2.1)
        rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hx).ne', top_add]
        exact le_top
      have hempty : ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, ∀ x : Source α × (Fin T → α × ℝ),
          ¬ (onlineCount a x.2 : ℝ) <
            (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T) - ε) * Real.log T :=
        fun ε hε T x ↦ not_onlineCount_lt a x.2 (by rw [hzero]; linarith)
      refine ⟨fun ε hε B _ ↦ tendsto_const_nhds.congr fun T ↦ ?_,
        fun _ ε hε ↦ tendsto_const_nhds.congr fun T ↦ ?_, fun c _ ↦ by rw [hzero, hzero]⟩ <;>
      refine ((congrArg _ ?_).trans measure_empty).symm
      · exact Set.eq_empty_of_forall_notMem fun x hx ↦ hempty ε hε T x hx.1
      · exact Set.eq_empty_of_forall_notMem fun x hx ↦ hempty ε hε T x hx
  refine ⟨h1, h2, fun hor ε hε ↦ ?_⟩
  have hratio : ∀ (T : ℕ) (x : Source α × (Fin T → α × ℝ)),
      (0 : ℝ) ≤ sourceCount a x.1 / Real.log T := fun T x ↦
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)
  refine eventually_lintegral_ofReal_le (μ := fun T ↦ sourceGame ν' ρ ν π T)
    (N := fun T x ↦ onlineCount a x.2)
    (Z := fun T x ↦ unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
    (fun T ↦ (measurable_onlineCount a).comp measurable_snd) (hD0 0)
    (fun T x ↦ hle _ (hratio T x)) (fun ε hε η hη ↦ ?_) hε
  rcases hor with hcrit | htight
  · exact ⟨_, (h2 hcrit ε hε).eventually_le_const (ENNReal.ofReal_pos.2 hη),
      fun T x hx ↦ not_lt.1 hx⟩
  · obtain ⟨B, hB, hBle⟩ := exists_level_of_hasTightRatio (ν := ν) hρm π htight (half_pos hη)
    refine ⟨fun T ↦ {x | (onlineCount a x.2 : ℝ) <
          (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T) - ε) * Real.log T ∧
        (sourceCount a x.1 : ℝ) ≤ B * Real.log T} ∪ {x | B < sourceCount a x.1 / Real.log T},
      ?_, fun T x hx ↦ ?_⟩
    · filter_upwards [(h1 ε hε B hB).eventually_le_const (ENNReal.ofReal_pos.2 (half_pos hη)),
        eventually_ge_atTop 2] with T hT hT2
      refine (measure_union_le _ _).trans ((add_le_add hT (hBle T hT2)).trans_eq ?_)
      rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]
    · by_contra! hlt
      refine hx (.inl ⟨hlt, ?_⟩)
      have hle' : (sourceCount a x.1 : ℝ) / Real.log T ≤ B := not_lt.1 fun h ↦ hx (.inr h)
      rcases (Real.log_natCast_nonneg T).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at hlt
        exact absurd hlt (Nat.cast_nonneg _).not_gt
      · exact (div_le_iff₀ h0).1 hle'

end Incognita.P016
