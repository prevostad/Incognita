/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.CappedUpperBound
public import Incognita.P016.SamplePathLowerBound
public import Incognita.P016.StoppingProperty

/-! # P016, cor:exact: exact asymptotics for random sizes

Proof of `Incognita.Statements.P016.exact_asymptotics` [INC-P016, Corollary `cor:exact`], following
the paper.

* `continuousOn_antitoneOn_unitArmConstant`: `D_a` is continuous and nonincreasing on `[0, ∞)`, also
  when `μ⋆ = 1`.
* `cappedTransfer_isConsistentUnder`: Capped-Transfer is consistent on `Θ` for every source
  strategy.
* `tendsto_measure_onlineCount_lt`: items (i) and (ii) of Theorem `thm:main` together, for an arm
  that is not critical or has tight ratios.
* `lintegral_ofReal_abs_sub_le`: the identity `|y| = y + 2 (-y)_+`, integrated.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Identification
open Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P016

section Constant

variable {α : Type*} [MeasurableSpace α] {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {ν ν' : Kernel α ℝ} {a : α}

/-- [INC-P013, Lemma `lem:D-cont`] For a suboptimal arm, `D_a` is continuous and nonincreasing on
`[0, ∞)`, also when `μ⋆ = 1`, where it is `0`. -/
lemma continuousOn_antitoneOn_unitArmConstant (h𝓕 : 𝓕 ∈ unitDistanceClasses) (hL : 0 < L a)
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) (ha : (ν a)[id] < bestMean ν) :
    ContinuousOn (unitArmConstant 𝓕 L ν ν' a) (Set.Ici 0) ∧
      AntitoneOn (unitArmConstant 𝓕 L ν ν' a) (Set.Ici 0) := by
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have : Nonempty α := ⟨a⟩
  rcases (P008.bestMean_le_one hν).lt_or_eq with hμ | hμ
  · exact P013.constant_continuous h𝓕 hL (P := ⟨ν a, inferInstance⟩)
      (P' := ⟨ν' a, inferInstance⟩) (mem_unitIntervalLaws_iff.2 (hν.2 a))
      (mem_unitIntervalLaws_iff.2 (hν'.2 a)) ha hμ
  · have h : unitArmConstant 𝓕 L ν ν' a = fun _ ↦ 0 :=
      funext fun c ↦ unitArmConstant_eq_zero hν ha hμ c
    rw [h]
    exact ⟨continuousOn_const, antitoneOn_const⟩

/-- `D_a(c) ≥ 0`. -/
lemma unitArmConstant_nonneg (c : ℝ) : 0 ≤ unitArmConstant 𝓕 L ν ν' a c :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

end Constant

section Asymptotics

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {𝓕 : Set (ℝ → ℝ)} {L : α → ℝ} {I : Set (Kernel α ℝ × Kernel α ℝ)} {ν ν' : Kernel α ℝ} {a : α}
  {ρ : ℕ → SourceSpace α → α → ℕ}

omit [Fintype α] [MeasurableSingletonClass α] in
/-- The two drift classes are contained in the closed one. -/
lemma class_subset_closed (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) :
    I ⊆ unitClosedDriftClass 𝓕 L := by
  rcases hI with rfl | rfl
  exacts [subset_rfl, unitDriftClass_subset_unitClosedDriftClass]

/-- [INC-P016, proof of Corollary `cor:exact`, consistency] Capped-Transfer is consistent on `Θ` and
on `Θ^<` for every source strategy: since `D_k ≤ D_k(0) < ∞`, its pulls of a suboptimal arm are
`O(log T)` by Theorem `thm:tight`(i). -/
lemma cappedTransfer_isConsistentUnder [Nonempty α] (hK : 2 ≤ Fintype.card α)
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) (hρ : ∀ T, Measurable (ρ T)) :
    IsConsistentUnder I ρ (fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) := by
  intro ν ν' hνν' k hk p hp
  have hΘ := class_subset_closed hI hνν'
  have hν1 : IsMarkovKernel ν := hΘ.1.1
  have hν'1 : IsMarkovKernel ν' := hΘ.2.1.1
  have hanti := (continuousOn_antitoneOn_unitArmConstant h𝓕 (hL k) hΘ.1 hΘ.2.1 hk).2
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = unitArmConstant 𝓕 L ν ν' k 0 + 1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ add_nonneg (unitArmConstant_nonneg 0) zero_le_one
  have hlim : Tendsto (fun T : ℕ ↦ B * (Real.log T / (T : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun T ↦ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)) ?_
  filter_upwards [(capped_upper_bound hK h𝓕 hL S hΘ hk).1 ρ hρ 1 one_pos,
    eventually_ge_atTop 3] with T hT hT3
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hgame : IsProbabilityMeasure
      (sourceGame ν' ρ ν (fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) T) := by
    unfold sourceGame
    infer_instance
  have hle : ∫⁻ x, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' k (sourceCount k x.1 / Real.log T))
      ∂(sourceGame ν' ρ ν (fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) T) ≤
        ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' k 0) := by
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' k 0))
      fun x ↦ ENNReal.ofReal_le_ofReal ?_).trans_eq (by simp)
    have h : (0 : ℝ) ≤ sourceCount k x.1 / Real.log T := by positivity
    exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
  have h := hT.trans (add_le_add_left hle _)
  rw [← ENNReal.ofReal_add (unitArmConstant_nonneg 0) zero_le_one, ← hB,
    P008.lintegral_onlineCount_eq_ofReal, ← ENNReal.ofReal_div_of_pos hlog,
    ENNReal.ofReal_le_ofReal_iff hB0] at h
  rw [← mul_div_assoc]
  gcongr
  exact (div_le_iff₀ hlog).1 h

/-- [INC-P016, Theorem `thm:main`(i), (ii)] If the arm is not critical or its ratios are tight, the
probability that `N_a(T) < (D_a(N'_a(T)/log T) - ε) log T` tends to `0`: by (ii) in the first case,
by (i) with a large level `B` in the second. -/
lemma tendsto_measure_onlineCount_lt (hK : 2 ≤ Fintype.card α) (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (hL : ∀ k, 0 < L k) (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L)
    (hνν' : (ν, ν') ∈ I) {π : ℕ → PriorDataAlgorithm (Source α) α}
    (hρ : ∀ T, Measurable (ρ T)) (hρπ : SourceAssumption I ν' ρ π) (ha : (ν a)[id] < bestMean ν)
    (hor : ¬ IsCriticalArm 𝓕 L ν ν' a ∨ HasTightRatio ν' ρ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T {x | (onlineCount a x.2 : ℝ) <
      (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T) - ε) * Real.log T})
        atTop (𝓝 0) := by
  have hν1 : IsMarkovKernel ν := (class_subset hI hνν').1.1
  have hν'1 : IsMarkovKernel ν' := (class_subset hI hνν').2.1
  obtain ⟨h1, h2, -⟩ := sample_path_lower_bound hK h𝓕 hL hI hνν' hρπ ha
  rcases hor with hcrit | htight
  · exact h2 hcrit ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  obtain ⟨B, hB, hBle⟩ := exists_level_of_hasTightRatio (ν := ν) hρ π htight (half_pos hr)
  filter_upwards [(h1 ε hε B hB).eventually_le_const (ENNReal.ofReal_pos.2 (half_pos hr)),
    eventually_ge_atTop 2] with T hT hT2
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT2)
  refine le_trans ((measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _))
    ((add_le_add hT (hBle T hT2)).trans ?_)
  · rcases le_or_gt ((sourceCount a x.1 : ℝ) / Real.log T) B with h | h
    exacts [.inl ⟨hx, (div_le_iff₀ hlog).1 h⟩, .inr h]
  · rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves]
    exact hrη.le

end Asymptotics

/-- [INC-P016, proof of Corollary `cor:exact`] `|y| = y + 2 (-y)_+`, integrated for `y = X - D` with
`X, D ≥ 0`: if `E[X] ≤ E[D] + e` and `E[D] < ∞`, then `E|X - D| ≤ e + 2 E[(D - X)_+]`. -/
lemma lintegral_ofReal_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X D : Ω → ℝ}
    (hX : Measurable X) (hD : Measurable D) (hX0 : ∀ x, 0 ≤ X x) (hD0 : ∀ x, 0 ≤ D x)
    (hfin : ∫⁻ x, ENNReal.ofReal (D x) ∂μ ≠ ∞) {e : ℝ≥0∞}
    (h : ∫⁻ x, ENNReal.ofReal (X x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (D x) ∂μ + e) :
    ∫⁻ x, ENNReal.ofReal |X x - D x| ∂μ ≤ e + 2 * ∫⁻ x, ENNReal.ofReal (D x - X x) ∂μ := by
  have hpt : ∀ x, ENNReal.ofReal (D x) + ENNReal.ofReal |X x - D x| =
      ENNReal.ofReal (X x) + 2 * ENNReal.ofReal (D x - X x) := fun x ↦ by
    rw [← ENNReal.ofReal_add (hD0 x) (abs_nonneg _)]
    rcases le_total (D x) (X x) with hx | hx
    · rw [abs_of_nonneg (sub_nonneg.2 hx), ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 hx), mul_zero,
        add_zero, add_sub_cancel]
    · rw [abs_of_nonpos (sub_nonpos.2 hx), two_mul,
        ← ENNReal.ofReal_add (sub_nonneg.2 hx) (sub_nonneg.2 hx),
        ← ENNReal.ofReal_add (hX0 x) (add_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx))]
      congr 1
      ring
  refine (ENNReal.add_le_add_iff_left hfin).1 ?_
  rw [← lintegral_add_left hD.ennreal_ofReal, lintegral_congr hpt,
    lintegral_add_left hX.ennreal_ofReal, lintegral_const_mul _
      (show Measurable fun x ↦ ENNReal.ofReal (D x - X x) from (hD.sub hX).ennreal_ofReal),
    ← add_assoc]
  gcongr

/-- [INC-P016, Corollary `cor:exact`] For size rules, if the arm is not critical or its ratios are
tight, Capped-Transfer is consistent and `N_a(T)/log T - D_a(N'_a(T)/log T) → 0` in `L¹`; every
consistent learner pulls the arm at least `(E[D_a(N'_a(T)/log T)] - o(1)) log T` times on
average. -/
theorem exact_asymptotics {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass 𝓕 L ∨ I = unitDriftClass 𝓕 L) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ) {a : α}
    (ha : (ν a)[id] < bestMean ν) (hcrit : ¬ IsCriticalArm 𝓕 L ν ν' a ∨ HasTightRatio ν' ρ a) :
    IsConsistentUnder I ρ (fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) ∧
    Tendsto (fun T : ℕ ↦ ∫⁻ x, ENNReal.ofReal |(onlineCount a x.2 : ℝ) / Real.log T -
        unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T)|
      ∂(sourceGame ν' ρ ν (fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) T)) atTop (𝓝 0) ∧
    ∀ π : ℕ → PriorDataAlgorithm (Source α) α, IsConsistentUnder I ρ π →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
        ∫⁻ x, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
            ∂(sourceGame ν' ρ ν π T) ≤
          (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) /
            ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε := by
  have hρm : ∀ T, Measurable (ρ T) := fun T ↦ (hρ T).measurable
  have hΘ := class_subset_closed hI hνν'
  have hν1 : IsMarkovKernel ν := hΘ.1.1
  have hν'1 : IsMarkovKernel ν' := hΘ.2.1.1
  have hcons := cappedTransfer_isConsistentUnder hK h𝓕 hL S hI hρm
  refine ⟨hcons, ?_, fun π hπ ↦
    (sample_path_lower_bound hK h𝓕 hL hI hνν' (.inl ⟨hρ, hπ⟩) ha).2.2 hcrit⟩
  have hanti := (continuousOn_antitoneOn_unitArmConstant h𝓕 (hL a) hΘ.1 hΘ.2.1 ha).2
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = unitArmConstant 𝓕 L ν ν' a := ⟨_, rfl⟩
  have hD0 : ∀ c, 0 ≤ D c := fun c ↦ hD ▸ unitArmConstant_nonneg c
  have hratio : ∀ (T : ℕ) (x : Source α × (Fin T → α × ℝ)),
      (0 : ℝ) ≤ sourceCount a x.1 / Real.log T := fun T x ↦
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)
  have hDle : ∀ (T : ℕ) (x : Source α × (Fin T → α × ℝ)),
      D (sourceCount a x.1 / Real.log T) ≤ D 0 := fun T x ↦
    hD ▸ hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hratio T x)) (hratio T x)
  obtain ⟨P, hP⟩ : ∃ P : (T : ℕ) → Measure (Source α × (Fin T → α × ℝ)),
      P = sourceGame ν' ρ ν (fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) := ⟨_, rfl⟩
  have hgame : ∀ T, IsProbabilityMeasure (P T) := fun T ↦ by
    rw [hP]
    unfold sourceGame
    infer_instance
  -- the negative part tends to `0` in expectation
  have hneg : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      ∫⁻ x, ENNReal.ofReal (D (sourceCount a x.1 / Real.log T) - onlineCount a x.2 / Real.log T)
        ∂(P T) ≤ ENNReal.ofReal ε := fun ε hε ↦ by
    have h := eventually_lintegral_ofReal_le (μ := P) (N := fun _ _ ↦ 0)
      (Z := fun T x ↦ D (sourceCount a x.1 / Real.log T) - onlineCount a x.2 / Real.log T)
      (fun _ ↦ measurable_const) (hD0 0) (fun T x ↦ (sub_le_self _ (div_nonneg (Nat.cast_nonneg _)
        (Real.log_natCast_nonneg T))).trans (hDle T x)) (fun ε hε η hη ↦
          ⟨_, (hP ▸ tendsto_measure_onlineCount_lt hK h𝓕 hL hI hνν' hρm (.inl ⟨hρ, hcons⟩) ha hcrit
            hε).eventually_le_const (ENNReal.ofReal_pos.2 hη), fun T x hx ↦ ?_⟩) hε
    · simpa using h
    · have hx' := not_lt.1 (show ¬ (onlineCount a x.2 : ℝ) < _ from hx)
      rw [← hD] at hx'
      rcases (Real.log_natCast_nonneg T).eq_or_lt with h0 | h0
      · simp [← h0]
      · have h1 : (onlineCount a x.2 : ℝ) / Real.log T * Real.log T = onlineCount a x.2 :=
          div_mul_cancel₀ _ h0.ne'
        push_cast
        nlinarith
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  filter_upwards [hneg (r / 4) (by positivity), eventually_ge_atTop 2,
    (capped_upper_bound hK h𝓕 hL S hΘ ha).1 ρ hρm (r / 2) (by positivity)] with T h1 hT2 h2
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT2)
  rw [← hP, ← hD] at h2 ⊢
  have hXm : Measurable fun x : Source α × (Fin T → α × ℝ) ↦ (onlineCount a x.2 : ℝ) / Real.log T :=
    (measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd)).div_const _
  have hDm : Measurable fun x : Source α × (Fin T → α × ℝ) ↦
      D (sourceCount a x.1 / Real.log T) :=
    (measurable_from_top (f := fun n : ℕ ↦ D (n / Real.log T))).comp
      ((measurable_pi_apply a).comp (measurable_fst.comp measurable_fst))
  have hEX : ∫⁻ x, ENNReal.ofReal ((onlineCount a x.2 : ℝ) / Real.log T) ∂(P T) =
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(P T)) / ENNReal.ofReal (Real.log T) := by
    simp_rw [ENNReal.ofReal_div_of_pos hlog, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
    exact lintegral_const_mul _ (show Measurable fun x : Source α × (Fin T → α × ℝ) ↦
      (onlineCount a x.2 : ℝ≥0∞) from
        measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd))
  have hfin : ∫⁻ x, ENNReal.ofReal (D (sourceCount a x.1 / Real.log T)) ∂(P T) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := D 0))
      ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hDle T x)).trans_eq (by simp))
  refine (lintegral_ofReal_abs_sub_le hXm hDm (fun _ ↦ by positivity) (fun _ ↦ hD0 _) hfin
    (hEX.trans_le h2)).trans (le_trans ?_ hrη.le)
  calc ENNReal.ofReal (r / 2) + 2 * ∫⁻ x, ENNReal.ofReal
        (D (sourceCount a x.1 / Real.log T) - onlineCount a x.2 / Real.log T) ∂(P T)
      ≤ ENNReal.ofReal (r / 2) + 2 * ENNReal.ofReal (r / 4) := by gcongr
    _ = ENNReal.ofReal r := by
        rw [two_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Incognita.P016
