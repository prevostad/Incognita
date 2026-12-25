/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.EmpiricalLinearRegret
public import Incognita.P013.GridBarrierRound

/-! # P013, prop:grid-barrier: grids of size `log t` are too fine for total variation

[INC-P013, Proposition `prop:grid-barrier`]. The one-round bound of
`Incognita.P013.GridBarrierRound` holds at every round `t₀ ≤ t < T`; the count of
`Incognita.P013.EmptyIndexCount`, integrated over the seed and the source
(`natCast_sub_le_lintegral_roundedTransfer`), gives at a finite horizon
`E[N_a(T)] ≥ (T - t₀)/2 - m₀ - 2` (`ofReal_le_lintegral_roundedTransfer`). As in the paper,
`m₀ = ⌈(60 A / η²) log T⌉` and `t₀ = ⌈T / log T⌉` (`eventually_barrier_conditions`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology unitInterval

namespace Incognita.P013

/-- Integration of the count of `natCast_sub_le_lintegral_seededTransfer` over a probability space:
`G` is the number of pulls and `H t k` the probability of the event of the round `t` and the arm
`k`, given the point of the space. -/
lemma le_lintegral_add_of_forall_le {α Ω : Type*} [Fintype α] (hK : Fintype.card α = 2)
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Ω → ℝ≥0∞} (hG : Measurable G)
    {H : ℕ → α → Ω → ℝ≥0∞} (hH : ∀ t k, Measurable (H t k)) {C c ε : ℝ≥0∞} {t₀ T : ℕ}
    (hle : ∀ q, C ≤ 2 * (G q + c) + ∑ t ∈ Finset.Ico t₀ T, ∑ k, H t k q)
    (hε : ∀ t, t₀ ≤ t → t < T → ∀ k, ∫⁻ q, H t k q ∂μ ≤ ε) :
    C ≤ 2 * (∫⁻ q, G q ∂μ + c) + T * (2 * ε) := by
  calc C
  _ = ∫⁻ _, C ∂μ := by rw [lintegral_const, measure_univ, mul_one]
  _ ≤ ∫⁻ q, (2 * (G q + c) + ∑ t ∈ Finset.Ico t₀ T, ∑ k, H t k q) ∂μ := lintegral_mono hle
  _ = 2 * (∫⁻ q, G q ∂μ + c) + ∑ t ∈ Finset.Ico t₀ T, ∑ k, ∫⁻ q, H t k q ∂μ := by
    rw [lintegral_add_left ((hG.add_const _).const_mul 2), lintegral_const_mul _ (hG.add_const _),
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ fun t _ ↦ Finset.measurable_sum _ fun k _ ↦ hH t k]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ lintegral_finsetSum _ fun k _ ↦ hH t k
  _ ≤ _ := by
    gcongr
    refine (Finset.sum_le_card_nsmul _ _ (2 * ε) fun t ht ↦ ?_).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ht
      refine (Finset.sum_le_card_nsmul _ _ ε fun k _ ↦ hε t h1 h2 k).trans_eq ?_
      rw [Finset.card_univ, hK, nsmul_eq_mul, Nat.cast_ofNat]
    · rw [Nat.card_Ico, nsmul_eq_mul]
      gcongr
      exact Nat.sub_le _ _

section Game

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {M : ℕ → ℕ} {δ : ℕ → ℝ} {ν : Kernel α ℝ} {i a : α}

/-- [INC-P013, proof of Proposition `prop:grid-barrier`, Steps 4 and 5] The count for the rounded
learner, for a fixed seed and fixed source data. -/
lemma natCast_sub_le_lintegral_seededTransfer (hK : Fintype.card α = 2) (hia : i ≠ a)
    (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν] (w : RoundingSeed α)
    (s : Source α) {m₀ t₀ : ℕ} (hm₀ : 1 ≤ m₀) (ht₀ : 2 * m₀ + 1 ≤ t₀) (T : ℕ) :
    ((T - t₀ : ℕ) : ℝ≥0∞) ≤
      2 * (∫⁻ x, (onlineCount a x : ℝ≥0∞) ∂(onlineKernel (seededTransfer 𝓕 L M δ w) ν T s) +
        (m₀ + 1 : ℕ)) + ∑ t ∈ Finset.Ico t₀ T, ∑ k,
          onlineKernel (seededTransfer 𝓕 L M δ w) ν t s
            {x | m₀ < onlineCount k x ∧ gridIndex 𝓕 L M δ w t (s, x) k ≠ ⊥} := by
  refine (natCast_sub_le_lintegral_onlineCount hK hia (seededTransfer 𝓕 L M δ w) ν s ht₀
    (fun t ↦ ⋃ k, {x | m₀ < onlineCount k x ∧ gridIndex 𝓕 L M δ w t (s, x) k ≠ ⊥}) T
      fun t h1 _ x hx k j hkj hk ↦ ?_).trans ?_
  · rw [seededTransfer_policy]
    refine inv_two_le_indexPolicyMeasure hK (by omega) hkj ?_
    by_contra hbot
    exact hx (Set.mem_iUnion.2 ⟨k, hk, hbot⟩)
  · gcongr
    exact measure_iUnion_fintype_le _ _

/-- [INC-P013, proof of Proposition `prop:grid-barrier`, Steps 4 and 5] **The count for the rounded
learner.** Suppose that at every round `t₀ ≤ t < T`, each arm has more than `m₀` pulls and an index
other than `-∞` with probability at most `ε`. Then
`T - t₀ ≤ 2 (E[N_a(T)] + m₀ + 1) + 2 T ε`. -/
lemma natCast_sub_le_lintegral_roundedTransfer (hK : Fintype.card α = 2) (hia : i ≠ a)
    (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (ν' ν : Kernel α ℝ) [IsMarkovKernel ν'] [IsMarkovKernel ν]
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) {m₀ t₀ T : ℕ} (hm₀ : 1 ≤ m₀)
    (ht₀ : 2 * m₀ + 1 ≤ t₀) {ε : ℝ≥0∞}
    (h : ∀ t, t₀ ≤ t → t < T → ∀ k, ∫⁻ w, gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) t
      {x | m₀ < onlineCount k x.2 ∧ gridIndex 𝓕 L M δ w t x k ≠ ⊥} ∂(seedMeasure α) ≤ ε) :
    ((T - t₀ : ℕ) : ℝ≥0∞) ≤ 2 * (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
      ∂(gameMeasure ν' N ν (roundedTransfer 𝓕 L M δ) T) + (m₀ + 1 : ℕ)) + T * (2 * ε) := by
  have hB (t : ℕ) (k : α) := measurableSet_gridIndex_ne_bot 𝓕 L M δ m₀ t k
  have hcount : Measurable fun x : Source α × (Fin T → α × ℝ) ↦ (onlineCount a x.2 : ℝ≥0∞) :=
    measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd)
  have hpair : Measurable fun q : RoundingSeed α × SourceSpace α ↦ (q.1, sourceData N q.2) :=
    measurable_fst.prodMk ((measurable_sourceData hN).comp measurable_snd)
  have hG := (measurable_lintegral_onlineKernel (measurable_seededTransfer 𝓕 L M δ) ν T
    (hcount.comp measurable_snd)).comp hpair
  have hH (t : ℕ) (k : α) := measurable_onlineKernel_seededTransfer (𝓕 := 𝓕) (L := L) (M := M)
    (δ := δ) (ν := ν) hN (hB t k)
  refine (le_lintegral_add_of_forall_le (μ := (seedMeasure α).prod (sourceMeasure ν')) hK hG hH
    (fun q ↦ natCast_sub_le_lintegral_seededTransfer hK hia 𝓕 L ν q.1 (sourceData N q.2) hm₀ ht₀ T)
      fun t h1 h2 k ↦ (le_of_eq ?_).trans (h t h1 h2 k)).trans_eq ?_
  · rw [lintegral_prod _ (hH t k).aemeasurable]
    exact lintegral_congr fun w ↦ (gameMeasure_seededTransfer_apply hN (hB t k) w).symm
  · rw [lintegral_prod _ hG.aemeasurable, lintegral_gameMeasure_roundedTransfer 𝓕 L M δ ν' ν N T
      hcount]
    congr 3
    exact lintegral_congr fun w ↦
      (lintegral_gameMeasure_eq hN ν' ν (seededTransfer 𝓕 L M δ w) T hcount).symm

/-- [INC-P013, proof of Proposition `prop:grid-barrier`] **The bound at a finite horizon.** With
`n'` source values, thresholds `m₀` and `t₀`, a grid `M_{t₀} ≥ (6 B / η) n'`, a budget `δ_T` small
with respect to `m₀` and `n'`, and `e^{-η² m₀ / 18} ≤ T⁻³`, the arm `a` has at least
`(T - t₀)/2 - m₀ - 2` expected pulls. -/
lemma ofReal_le_lintegral_roundedTransfer (hK : Fintype.card α = 2) (hia : i ≠ a) {l : ℝ}
    (hl : l ∈ Set.Ioo (0 : ℝ) 1) (hν : ν ∈ unitBandits α) {B : ℝ} (hB : 0 ≤ B)
    {f : α → ℝ → ℝ≥0∞} (hfB : ∀ k x, f k x ≤ ENNReal.ofReal B)
    (hνf : ∀ k, ν k = volume.withDensity (f k)) (hM : MonotoneOn M (Set.Ici 1))
    (hM1 : ∀ t, 1 ≤ t → 1 ≤ M t) (hδ : MonotoneOn δ (Set.Ici 1)) (hδ0 : ∀ t, 1 ≤ t → 0 < δ t)
    {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) {n' m₀ t₀ T : ℕ} (hn' : 1 ≤ n') (hm₀ : 1 ≤ m₀)
    (ht₀ : 2 * m₀ + 1 ≤ t₀) (hT : 1 ≤ T) (hgrid : 6 * B / η * n' ≤ M t₀)
    (hδm : δ T ≤ 2 * (η / 7) ^ 2 * m₀) (hδn : δ T / n' ≤ 1 - l - 5 * η / 6)
    (hdev : 3 * Real.log T ≤ 2 * (η / 6) ^ 2 * m₀) :
    ENNReal.ofReal (((T : ℝ) - t₀) / 2 - m₀ - 2) ≤
      ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν (constSize fun _ ↦ n') ν
        (roundedTransfer unitTvClass (fun _ ↦ l) M δ) T) := by
  have := hν.1
  obtain ⟨hη0, hη1⟩ := hη
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hm₀' : (0 : ℝ) < m₀ := Nat.cast_pos.2 hm₀
  have hn0 : (0 : ℝ) < n' := Nat.cast_pos.2 hn'
  -- one round
  have hround (t : ℕ) (h1 : t₀ ≤ t) (h2 : t < T) (k : α) :
      ∫⁻ w, gameMeasure ν (constSize fun _ ↦ n') ν (seededTransfer unitTvClass (fun _ ↦ l) M δ w) t
        {x | m₀ < onlineCount k x.2 ∧ gridIndex unitTvClass (fun _ ↦ l) M δ w t x k ≠ ⊥}
          ∂(seedMeasure α) ≤ ENNReal.ofReal (1 / (T : ℝ) ^ 2) := by
    have ht1 : 1 ≤ t := by omega
    have hMt : 0 < (M t : ℝ) := Nat.cast_pos.2 (hM1 t ht1)
    have hδt : δ t ≤ δ T := hδ ht1 hT h2.le
    have hgt : 6 * B / η * n' ≤ M t :=
      hgrid.trans (Nat.cast_le.2 (hM (Set.mem_Ici.2 (by omega)) ht1 h1))
    refine (lintegral_gameMeasure_seededTransfer_eq (ν := ν) (ν' := ν) (N := constSize fun _ ↦ n')
      measurable_const
        (measurableSet_gridIndex_ne_bot unitTvClass (fun _ ↦ l) M δ m₀ t k)).trans_le ?_
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (1 / (T : ℝ) ^ 2)) fun p ↦ ?_).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    refine (lintegral_onlineKernel_gridIndex_ne_bot_le (ϑ := η / 3) (ρ := η / 6) p.1
      (sourceData (constSize fun _ ↦ n') p.2) (m₀ := m₀) hn' hl (hδ0 t ht1)
        ⟨by positivity, by linarith⟩ (by positivity) ?_ fun n hn ↦ ?_).trans ?_
    · -- the mass of the source support
      refine (roundLaw_real_image_le (hν.2 k) hB (hfB k) (hνf k) (hM1 t ht1)
        (fun _ ↦ roundPoint_mem_unitGrid _ _ _) n').trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hη0] at hgt
      rw [mul_div_assoc', div_le_iff₀ hMt]
      linarith
    · -- the budget
      have hn1 : (m₀ : ℝ) ≤ n := Nat.cast_le.2 hn.le
      have h3 : √(δ t / (2 * n)) ≤ η / 7 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by linarith)]
        have := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ 2 * (η / 7) ^ 2)
        linarith
      have h4 : δ t / n' ≤ 1 - l - 5 * η / 6 := le_trans (by gcongr) hδn
      change η / 3 + √(δ t / (2 * n)) + δ t / n' < 1 - l
      linarith
    · -- the deviation
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : Real.exp (-(2 * (η / 6) ^ 2 * m₀)) ≤ 1 / (T : ℝ) ^ 3 := by
        rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < ((T : ℝ) ^ 3)⁻¹), Real.log_inv,
          Real.log_pow]
        exact Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast hdev))
      calc _ ≤ (T : ℝ) * (1 / (T : ℝ) ^ 3) :=
            mul_le_mul (Nat.cast_le.2 h2) h5 (Real.exp_pos _).le hT0.le
        _ = _ := by field_simp
  have hcount := natCast_sub_le_lintegral_roundedTransfer hK hia unitTvClass (fun _ ↦ l) ν ν
    (N := constSize fun _ ↦ n') measurable_const hm₀ ht₀ hround
  set E := ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν (constSize fun _ ↦ n') ν
    (roundedTransfer unitTvClass (fun _ ↦ l) M δ) T) with hE_def
  have hE : E ≠ ∞ := by
    rw [hE_def, P008.lintegral_onlineCount_eq_ofReal]
    exact ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal hE]
  have h1 := ENNReal.toReal_mono (by finiteness) hcount
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_add hE (by finiteness), ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity)] at h1
  have h2 : (T : ℝ) ≤ t₀ + (T - t₀ : ℕ) := by exact_mod_cast (by omega : T ≤ t₀ + (T - t₀))
  have h3 : (T : ℝ) * (2 * (1 / (T : ℝ) ^ 2)) ≤ 2 := by
    rw [show (T : ℝ) * (2 * (1 / (T : ℝ) ^ 2)) = 2 / T by field_simp]
    exact div_le_self zero_le_two (Nat.one_le_cast.2 hT)
  push_cast at h1
  linarith

end Game

/-- [INC-P013, proof of Proposition `prop:grid-barrier`, "Large horizon"] With
`m₀ = ⌈(60 A / η²) log T⌉` and `t₀ = ⌈T / log T⌉`, the conditions of
`ofReal_le_lintegral_roundedTransfer` hold for all large `T`. -/
lemma eventually_barrier_conditions {M : ℕ → ℕ} {δ : ℕ → ℝ} {A B c l η : ℝ} (hA : 1 ≤ A)
    (hB : 1 ≤ B) (hc : 0 < c) (hη : η = 1 - l - A / c) (hη0 : 0 < η)
    (hδA : limsup (fun t : ℕ ↦ ENNReal.ofReal (δ t) / ENNReal.ofReal (Real.log t)) atTop ≤
      ENNReal.ofReal A)
    (hbar : ENNReal.ofReal (6 * B * c / η) <
      liminf (fun t : ℕ ↦ (M t : ℝ≥0∞) / ENNReal.ofReal (Real.log t)) atTop) :
    ∀ᶠ T : ℕ in atTop, 0 < Real.log T ∧
      2 * ⌈60 * A / η ^ 2 * Real.log T⌉₊ + 1 ≤ ⌈T / Real.log T⌉₊ ∧
      6 * B / η * ⌈c * Real.log T⌉₊ ≤ M ⌈T / Real.log T⌉₊ ∧
      δ T ≤ 2 * (η / 7) ^ 2 * ⌈60 * A / η ^ 2 * Real.log T⌉₊ ∧
      δ T / ⌈c * Real.log T⌉₊ ≤ 1 - l - 5 * η / 6 := by
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun T : ℕ ↦ (Real.log T)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hlog
  have hsq : Tendsto (fun T : ℕ ↦ Real.log T ^ 2 / T) atTop (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have hlogT : Tendsto (fun T : ℕ ↦ Real.log T / T) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  -- the rate
  set b := min A (c * η / 6) with hb_def
  have hb : 0 < b := lt_min (by linarith) (by positivity)
  have hrate : ∀ᶠ T : ℕ in atTop, δ T ≤ (A + b) * Real.log T := by
    have h := eventually_lt_of_limsup_lt (hδA.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith : A < A + b)))
    filter_upwards [h, hlog.eventually_gt_atTop 0] with T hT hT0
    rw [← ENNReal.ofReal_div_of_pos hT0, ENNReal.ofReal_lt_ofReal_iff (by linarith),
      div_lt_iff₀ hT0] at hT
    exact hT.le
  -- the grid
  obtain ⟨β', hβ1, hβ2⟩ := exists_between hbar
  have hβtop : β' ≠ ∞ := hβ2.ne_top
  set β := β'.toReal with hβ_def
  have hβ : 6 * B * c / η < β := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hβtop).1 hβ1
  have hβ0 : 0 < β := lt_trans (by positivity) hβ
  have hgrid : ∀ᶠ t : ℕ in atTop, β * Real.log t ≤ M t := by
    filter_upwards [eventually_lt_of_lt_liminf hβ2, hlog.eventually_gt_atTop 0] with t ht ht0
    have h := (ENNReal.mul_lt_of_lt_div ht).le
    rw [← ENNReal.ofReal_toReal hβtop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_natCast] at h
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).1 h
  have ht₀ : Tendsto (fun T : ℕ ↦ ⌈(T : ℝ) / Real.log T⌉₊) atTop atTop := by
    refine tendsto_nat_ceil_atTop.comp ?_
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hlogT, ?_⟩)).congr fun T ↦ ?_
    · filter_upwards [hlog.eventually_gt_atTop 0, eventually_gt_atTop 0] with T h1 h2
      exact div_pos h1 (Nat.cast_pos.2 h2)
    · rw [Function.comp_apply, inv_div]
  -- the limits that give the thresholds
  have hlim1 : Tendsto (fun T : ℕ ↦ 2 * (60 * A / η ^ 2) * (Real.log T ^ 2 / T) +
      3 * (Real.log T / T)) atTop (𝓝 0) := by
    simpa using (hsq.const_mul (2 * (60 * A / η ^ 2))).add (hlogT.const_mul 3)
  have hlim2 : Tendsto (fun T : ℕ ↦ β * (Real.log (Real.log T) / Real.log T) +
      6 * B / η * (Real.log T)⁻¹) atTop (𝓝 0) := by
    simpa using (P002.tendsto_log_log_div_log.const_mul β).add (hinv.const_mul (6 * B / η))
  filter_upwards [hlog.eventually_gt_atTop 0, eventually_gt_atTop 0, hrate, ht₀.eventually hgrid,
    hlim1.eventually_lt_const one_pos, hlim2.eventually_lt_const (sub_pos.2 hβ)]
    with T hΛ hT hrT hgT h1 h2
  set Λ := Real.log T with hΛ_def
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hK : 0 < 60 * A / η ^ 2 := by positivity
  have hceil := Nat.le_ceil (60 * A / η ^ 2 * Λ)
  have hceil' := Nat.le_ceil (c * Λ)
  have hcΛ : 0 < c * Λ := by positivity
  refine ⟨hΛ, ?_, ?_, ?_, ?_⟩
  · have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 60 * A / η ^ 2 * Λ)).le
    have h4 : 2 * (60 * A / η ^ 2) * Λ + 3 ≤ T / Λ := by
      rw [le_div_iff₀ hΛ]
      have h5 : (2 * (60 * A / η ^ 2) * (Λ ^ 2 / T) + 3 * (Λ / T)) * T =
          (2 * (60 * A / η ^ 2) * Λ + 3) * Λ := by field_simp
      rw [← h5]
      exact (mul_le_mul_of_nonneg_right h1.le hT0.le).trans_eq (one_mul _)
    have h6 : ((2 * ⌈60 * A / η ^ 2 * Λ⌉₊ + 1 : ℕ) : ℝ) ≤ T / Λ := by
      push_cast
      linarith
    exact Nat.cast_le.1 (h6.trans (Nat.le_ceil _))
  · have h3 := (Nat.ceil_lt_add_one hcΛ.le).le
    have h4 : Λ - Real.log Λ ≤ Real.log ⌈(T : ℝ) / Λ⌉₊ := by
      rw [hΛ_def, ← Real.log_div hT0.ne' hΛ.ne']
      exact Real.log_le_log (by positivity) (Nat.le_ceil _)
    have h5 : β * Real.log Λ + 6 * B / η ≤ (β - 6 * B * c / η) * Λ := by
      have h6 : (β * (Real.log Λ / Λ) + 6 * B / η * Λ⁻¹) * Λ = β * Real.log Λ + 6 * B / η := by
        field_simp
      rw [← h6]
      exact mul_le_mul_of_nonneg_right h2.le hΛ.le
    calc 6 * B / η * ⌈c * Λ⌉₊ ≤ 6 * B / η * (c * Λ + 1) := by gcongr
      _ = 6 * B * c / η * Λ + 6 * B / η := by ring
      _ ≤ β * (Λ - Real.log Λ) := by linarith
      _ ≤ β * Real.log ⌈(T : ℝ) / Λ⌉₊ := by gcongr
      _ ≤ _ := hgT
  · calc δ T ≤ (A + b) * Λ := hrT
      _ ≤ (2 * A) * Λ := by
        gcongr
        linarith [min_le_left A (c * η / 6)]
      _ ≤ 2 * (η / 7) ^ 2 * (60 * A / η ^ 2 * Λ) := by
        rw [show 2 * (η / 7) ^ 2 * (60 * A / η ^ 2 * Λ) = 120 / 49 * A * Λ by field_simp; ring]
        gcongr
        linarith
      _ ≤ _ := by gcongr
  · have h3 : (A + b) * Λ / (c * Λ) ≤ 1 - l - 5 * η / 6 := by
      rw [mul_div_mul_right _ _ hΛ.ne', add_div]
      have h4 : b / c ≤ η / 6 := by
        rw [div_le_iff₀ hc]
        linarith [min_le_right A (c * η / 6)]
      linarith
    refine le_trans ?_ h3
    have h5 : 0 ≤ (A + b) * Λ := by positivity
    exact div_le_div₀ h5 hrT hcΛ hceil'

/-- [INC-P013, Proposition `prop:grid-barrier`] With the total variation, laws with bounded
densities and source sizes `c log T`, the rounded learner whose grid is larger than a constant times
`log t` pulls the worse of two arms at least half of the time, to first order; it is not
consistent. -/
theorem grid_size_barrier {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : Fintype.card α = 2) {i a : α} (hia : i ≠ a)
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1) {ν : Kernel α ℝ} (hν : ν ∈ unitBandits α) {B : ℝ}
    (hB : 1 ≤ B) {f : α → ℝ → ℝ≥0∞} (_hf : ∀ k, Measurable (f k))
    (hfB : ∀ k x, f k x ≤ ENNReal.ofReal B) (hνf : ∀ k, ν k = volume.withDensity (f k))
    (hμ : (ν a)[id] < (ν i)[id]) {M : ℕ → ℕ} (hM : MonotoneOn M (Set.Ici 1))
    (hM1 : ∀ t, 1 ≤ t → 1 ≤ M t) {δ : ℕ → ℝ} (hδ : MonotoneOn δ (Set.Ici 1))
    (hδ0 : ∀ t, 1 ≤ t → 0 < δ t) {A : ℝ} (hA : 1 ≤ A)
    (hδA : limsup (fun t : ℕ ↦ ENNReal.ofReal (δ t) / ENNReal.ofReal (Real.log t)) atTop ≤
      ENNReal.ofReal A)
    {c η : ℝ} (hc : A / (1 - l) < c) (hη : η = 1 - l - A / c)
    (hbar : ENNReal.ofReal (6 * B * c / η) <
      liminf (fun t : ℕ ↦ (M t : ℝ≥0∞) / ENNReal.ofReal (Real.log t)) atTop)
    {N' : ℕ → α → ℕ} (hN' : ∀ T k, N' T k = ⌈c * Real.log T⌉₊) :
    (ν, ν) ∈ unitDriftClass unitTvClass (fun _ : α ↦ l) ∧
    ENNReal.ofReal (1 / 2) ≤ liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
      ∂(gameMeasure ν (constSize (N' T)) ν (roundedTransfer unitTvClass (fun _ ↦ l) M δ) T)) /
        (T : ℝ≥0∞)) atTop ∧
    ¬ IsConsistentOnSizes (unitDriftClass unitTvClass (fun _ : α ↦ l)) N'
      (roundedTransfer unitTvClass (fun _ ↦ l) M δ) := by
  have := hν.1
  have hl1 : 0 < 1 - l := by linarith [hl.2]
  have hc0 : 0 < c := lt_trans (by positivity) hc
  have hAc : A / c < 1 - l := by rwa [div_lt_iff₀ hc0, ← div_lt_iff₀' hl1]
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η < 1 := by
    have : 0 < A / c := by positivity
    rw [hη]
    linarith [hl.1]
  set K := 60 * A / η ^ 2 with hK_def
  have hK0 : 0 < K := by positivity
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- the bound at the horizon `T`, divided by `T`
  set g : ℕ → ℝ := fun T ↦ 1 / 2 - ((Real.log T)⁻¹ / 2 + K * (Real.log T / T) + 4 / T) with hg_def
  have hg : Tendsto g atTop (𝓝 (1 / 2)) := by
    have h := (((tendsto_inv_atTop_zero.comp hlog).div_const 2).add
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul K)).add (tendsto_const_div_atTop_nhds_zero_nat 4)
    rw [show (1 / 2 : ℝ) = 1 / 2 - (0 / 2 + K * 0 + 0) by ring]
    exact h.const_sub (1 / 2)
  have hbound : ∀ᶠ T : ℕ in atTop, ENNReal.ofReal (g T * T) ≤ ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
      ∂(gameMeasure ν (constSize (N' T)) ν (roundedTransfer unitTvClass (fun _ ↦ l) M δ) T) := by
    filter_upwards [eventually_barrier_conditions hA hB hc0 hη hη0 hδA hbar,
      eventually_ge_atTop 1] with T ⟨hΛ, h1, h2, h3, h4⟩ hT
    have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 hT
    rw [show N' T = fun _ ↦ ⌈c * Real.log T⌉₊ from funext (hN' T)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_le_lintegral_roundedTransfer hK hia hl hν
      (by linarith) hfB hνf hM hM1 hδ hδ0 ⟨hη0, hη1⟩ (Nat.one_le_ceil_iff.2 (by positivity))
        (Nat.one_le_ceil_iff.2 (by positivity)) h1 hT h2 h3 h4 ?_)
    · have h5 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ K * Real.log T)).le
      have h6 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (T : ℝ) / Real.log T)).le
      have h7 : g T * T = T / 2 - T / Real.log T / 2 - K * Real.log T - 4 := by
        simp only [hg_def]
        field_simp
        ring
      rw [h7]
      linarith
    · have h5 := Nat.le_ceil (K * Real.log T)
      calc 3 * Real.log T ≤ 60 / 18 * A * Real.log T := by
            gcongr
            linarith
        _ = 2 * (η / 6) ^ 2 * (K * Real.log T) := by
            rw [hK_def]
            field_simp
            ring
        _ ≤ _ := by gcongr
  refine ⟨mem_unitDriftClass_self (fun _ ↦ hl.1) hν, ?_, ?_⟩
  · rw [← ((ENNReal.continuous_ofReal.tendsto (1 / 2)).comp hg).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hbound, eventually_gt_atTop 0] with T hT hT0
    have hT0' : (0 : ℝ) < T := Nat.cast_pos.2 hT0
    rw [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hT0.ne')) (.inl (by simp)),
      Function.comp_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' hT0'.le]
    exact hT
  · refine not_isConsistentOnSizes_of_eventually_le (mem_unitDriftClass_self (fun _ ↦ hl.1) hν) hμ
      (ε := 1 / 4) (by norm_num) ?_
    filter_upwards [hbound, hg.eventually_const_lt (show (1 / 4 : ℝ) < 1 / 2 by norm_num)]
      with T hT hgT
    exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans hT

end Incognita.P013
