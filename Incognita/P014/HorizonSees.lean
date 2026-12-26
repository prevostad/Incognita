/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HorizonLearner
public import Incognita.P014.AdaptUpper
public import Incognita.P014.LogBatch

/-! # P014, `lem:sees`: what the learner `Prepare_{Y,Z}` sees

* `isLongEnd_iff_of_range_iff`: two grids with the same ends in `[1, T]` have the same ends up to
  `T / 2`, and the same ones among them are followed by a long batch;
* `longEnd_eq_of_agree`, `horizonPlan_eq_of_agree`, `net_eq_of_agree`: hence the same ends `r_k`,
  plans and nets, as long as they depend on ends up to `T / 2`;
* `horizonNext_eq_of_range_iff`: the learner pulls the same arm at the paper's round `t`, if the two
  grids have the same ends in `[1, t^Y]` and `2 t ≤ t^Y`;
* `horizon_sees`: the frozen statement of [INC-P014, Lemma `lem:sees`]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

section Sees

variable {K : ℕ} {g g' : Grid K} {x : ℝ}

/-- [INC-P014, proof of Lemma `lem:sees`] Whether an end `u` is one of the `r_j` depends on the ends
up to `u + log u ≤ 2 u` only. -/
lemma isLongEnd_iff_of_range_iff {T : ℝ}
    (hu : ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ T → (u ∈ Set.range g.t ↔ u ∈ Set.range g'.t))
    (hx : 2 * x ≤ T) (ℓ : ℕ) (hℓ : (g.t ℓ : ℝ) ≤ x) :
    g'.t ℓ = g.t ℓ ∧ (g.IsLongEnd ℓ ↔ g'.IsLongEnd ℓ) := by
  have h0 : (0 : ℝ) ≤ g.t ℓ := Nat.cast_nonneg _
  have hT : 0 ≤ T := by linarith
  have h (u : ℕ) (h1 : 1 ≤ u) (h2 : u ≤ ⌊T⌋₊) : u ∈ Set.range g.t ↔ u ∈ Set.range g'.t :=
    hu u h1 ((Nat.le_floor_iff hT).1 h2)
  have h' (u : ℕ) (h1 : 1 ≤ u) (h2 : u ≤ ⌊T⌋₊) := (h u h1 h2).symm
  have heq (j : ℕ) (hj : g.t j ≤ ⌊T⌋₊) : g'.t j = g.t j := by
    have h1 := Grid.t_le_of_range_iff h hj
    exact le_antisymm h1 (Grid.t_le_of_range_iff h' (h1.trans hj))
  have h1 := heq ℓ ((Nat.le_floor_iff hT).2 (by linarith))
  refine ⟨h1, ?_⟩
  rw [Grid.IsLongEnd, Grid.IsLongEnd, h1]
  refine and_congr_right fun _ ↦ ?_
  have hlog := Real.log_le_self h0
  rcases le_or_gt (g.t (ℓ + 1)) ⌊T⌋₊ with h2 | h2
  · rw [heq _ h2]
  · have h3 : ⌊T⌋₊ < g'.t (ℓ + 1) := by
      by_contra! h3
      have := Grid.t_le_of_range_iff h' h3
      omega
    have h4 := Nat.lt_of_floor_lt h2
    have h5 := Nat.lt_of_floor_lt h3
    exact iff_of_true (by linarith) (by linarith)

/-- If `r_k` exists, so does `r_j` for `j ≤ k`, and `r_j ≤ r_k`. -/
lemma longEnd_le_longEnd {j k : ℕ} (hjk : j ≤ k) (hk : g.longEnd k ≠ 0) :
    g.longEnd j ≠ 0 ∧ g.longEnd j ≤ g.longEnd k := by
  have h0 : Nat.nth g.IsLongEnd (k - 1) ≠ 0 := fun h ↦ hk (by simp [Grid.longEnd, Grid.longRank, h])
  have hc := Nat.lt_card_toFinset_of_nth_ne_zero h0
  have h1 : g.IsLongEnd (g.longRank j) :=
    Nat.nth_mem _ fun hf ↦ (Nat.sub_le_sub_right hjk 1).trans_lt (hc hf)
  refine ⟨?_, g.strictMono.monotone (Nat.nth_le_nth' (Nat.sub_le_sub_right hjk 1) hc)⟩
  have := g.two_le_t h1.1
  rw [Grid.longEnd]
  omega

/-- Two grids that have the same ends up to `x`, with the same ones followed by a long batch, have
the same ends `r_k ≤ x`. -/
lemma longEnd_eq_of_agree
    (h : ∀ ℓ, (g.t ℓ : ℝ) ≤ x → g'.t ℓ = g.t ℓ ∧ (g.IsLongEnd ℓ ↔ g'.IsLongEnd ℓ)) {k : ℕ}
    (hk : g.LongEndLE k x) : g'.longEnd k = g.longEnd k := by
  classical
  obtain ⟨h1, h2⟩ := hk
  set m := g.longRank k with hm
  have h0 : Nat.nth g.IsLongEnd (k - 1) ≠ 0 := fun h ↦ h1 (by simp [Grid.longEnd, Grid.longRank, h])
  have h3 : g.IsLongEnd m := Nat.nth_mem_of_ne_zero h0
  have h4 (j : ℕ) (hj : j ≤ m) := h j ((g.t_le_t hj).trans h2)
  have h5 : Nat.count g'.IsLongEnd m = k - 1 := by
    rw [← Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero h0), Nat.count_eq_card_filter_range,
      Nat.count_eq_card_filter_range]
    refine congrArg Finset.card (Finset.filter_congr fun j hj ↦ ?_)
    exact (h4 j (Finset.mem_range.1 hj).le).2.symm
  have h6 : g'.longRank k = m := by
    have := Nat.nth_count ((h4 m le_rfl).2.1 h3)
    rwa [h5] at this
  rw [Grid.longEnd, h6, (h4 m le_rfl).1, Grid.longEnd]

/-- The end `r_k` exists for the index `k ≥ 1` of a round. -/
lemma longEnd_longIndex_ne_zero {n : ℕ} (hk : 1 ≤ g.longIndex n) :
    g.longEnd (g.longIndex n) ≠ 0 := by
  classical
  have h1 : g.longIndex n = Nat.count g.IsLongEnd (g.batchOf n) := by
    unfold Grid.longIndex; congr
  have h2 : g.IsLongEnd (g.longRank (g.longIndex n)) := Nat.nth_mem _ fun hf ↦ by
    have := Nat.count_le_card hf (g.batchOf n)
    omega
  have := g.two_le_t h2.1
  rw [Grid.longEnd]
  omega

section Agree

variable (h : ∀ ℓ, (g.t ℓ : ℝ) ≤ x → g'.t ℓ = g.t ℓ ∧ (g.IsLongEnd ℓ ↔ g'.IsLongEnd ℓ))
  (h' : ∀ ℓ, (g'.t ℓ : ℝ) ≤ x → g.t ℓ = g'.t ℓ ∧ (g'.IsLongEnd ℓ ↔ g.IsLongEnd ℓ))

include h h'

lemma longEndLE_iff_of_agree {k : ℕ} {y : ℝ} (hy : y ≤ x) :
    g.LongEndLE k y ↔ g'.LongEndLE k y := by
  constructor
  · intro hk
    rwa [Grid.LongEndLE, longEnd_eq_of_agree h ⟨hk.1, hk.2.trans hy⟩]
  · intro hk
    rwa [Grid.LongEndLE, longEnd_eq_of_agree h' ⟨hk.1, hk.2.trans hy⟩]

/-- [INC-P014, proof of Lemma `lem:sees`] `ψ_k` depends on the ends up to `2 T_k`. -/
lemma horizonPlan_eq_of_agree {Y : ℝ} (Z : ℝ) {k : ℕ} (hk : g.LongEndLE k x) (hY : 0 ≤ Y)
    (hs : g.sightBound Y k ≤ x) : g.horizonPlan Y Z k = g'.horizonPlan Y Z k := by
  refine Finset.fold_congr fun i hi ↦ ?_
  obtain ⟨h1, h2⟩ := longEnd_le_longEnd (Finset.mem_Icc.1 hi).2 hk.1
  have h3 : (g.longEnd i : ℝ) ≤ g.longEnd k := by exact_mod_cast h2
  have h4 := longEnd_eq_of_agree h ⟨h1, h3.trans hk.2⟩
  have hsi : g.sightBound Y i ≤ x := hs.trans' (by unfold Grid.sightBound; gcongr)
  have h5 : g'.sightBound Y i = g.sightBound Y i := by rw [Grid.sightBound, h4, Grid.sightBound]
  have h6 (j : ℕ) := longEndLE_iff_of_agree h h' (k := j) hsi
  unfold Grid.horizonTerm
  rw [h5, h4]
  by_cases h7 : g.LongEndLE (i + 2) (g.sightBound Y i)
  · rw [ite_eq_left h7, ite_eq_left ((h6 _).1 h7), longEnd_eq_of_agree h ⟨h7.1, h7.2.trans hsi⟩]
  rw [ite_eq_right h7, ite_eq_right (mt (h6 _).2 h7)]
  by_cases h8 : g.LongEndLE (i + 1) (g.sightBound Y i)
  · rw [ite_eq_left h8, ite_eq_left ((h6 _).1 h8), longEnd_eq_of_agree h ⟨h8.1, h8.2.trans hsi⟩]
  · rw [ite_eq_right h8, ite_eq_right (mt (h6 _).2 h8)]

lemma net_eq_of_agree {Y : ℝ} (Z : ℝ) {k : ℕ} (hk : g.LongEndLE k x) (hY : 0 ≤ Y)
    (hs : g.sightBound Y k ≤ x) :
    (horizonInput g Y Z).net K k = (horizonInput g' Y Z).net K k := by
  have h1 (j : ℕ) (hj : j ≤ k) : g'.longEnd j = g.longEnd j := by
    obtain ⟨h2, h3⟩ := longEnd_le_longEnd hj hk.1
    exact longEnd_eq_of_agree h ⟨h2, hk.2.trans' (by exact_mod_cast h3)⟩
  unfold Prepare.Input.net
  split_ifs with h2
  · rfl
  · simp only [horizonInput, Grid.horizonSpeed, horizonPlan_eq_of_agree h h' Z hk hY hs,
      h1 k le_rfl, h1 (k - 1) (by omega), h1 (max (k - 2) 1) (by omega)]

end Agree

/-- [INC-P014, proof of Lemma `lem:sees`] At the paper's round `t = n + 1` with `2 t ≤ t^Y`, the
learner pulls the same arm on two grids with the same ends in `[1, t^Y]`. -/
lemma horizonNext_eq_of_range_iff {α : Type*} [DecidableEq α] [Nonempty α] (e : Fin K ≃ α)
    {Y : ℝ} (hY : 0 ≤ Y) (Z : ℝ) {n : ℕ} (hn : 2 * ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ Y)
    (hu : ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ Y →
      (u ∈ Set.range g.t ↔ u ∈ Set.range g'.t)) :
    horizonNext e g Y Z n = horizonNext e g' Y Z n := by
  classical
  set x : ℝ := 1 / 2 * ((n + 1 : ℕ) : ℝ) ^ Y with hx
  have h := isLongEnd_iff_of_range_iff (x := x) hu (by linarith)
  have h' := isLongEnd_iff_of_range_iff (x := x) (fun u h1 h2 ↦ (hu u h1 h2).symm) (by linarith)
  have hn1 : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
  have hle {m : ℕ} (hm : m ≤ n) : (m : ℝ) ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  -- `T_i ≤ x` for `r_i ≤ 2 t`
  have hsight {i : ℕ} (hi : (g.longEnd i : ℝ) ≤ 2 * (n + 1 : ℕ)) : g.sightBound Y i ≤ x :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hY) (by norm_num)
  -- the index of the round
  have hbatch : g'.batchOf n = g.batchOf n := by
    obtain ⟨ℓ, hℓ⟩ := Nat.exists_eq_add_of_le' (g.one_le_batchOf n)
    obtain ⟨h1, h2⟩ := g.batchOf_eq_iff.1 hℓ
    rw [hℓ, g'.batchOf_eq_iff, (h ℓ (hle h1)).1]
    refine ⟨h1, not_le.1 fun h3 ↦ ?_⟩
    have := (h' (ℓ + 1) (hle h3)).1
    omega
  have hindex : g'.longIndex n = g.longIndex n := by
    rw [Grid.longIndex, Grid.longIndex, hbatch, Nat.count_eq_card_filter_range,
      Nat.count_eq_card_filter_range]
    refine congrArg Finset.card (Finset.filter_congr fun j hj ↦ (h j (hle ?_)).2.symm)
    exact (g.strictMono.monotone (Nat.le_sub_one_of_lt (Finset.mem_range.1 hj))).trans
      (g.t_batchOf_sub_one_le n)
  funext y
  rw [horizonNext, horizonNext, hindex]
  by_cases h0 : g.longIndex n = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  have hk1 := Nat.one_le_iff_ne_zero.2 h0
  have h1 := (g.longIndex_spec hk1).1
  have h2 : g.LongEndLE (g.longIndex n) x := ⟨longEnd_longIndex_ne_zero hk1, hle h1⟩
  have huse : g.UsesRequests Y n ↔ g'.UsesRequests Y n := by
    rw [Grid.UsesRequests, Grid.UsesRequests, hindex, longEnd_eq_of_agree h h2,
      ← longEndLE_iff_of_agree h h' le_rfl]
    exact and_congr_right fun h3 ↦ by rw [longEnd_eq_of_agree h h3]
  set k := g.longIndex n with hk
  have hsk : g.sightBound Y k ≤ x := hsight (by
    have : (g.longEnd k : ℝ) ≤ n := by exact_mod_cast h1
    linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht := longEnd_eq_of_agree h h2
  have hV := net_eq_of_agree h h' Z h2 hY hsk
  have hplayed : (horizonInput g Y Z).played e k y = (horizonInput g' Y Z).played e k y := by
    rw [played_horizonInput, played_horizonInput, Prepare.Input.reference, Prepare.Input.reference,
      hV]
    simp only [horizonInput, ht]
  by_cases h3 : g.UsesRequests Y n
  swap
  · rw [ite_eq_right h3, ite_eq_right (mt huse.2 h3), hplayed]
  rw [ite_eq_left h3, ite_eq_left (huse.1 h3)]
  have h4 : g.LongEndLE (k + 1) x := h3.1
  have hsk1 := hsight h3.longEnd_lt.le
  exact Prepare.arm_eq_of_played_eq e ht.symm (longEnd_eq_of_agree h h4).symm
    (horizonPlan_eq_of_agree h h' Z h2 hY hsk) (horizonPlan_eq_of_agree h h' Z h4 hY hsk1) hV
    (net_eq_of_agree h h' Z h4 hY hsk1) Iff.rfl (fun h5 ↦ absurd h5 (Set.notMem_empty _)) hplayed

/-- For `Y > 1`, `2 t ≤ t^Y` for `t` large: `eventually_add_log_lt_rpow` on the integers. -/
lemma exists_two_mul_le_rpow {Y : ℝ} (hY : 1 < Y) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → 2 * (t : ℝ) ≤ (t : ℝ) ^ Y := by
  obtain ⟨t₀, h⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_add_log_lt_rpow hY))
  exact ⟨t₀, fun t ht ↦ (h t ht).2.le⟩

end Sees

/-- **What the learner sees** [INC-P014, Lemma `lem:sees`]: `t₀` is such that `2 t ≤ t^Y` for
`t ≥ t₀`. -/
theorem horizon_sees {Y : ℝ} (hY : 1 < Y) :
    ∃ t₀ : ℕ, ∀ (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α], 2 ≤ Fintype.card α →
      ∀ (e : Fin (Fintype.card α) ≃ α) (Z : ℝ), 1 < Z →
        (∀ g : Grid (Fintype.card α), IsBatched (prepareHorizon e Y Z g) g) ∧
        ∀ (g g' : Grid (Fintype.card α)) (n : ℕ), t₀ ≤ n + 1 →
          (∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ Y →
            (u ∈ Set.range g.t ↔ u ∈ Set.range g'.t)) →
          (prepareHorizon e Y Z g).policy n = (prepareHorizon e Y Z g').policy n := by
  obtain ⟨t₀, ht₀⟩ := exists_two_mul_le_rpow hY
  refine ⟨t₀, fun α _ _ _ _ _ _ e Z _ ↦ ⟨isBatched_prepareHorizon e Y Z, fun g g' n hn hu ↦ ?_⟩⟩
  have h := horizonNext_eq_of_range_iff e (zero_le_one.trans hY.le) Z (ht₀ _ hn) hu
  ext x : 1
  simp only [prepareHorizon, Algorithm.deterministic, Kernel.deterministic_apply, h]

end Incognita.P014
