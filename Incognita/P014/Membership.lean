/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.ThreeEnds

/-! # P014, `lem:member`: the information used by the learners

* `infoModel_ta2`: `TA₂^X ∈ 𝓜_2`.
* `factorSeq_eq_of_t_eq`: the ends of the thinned grid up to the round `n` are functions of the ends
  of `g` up to the batch of `n`.
* `infoModel_taThinned`: the uninformed learners, for all factors, are in `𝓜_0`.
* `learners_infoModel`: the frozen statement of [INC-P014, Lemma `lem:member`]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

/-- `TA₂^X ∈ 𝓜_2` [INC-P014, Lemma `lem:member`]: in batch `ℓ + 1`, the levels and the nets read by
`TwoAhead` are functions of `t_1, …, t_{ℓ+2}`. -/
lemma infoModel_ta2 {K : ℕ} {α : Type*} [DecidableEq α] [Nonempty α] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (e : Fin K ≃ α) (X : ℝ) : InfoModel (2 : ℕ∞) (ta2 e X) := by
  refine ⟨fun g ↦ isBatched_twoAhead e g _ _, fun g g' ℓ n hb hb' h ↦ ?_⟩
  have ht (j : ℕ) (hj : j ≤ ℓ + 2) : g.t j = g'.t j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact h j hj0 (by exact_mod_cast hj)
  have hl (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ ℓ + 1) :
      g.levelTwo X (g.t j) = g'.levelTwo X (g'.t j) := by
    rw [g.levelTwo_t X hj1, g'.levelTwo_t X hj1, ht (j + 1) (by omega)]
  have hU (j : ℕ) (hj : j ≤ ℓ + 1) :
      g.informedNet (g.levelTwo X) j = g'.informedNet (g'.levelTwo X) j := by
    unfold Grid.informedNet
    split_ifs with h1
    · rfl
    · rw [hl (j - 1) (by omega) (by omega), ht j (by omega), ht (j - 1) (by omega)]
  have hn : g.levelTwo X (n + 1) = g'.levelTwo X (n + 1) := by
    rw [Grid.levelTwo, Grid.levelTwo, Nat.add_sub_cancel, hb, hb', ht (ℓ + 1 + 1) (by omega)]
  have hnext : TwoAhead.next e g (g.levelTwo X) (g.informedNet (g.levelTwo X)) n =
      TwoAhead.next e g' (g'.levelTwo X) (g'.informedNet (g'.levelTwo X)) n := by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · funext h
      rw [TwoAhead.next_of_lt e g _ _ (g.batchOf_eq_iff.mp hb).2,
        TwoAhead.next_of_lt e g' _ _ (g'.batchOf_eq_iff.mp hb').2]
    · exact TwoAhead.next_eq_of_t_eq e hb hb' (ht 1 (by omega)) (ht ℓ (by omega)) (hU ℓ (by omega))
        (hl ℓ hℓ (by omega)) (hU (ℓ + 1) le_rfl) hn
  ext x : 1
  rw [ta2, ta2, twoAhead_policy, twoAhead_policy, hnext]

section Thinned

variable {K : ℕ} {g g' : Grid K} {ℓ n : ℕ} (y : (k : ℕ) → (Fin k → ℕ) → ℝ)

/-- If two grids have the same ends up to the rank `ℓ` and `n < t_{ℓ+1}`, the first end at least `m`
is the same when it is at most `n`. -/
lemma endFrom_eq_of_t_eq (ht : ∀ j ≤ ℓ, g.t j = g'.t j) (hn : n < g.t (ℓ + 1)) {m : ℕ}
    (hm : g.endFrom m ≤ n) : g'.endFrom m = g.endFrom m := by
  have h1 := Nat.find_spec (g.exists_le_t (m : ℝ))
  have h2 := fun i ↦ Nat.find_min (g.exists_le_t (m : ℝ)) (m := i)
  unfold Grid.endFrom at hm ⊢
  set i := Nat.find (g.exists_le_t (m : ℝ))
  have hi : i ≤ ℓ := Nat.lt_succ_iff.mp (g.strictMono.lt_iff_lt.mp (hm.trans_lt hn))
  have h3 : Nat.find (g'.exists_le_t (m : ℝ)) = i := by
    rw [Nat.find_eq_iff]
    refine ⟨ht i hi ▸ h1, fun j hj ↦ ?_⟩
    have := h2 j hj
    rwa [ht j (by omega)] at this
  rw [h3, ht i hi]

/-- [INC-P014, proof of Lemma `lem:member`] "Whether an end is kept depends on the earlier ends
only": the ends of the thinned grid that are at most `n` are the same for two grids with the same
ends up to the rank `ℓ`, if `n < t_{ℓ+1}`. -/
lemma factorSeq_eq_of_t_eq (hK : 0 < K) (ht : ∀ j ≤ ℓ, g.t j = g'.t j) (hn : n < g.t (ℓ + 1))
    {k : ℕ} (hk : g.factorSeq y k ≤ n) : g'.factorSeq y k = g.factorSeq y k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rfl
    · have h1 : 1 ≤ ℓ := Nat.lt_succ_iff.mp (g.strictMono.lt_iff_lt.mp (hk.trans_lt hn))
      exact (ht 1 h1).symm
    · have hmono := g.factorSeq_strictMono y hK
      have hs (j : ℕ) (hj : j ≤ k + 1) : g'.factorSeq y j = g.factorSeq y j :=
        ih j (by omega) ((hmono.monotone (by omega)).trans hk)
      rw [Grid.factorSeq_succ g y (by omega), Grid.factorStep] at hk ⊢
      rw [Grid.factorSeq_succ g' y (by omega), Grid.factorStep, hs _ le_rfl,
        levelOn_congr y (s' := g.factorSeq y) fun j _ hj ↦ hs j (by omega)]
      exact endFrom_eq_of_t_eq ht hn hk

/-- The level at a round `t` of batch `k + 1`, `k ≥ 1`, of the sequence `s` depends on
`s_1, …, s_k` and `t` only. -/
lemma levelOn_congr_of_le {s s' : ℕ → ℕ} {k t : ℕ} (hk : 1 ≤ k)
    (hs : ∀ j, 1 ≤ j → j ≤ k → s j = s' j) (h : t ≤ s (k + 1)) (h' : t ≤ s' (k + 1)) :
    levelOn y s k t = levelOn y s' k t := by
  unfold levelOn
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine Finset.fold_congr fun j hj ↦ ?_
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  have h1 : y j (fun i ↦ s (i + 1)) = y j (fun i ↦ s' (i + 1)) :=
    congrArg _ (funext fun i ↦ hs _ (by omega) (by omega))
  have h2 : min t (s (j + 1)) = min t (s' (j + 1)) := by
    rcases hj2.eq_or_lt with rfl | hlt
    · rw [min_eq_left h, min_eq_left h']
    · rw [hs (j + 1) (by omega) (by omega)]
  rw [h1, h2]

/-- The level of an uninformed learner at the end `s_k`, `k ≥ 1`. -/
lemma factorLevel_factorSeq (g : Grid K) (hK : 0 < K) {k : ℕ} (hk : 1 ≤ k) :
    g.factorLevel y hK (g.factorSeq y k) = levelOn y (g.factorSeq y) (k - 1) (g.factorSeq y k) := by
  rw [Grid.factorLevel]
  exact congrArg (fun b ↦ levelOn y (g.factorSeq y) (b - 1) (g.factorSeq y k))
    ((g.factorThin y hK).batchOf_t_sub_one hk)

/-- The uninformed learners, for all factors, are in `𝓜_0` [INC-P014, Lemma `lem:member`]: in the
batch `k + 1` of the thinned grid, `TwoAhead` reads functions of `s_1, …, s_k` and of the round. -/
lemma infoModel_taThinned {α : Type*} [DecidableEq α] [Nonempty α] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (e : Fin K ≃ α) : InfoModel (0 : ℕ∞) (taThinned e y) := by
  refine ⟨isBatched_taThinned e y, fun g g' ℓ n hb hb' h ↦ ?_⟩
  have hK := pos_of_equiv e
  have ht (j : ℕ) (hj : j ≤ ℓ) : g.t j = g'.t j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact h j hj0 (by simpa using hj)
  have hn := (g.batchOf_eq_iff.mp hb).2
  have hn' := (g'.batchOf_eq_iff.mp hb').2
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ((g.factorThin y hK).one_le_batchOf n)
  obtain ⟨h1, h2⟩ := (g.factorThin y hK).batchOf_eq_iff.mp hk
  change g.factorSeq y k ≤ n at h1
  change n < g.factorSeq y (k + 1) at h2
  have hs (j : ℕ) (hj : j ≤ k) : g.factorSeq y j = g'.factorSeq y j :=
    (factorSeq_eq_of_t_eq y hK ht hn
      (((g.factorSeq_strictMono y hK).monotone hj).trans h1)).symm
  have h2' : n < g'.factorSeq y (k + 1) := by
    by_contra! h3
    have := factorSeq_eq_of_t_eq y hK (fun j hj ↦ (ht j hj).symm) hn' h3
    omega
  have hk' : (g'.factorThin y hK).batchOf n = k + 1 :=
    (g'.factorThin y hK).batchOf_eq_iff.mpr ⟨(hs k le_rfl).symm.trans_le h1, h2'⟩
  have hl (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ k) :
      g.factorLevel y hK (g.factorSeq y j) = g'.factorLevel y hK (g'.factorSeq y j) := by
    rw [factorLevel_factorSeq y g hK hj1, factorLevel_factorSeq y g' hK hj1, hs j hj,
      levelOn_congr y fun i _ hi ↦ hs i (by omega)]
  have hU (j : ℕ) (hj : j ≤ k + 1) : g.factorNet y hK j = g'.factorNet y hK j := by
    unfold Grid.factorNet
    split_ifs with h3
    · rfl
    · rw [hl (j - 1) (by omega) (by omega)]
  have hnext : TwoAhead.next (α := α) e (g.factorThin y hK) (g.factorLevel y hK)
      (g.factorNet y hK) n = TwoAhead.next e (g'.factorThin y hK) (g'.factorLevel y hK)
        (g'.factorNet y hK) n := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · funext h
      rw [TwoAhead.next_of_lt e (g.factorThin y hK) _ _ h2,
        TwoAhead.next_of_lt e (g'.factorThin y hK) _ _ h2']
    · refine TwoAhead.next_eq_of_t_eq e hk hk' (hs 1 hk0) (hs k le_rfl) (hU k (by omega))
        (hl k hk0 le_rfl) (hU (k + 1) le_rfl) ?_
      rw [Grid.factorLevel, Grid.factorLevel, Nat.add_sub_cancel, hk, hk', Nat.add_sub_cancel]
      exact levelOn_congr_of_le y hk0 (fun j _ hj ↦ hs j hj) h2 h2'
  ext x : 1
  rw [taThinned, taThinned, twoAhead_policy, twoAhead_policy, hnext]

end Thinned

/-- **Information used** [INC-P014, Lemma `lem:member`]. -/
@[nolint unusedArguments]
theorem learners_infoModel {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) :
    InfoModel (3 : ℕ∞) (ta3 e) ∧
      (∀ X : ℝ, 1 ≤ X → InfoModel (2 : ℕ∞) (ta2 e X) ∧ InfoModel (0 : ℕ∞) (ta0 e X)) ∧
      InfoModel (0 : ℕ∞) (ta0Adaptive e) :=
  ⟨infoModel_ta3 e, fun X _ ↦ ⟨infoModel_ta2 e X, infoModel_taThinned _ e⟩,
    infoModel_taThinned _ e⟩

end Incognita.P014
