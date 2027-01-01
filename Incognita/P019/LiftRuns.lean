/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftFailures
public import Incognita.P019.DuelLaw
public import Incognita.P019.FiniteMeans

/-! # P019, `lem:service` and `lem:leader`: the runs of `Lift`

The claims of [INC-P019, Lemmas `lem:service` and `lem:leader`] hold for every outcome: the seeds
`u` and the stacks `X` are fixed, and the run `ω` of `Lift` is determined by them.

* **Unavailable samples.** `Lift` decides at the end `s_k` from the stacks observed at `s_k`,
  completed by `0`. Each of its decisions either reads observed samples only, or is negative because
  the duels need more samples than the count. So the leader, the rejections and the targets are
  those of the true stacks (`leader_congr`, `isRejected_congr`, `target_congr`), and an arm is below
  its target in the run exactly when it is for the true stacks (`isBelowTarget_hist_iff`).
* `service`: some round of a period, of a level large enough, has no arm below its target.
* `wrong_leader`: a sub-optimal leader has a cause among the failures of the tests.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Incognita.BatchedBandits
  Incognita.BatchedBandits.Lift

namespace Incognita.P019

/-! ### The decisions depend on the available samples only -/

section Congr

variable {α : Type*} {K : ℕ} (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ)
  (Ψ : TwoSampleStatistic) (u : Seed α) {X X' : α → ℕ → ℝ} {N : α → ℕ}

/-- `n` duels of level `j` read at most `n T_j` samples of their first arm. -/
lemma sum_duelPulls_le (X : α → ℕ → ℝ) (j : ℕ) (c d : α) (n : ℕ) :
    ∑ κ ∈ range n, duelPulls box β₀ u X j c d κ ≤ n * duelLength β₀ j := by
  refine (sum_le_card_nsmul (range n) _ (duelLength β₀ j)
    fun κ _ ↦ duelCost_le box (duelLength β₀ j) (X c) (X d) (u (j, c, d, κ)) _).trans_eq ?_
  rw [card_range, smul_eq_mul]

/-- The duels that read available samples only do not depend on the other ones. -/
lemma duelPulls_congr (h : ∀ c, ∀ i < N c, X c i = X' c i) {j n : ℕ} {c d : α}
    (hc : ∑ κ ∈ range n, duelPulls box β₀ u X j c d κ ≤ N c) (hd : n * duelLength β₀ j ≤ N d)
    {κ : ℕ} (hκ : κ < n) : duelPulls box β₀ u X' j c d κ = duelPulls box β₀ u X j c d κ := by
  have h1 := chainRead_fst box (duelLength β₀ j) (fun κ ↦ u (j, c, d, κ)) (X c) (X d) n
  have h2 := chainRead_fst_add_snd box (duelLength β₀ j) (fun κ ↦ u (j, c, d, κ)) (X c) (X d) n
  exact chainCost_congr box _ (fun i hi ↦ h c i (hi.trans_le (h1.trans_le hc)))
    (fun i hi ↦ h d i (by omega)) hκ

lemma worseVotes_congr (h : ∀ c, ∀ i < N c, X c i = X' c i) {j n : ℕ} {c d : α}
    (hc : ∑ κ ∈ range n, duelPulls box β₀ u X j c d κ ≤ N c) (hd : n * duelLength β₀ j ≤ N d) :
    worseVotes box β₀ u X' j c d n = worseVotes box β₀ u X j c d n := by
  refine sum_congr rfl fun κ hκ ↦ ?_
  have h1 := duelPulls_congr box β₀ u h hc hd (mem_range.1 hκ)
  unfold duelPulls at h1
  simp only [chainVerdict, h1]

/-- The votes between two arms of `𝒲_k` read available samples only. -/
lemma beats_congr (h : ∀ c, ∀ i < N c, X c i = X' c i) {j : ℕ} {c d : α}
    (hc : c ∈ wellSampled β₀ N j) (hd : d ∈ wellSampled β₀ N j) :
    Beats e box β₀ u X' j c d ↔ Beats e box β₀ u X j c d := by
  unfold Beats
  rw [worseVotes_congr box β₀ u h ((sum_duelPulls_le box β₀ u X j c d _).trans hc) hd,
    worseVotes_congr box β₀ u h ((sum_duelPulls_le box β₀ u X j d c _).trans hd) hc]

/-- The estimate of a mean cost, if the plan is available, reads available samples only. -/
lemma meanCost_congr (h : ∀ c, ∀ i < N c, X c i = X' c i) {i : ℕ} {c d : α}
    (hc : numMeanDuels i * meanCost box β₀ u X i c d ≤ N c)
    (hd : numMeanDuels i * duelLength β₀ i ≤ N d) :
    meanCost box β₀ u X' i c d = meanCost box β₀ u X i c d := by
  have h1 : ∑ κ ∈ range (numMeanDuels i), duelPulls box β₀ u X i c d κ ≤ N c := by
    rcases (numMeanDuels i).eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [meanCost, mul_div_cancel₀ _ (by exact_mod_cast h0.ne')] at hc
      exact_mod_cast hc
  unfold meanCost
  congr 1
  exact sum_congr rfl fun κ hκ ↦ by rw [duelPulls_congr box β₀ u h h1 hd (mem_range.1 hκ)]

variable [Fintype α] [Nonempty α]

/-- The **leader** does not depend on the unavailable samples. -/
lemma leader_congr (h : ∀ c, ∀ i < N c, X c i = X' c i) (j : ℕ) :
    leader e box β₀ u X' N j = leader e box β₀ u X N j := by
  classical
  unfold leader
  congr 1
  funext c
  by_cases hc : c ∈ wellSampled β₀ N j
  · simp only [hc, ite_true, Nat.cast_inj]
    refine sum_congr rfl fun d _ ↦ ?_
    refine if_congr (and_congr_right fun hd ↦ and_congr_right fun _ ↦ ?_) rfl rfl
    exact beats_congr e box β₀ u h hc hd
  · simp only [hc, ite_false]

private lemma isRejected_of_agree (h : ∀ c, ∀ i < N c, X c i = X' c i) {j : ℕ} {φ : ℝ} {c : α}
    (hr : IsRejected e box β₀ Ψ u X N j φ c) : IsRejected e box β₀ Ψ u X' N j φ c := by
  obtain ⟨hl, d, hd, hdc, hv, hs⟩ := hr
  have hmV : numDuels β₀ j * duelLength β₀ j ≤ N d :=
    (Nat.mul_le_mul_right _ (by omega)).trans hd
  rw [testSize_le_iff] at hs
  have hcost : testCost box β₀ u X j c d ≤ N c := by
    split_ifs at hs with h0
    · exact hs
    · obtain ⟨n, hn, hn', -⟩ := hs
      exact (le_max_right _ _).trans (hn'.trans hn)
  have hcost' : testCost box β₀ u X' j c d = testCost box β₀ u X j c d :=
    sum_congr rfl fun κ hκ ↦ duelPulls_congr box β₀ u h hcost hmV (mem_range.1 hκ)
  refine ⟨by rwa [leader_congr e box β₀ u h], d, hd, hdc, ?_, ?_⟩
  · rwa [worseVotes_congr box β₀ u h hcost hmV]
  · rw [testSize_le_iff, hcost']
    split_ifs at hs ⊢ with h0
    · exact hs
    · obtain ⟨n, hn, hn', hΨ⟩ := hs
      refine ⟨n, hn, hn', hΨ.trans_eq ?_⟩
      have h1 : (fun i : Fin n ↦ X c i) = fun i : Fin n ↦ X' c i :=
        funext fun i ↦ h c i (i.isLt.trans_le hn)
      have h2 : (fun i : Fin (maxSamples β₀ j) ↦ X d i) = fun i : Fin _ ↦ X' d i :=
        funext fun i ↦ h d i (i.isLt.trans_le hd)
      rw [h1, h2]

/-- The **rejections** do not depend on the unavailable samples. -/
lemma isRejected_congr (h : ∀ c, ∀ i < N c, X c i = X' c i) (j : ℕ) (φ : ℝ) (c : α) :
    IsRejected e box β₀ Ψ u X' N j φ c ↔ IsRejected e box β₀ Ψ u X N j φ c :=
  ⟨isRejected_of_agree e box β₀ Ψ u fun c i hi ↦ (h c i hi).symm,
    isRejected_of_agree e box β₀ Ψ u h⟩

/-- The **targets** do not depend on the unavailable samples. -/
lemma target_congr (h : ∀ c, ∀ i < N c, X c i = X' c i) (j : ℕ) (φ : ℝ) (i : ℕ) (c : α) :
    target e box β₀ Ψ u X' N j φ i c = target e box β₀ Ψ u X N j φ i c := by
  have h' : ∀ c, ∀ i < N c, X' c i = X c i := fun c i hi ↦ (h c i hi).symm
  unfold target IsAvailable
  rw [isRejected_congr e box β₀ Ψ u h, leader_congr e box β₀ u h]
  by_cases hd : numMeanDuels i * duelLength β₀ i ≤ N (leader e box β₀ u X N j)
  · by_cases hc : numMeanDuels i * meanCost box β₀ u X i c (leader e box β₀ u X N j) ≤ N c
    · rw [meanCost_congr box β₀ u h hc hd]
    · by_cases hc' : numMeanDuels i * meanCost box β₀ u X' i c (leader e box β₀ u X N j) ≤ N c
      · exact absurd (meanCost_congr box β₀ u h' hc' hd ▸ hc') hc
      · simp [hc, hc']
  · simp [hd]

end Congr

/-! ### The runs -/

section Run

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {K : ℕ}
  (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (Ψ : TwoSampleStatistic)
  {D : LiftSchedule} {u : Seed α} {X : α → ℕ → ℝ} {ω : ℕ → Round Unit α ℝ}

/-- **The targets of a run** are those of the true stacks: in the period `s_k ≤ n < s_{k+1}`, an arm
is below its target if and only if its count is smaller than the target computed from `X` and from
the counts at `s_k`. -/
lemma isBelowTarget_hist_iff {g : Grid K} (hD : D.IsSchedule g)
    (hrew : ∀ n, IT.feedback n ω = X (IT.action n ω) (pullCount IT.action (IT.action n ω) n ω))
    {k n : ℕ} (hk : 1 ≤ k) (h1 : D.stop k ≤ n) (h2 : n < D.stop (k + 1)) (c : α) :
    IsBelowTarget e box β₀ Ψ D u (IT.hist n ω) c ↔ (pullCount IT.action c n ω : ℝ) <
      target e box β₀ Ψ u X (fun c ↦ pullCount IT.action c (D.stop k) ω) (D.testLevel k) (D.conf k)
        (D.level (n + 1)) c := by
  have hp : D.period n = k := (hD.period_eq_iff hk).2 ⟨h1, h2⟩
  have hc : HY.count (IT.hist n ω) (D.stop k) = fun c ↦ pullCount IT.action c (D.stop k) ω :=
    funext fun c ↦ HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) (ω := ω) h1 c
  have hX : ∀ c, ∀ i < pullCount IT.action c (D.stop k) ω,
      X c i = histStack (D.stop k) (IT.hist n ω) c i := fun c i hi ↦
    (histStack_history_eq (A := fun t _ ↦ IT.action t ω) (Y := fun t _ ↦ IT.feedback t ω)
      (ω := (fun _ ↦ 0, fun i c ↦ X c i)) hrew h1 hi).symm
  rw [IsBelowTarget, hp, hc, target_congr e box β₀ Ψ u hX,
    pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)]
  rfl

/-- **The leaders of a run** are those of the true stacks and of the counts at `s_k`. -/
lemma currentLeader_hist {g : Grid K} (hD : D.IsSchedule g)
    (hrew : ∀ n, IT.feedback n ω = X (IT.action n ω) (pullCount IT.action (IT.action n ω) n ω))
    {k n : ℕ} (hk : 1 ≤ k) (h1 : D.stop k ≤ n) (h2 : n < D.stop (k + 1)) :
    currentLeader e box β₀ D u (IT.hist n ω) =
      leader e box β₀ u X (fun c ↦ pullCount IT.action c (D.stop k) ω) (D.testLevel k) := by
  have hp : D.period n = k := (hD.period_eq_iff hk).2 ⟨h1, h2⟩
  have hc : HY.count (IT.hist n ω) (D.stop k) = fun c ↦ pullCount IT.action c (D.stop k) ω :=
    funext fun c ↦ HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) (ω := ω) h1 c
  rw [currentLeader, hp, hc]
  exact leader_congr e box β₀ u (fun c i hi ↦
    (histStack_history_eq (A := fun t _ ↦ IT.action t ω) (Y := fun t _ ↦ IT.feedback t ω)
      (ω := (fun _ ↦ 0, fun i c ↦ X c i)) hrew h1 hi).symm) _

omit [DecidableEq α] in
/-- [INC-P019, proof of Lemma `lem:service`] A target is at least `2 m_i`. -/
lemma two_mul_numDuels_le_target (hβ : 1 ≤ β₀) (X : α → ℕ → ℝ) (N : α → ℕ) (j : ℕ) (φ : ℝ) (i : ℕ)
    (c : α) : (2 * numDuels β₀ i : ℝ) ≤ target e box β₀ Ψ u X N j φ i c := by
  have h1 : (2 * numDuels β₀ i : ℝ) ≤ maxSamples β₀ i := by
    have := three_le_duelLength hβ i
    exact_mod_cast show 2 * numDuels β₀ i ≤ 4 * numDuels β₀ i * duelLength β₀ i by nlinarith
  unfold target
  split_ifs
  · refine le_min h1 ?_
    have h2 : 0 ≤ meanCost box β₀ u X i c (leader e box β₀ u X N j) := by
      unfold meanCost
      positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) (numDuels β₀ i)]
  · exact h1

end Run

/-- [INC-P019, Lemma `lem:service`] What a period provides. See
`Incognita.Statements.P019.service`. The hypothesis `K ≥ 2`, the first part of `hS`, which is (S1),
and the measurability of the singletons are not used. -/
@[nolint unusedArguments]
theorem service {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    (Ψ : TwoSampleStatistic) (g : Grid (Fintype.card α)) (D : LiftSchedule) (hD : D.IsSchedule g)
    {A k₀ : ℕ} (_hA : 1 ≤ A) (hk₀ : 1 ≤ k₀)
    (hS : ∀ k, k₀ ≤ k →
      D.level (D.stop (k + 1)) ≤ A * D.testLevel k ∧
      Fintype.card α * Lift.maxSamples β₀ (D.level (D.stop (k + 1))) <
        #{t ∈ Finset.Ioc (D.stop k) (D.stop (k + 1)) | D.testLevel (k + 1) ≤ D.level t})
    (u : Lift.Seed α) (X : α → ℕ → ℝ) (ω : ℕ → Round Unit α ℝ)
    (hact : ∀ n, IT.action n ω = Lift.next e box β₀ Ψ D u n (IT.hist n ω))
    (hrew : ∀ n, IT.feedback n ω = X (IT.action n ω) (pullCount IT.action (IT.action n ω) n ω))
    {N : ℕ → α → ℕ} (hN : ∀ k c, N k c = pullCount IT.action c (D.stop k) ω) {k : ℕ}
    (hk : k₀ ≤ k) :
    (∃ t ∈ Set.Ioc (D.stop k) (D.stop (k + 1)), D.testLevel (k + 1) ≤ D.level t ∧
      ∀ c, Lift.target e box β₀ Ψ u X (N k) (D.testLevel k) (D.conf k) (D.level t) c ≤
        N (k + 1) c) ∧
    Lift.leader e box β₀ u X (N k) (D.testLevel k) ∈
      Lift.wellSampled β₀ (N (k + 1)) (D.testLevel (k + 1)) ∧
    (∀ c, ¬ Lift.IsRejected e box β₀ Ψ u X (N k) (D.testLevel k) (D.conf k) c →
      c ∈ Lift.wellSampled β₀ (N (k + 1)) (D.testLevel (k + 1))) ∧
    ∀ c, 2 * Lift.numDuels β₀ (D.testLevel (k + 1)) ≤ N (k + 1) c := by
  obtain rfl : N = fun k c ↦ pullCount IT.action c (D.stop k) ω := funext₂ hN
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hs1 : D.stop 1 ≤ D.stop k := by
    clear hk
    induction k, hk1 using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk1 ih => exact ih.trans (hD.stop_lt k hk1).le
  set V := maxSamples β₀ (D.level (D.stop (k + 1)))
  -- some round of the period, of a level at least `i_{k+1}`, has no arm below its target
  have key : ∃ t ∈ Set.Ioc (D.stop k) (D.stop (k + 1)), D.testLevel (k + 1) ≤ D.level t ∧
      ∀ c, target e box β₀ Ψ u X (fun c ↦ pullCount IT.action c (D.stop k) ω) (D.testLevel k)
        (D.conf k) (D.level t) c ≤ (pullCount IT.action c (D.stop (k + 1)) ω : ℝ) := by
    by_contra! hno
    refine absurd (hS k hk).2 (not_lt.2 ?_)
    let R : α → Finset ℕ := fun a ↦
      {n ∈ range (D.stop (k + 1)) | IT.action n ω = a ∧ pullCount IT.action a n ω < V}
    calc #{t ∈ Ioc (D.stop k) (D.stop (k + 1)) | D.testLevel (k + 1) ≤ D.level t}
      _ ≤ #(univ.biUnion R) := by
        refine card_le_card_of_injOn (· - 1) (fun t ht ↦ ?_) fun t ht t' ht' h ↦ ?_
        · obtain ⟨ht, hl⟩ := mem_filter.1 ht
          obtain ⟨h1, h2⟩ := mem_Ioc.1 ht
          obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
          obtain ⟨c, hc⟩ := hno (n + 1) ⟨h1, h2⟩ hl
          have hb : IsBelowTarget e box β₀ Ψ D u (IT.hist n ω) c :=
            (isBelowTarget_hist_iff e box Ψ hD hrew hk1 (by omega) (by omega) c).2
              (hc.trans_le' (by exact_mod_cast pullCount_mono c (by omega) ω))
          have hb' := (isBelowTarget_next e box β₀ Ψ D u _ (by omega) hb).1
          rw [← hact, isBelowTarget_hist_iff e box Ψ hD hrew hk1 (by omega) (by omega)] at hb'
          have h3 := hb'.trans_le (target_le_maxSamples _ _ _ _ _ _ _ _ _ _ _).1
          have h4 : maxSamples β₀ (D.level (n + 1)) ≤ V :=
            maxSamples_mono hβ₀ (hD.level_mono _ _ (by omega) h2)
          simp only [Nat.add_sub_cancel, R, coe_biUnion, Set.mem_iUnion, mem_coe, mem_filter,
            mem_range, mem_univ, exists_prop, true_and]
          exact ⟨_, by omega, rfl, (by exact_mod_cast h3 : _ < _).trans_le h4⟩
        · have h1 := (mem_Ioc.1 (mem_filter.1 ht).1).1
          have h2 := (mem_Ioc.1 (mem_filter.1 ht').1).1
          dsimp only at h
          omega
      _ ≤ ∑ a, #(R a) := card_biUnion_le
      _ ≤ ∑ _a : α, V := sum_le_sum fun a _ ↦
        LMLExplore.card_filter_action_eq_and_pullCount_lt_le a V _ ω
      _ = Fintype.card α * V := by simp
  refine ⟨key, ?_⟩
  obtain ⟨t, -, hl, ht⟩ := key
  have hnr (c : α) (hc : ¬ IsRejected e box β₀ Ψ u X (fun c ↦ pullCount IT.action c (D.stop k) ω)
      (D.testLevel k) (D.conf k) c) :
      c ∈ wellSampled β₀ (fun c ↦ pullCount IT.action c (D.stop (k + 1)) ω)
        (D.testLevel (k + 1)) := by
    have h1 := ht c
    rw [(target_le_maxSamples _ _ _ _ _ _ _ _ _ _ _).2 hc] at h1
    exact (maxSamples_mono hβ₀ hl).trans (by exact_mod_cast h1)
  refine ⟨hnr _ (not_isRejected_leader _ _ _ _ _ _ _ _ _), hnr, fun c ↦ ?_⟩
  have h1 := (two_mul_numDuels_le_target e box Ψ hβ₀ X _ _ _ _ c).trans (ht c)
  exact (Nat.mul_le_mul_left 2 (numDuels_mono hβ₀ hl)).trans (by exact_mod_cast h1)

/-! ### A wrong leader has a cause -/

section Leader

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] {K : ℕ} (e : Fin K ≃ α)
  (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (ν : Kernel α ℝ)

/-- [INC-P019, proof of Lemma `lem:leader`, the remark on votes] If `𝒲` contains an optimal arm and
all the votes between arms of different means are right, the leader is optimal. -/
lemma gap_leader_eq_zero {u : Seed α} {X : α → ℕ → ℝ} {N : α → ℕ} {j : ℕ}
    (hv : (u, X) ∉ wrongVote e box β₀ ν j) {o : α} (ho : gap ν o = 0)
    (hoW : o ∈ wellSampled β₀ N j) : gap ν (leader e box β₀ u X N j) = 0 := by
  classical
  have hlW := leader_mem_wellSampled e box β₀ u X N ⟨o, hoW⟩
  set l := leader e box β₀ u X N j with hl
  by_contra hne
  have hlt : ∀ c d, gap ν c = 0 → gap ν d ≠ 0 → (ν d)[id] < (ν c)[id] := fun c d hc hd ↦ by
    have h1 := (gap_nonneg (ν := ν) (a := d)).lt_of_ne' hd
    unfold gap at hc h1
    linarith
  have hright : ∀ c d, gap ν c = 0 → gap ν d ≠ 0 → ¬ Beats e box β₀ u X j d c :=
    fun c d hc hd hb ↦ hv ⟨d, c, hlt c d hc hd, hb⟩
  -- the optimal arm wins against `l` and against all the arms that `l` beats
  have hwins : wins e box β₀ u X N j l < wins e box β₀ u X N j o := by
    refine sum_lt_sum (fun d _ ↦ ?_) ⟨l, mem_univ l, ?_⟩
    · by_cases hd : d ∈ wellSampled β₀ N j ∧ d ≠ l ∧ Beats e box β₀ u X j l d
      · have hd0 : gap ν d ≠ 0 := fun h0 ↦ hright d l h0 hne hd.2.2
        have hdo : d ≠ o := fun h0 ↦ hd0 (h0 ▸ ho)
        rw [ite_eq_left hd, ite_eq_left ⟨hd.1, hdo,
          (beats_iff_not_beats e box β₀ u X hdo.symm).2 (hright o d ho hd0)⟩]
      · rw [ite_eq_right hd]
        exact Nat.zero_le _
    · have hlo : l ≠ o := fun h0 ↦ hne (h0 ▸ ho)
      rw [ite_eq_right (by simp), ite_eq_left ⟨hlW, hlo,
        (beats_iff_not_beats e box β₀ u X hlo.symm).2 (hright o l ho hne)⟩]
      exact one_pos
  have h1 := firstArgmax_spec e
    (fun c ↦ if c ∈ wellSampled β₀ N j then (wins e box β₀ u X N j c : ℝ) else -1) o
  rw [← leader, ← hl] at h1
  simp only [hoW, hlW, ite_true, Nat.cast_le] at h1
  omega

end Leader

/-- [INC-P019, Lemma `lem:leader`] A sub-optimal leader has a cause. See
`Incognita.Statements.P019.wrong_leader`. That the laws of `ν` are probability measures is not
used. -/
@[nolint unusedArguments]
theorem wrong_leader {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    (Ψ : TwoSampleStatistic) (g : Grid (Fintype.card α)) (D : LiftSchedule) (hD : D.IsSchedule g)
    {A k₀ : ℕ} (hA : 1 ≤ A) (hk₀ : 1 ≤ k₀)
    (hS : ∀ k, k₀ ≤ k →
      D.level (D.stop (k + 1)) ≤ A * D.testLevel k ∧
      Fintype.card α * Lift.maxSamples β₀ (D.level (D.stop (k + 1))) <
        #{t ∈ Finset.Ioc (D.stop k) (D.stop (k + 1)) | D.testLevel (k + 1) ≤ D.level t})
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (u : Lift.Seed α) (X : α → ℕ → ℝ)
    (ω : ℕ → Round Unit α ℝ)
    (hact : ∀ n, IT.action n ω = Lift.next e box β₀ Ψ D u n (IT.hist n ω))
    (hrew : ∀ n, IT.feedback n ω = X (IT.action n ω) (pullCount IT.action (IT.action n ω) n ω))
    {N : ℕ → α → ℕ} (hN : ∀ k c, N k c = pullCount IT.action c (D.stop k) ω) {k : ℕ}
    (hk : k₀ + 1 ≤ k) :
    0 < gap ν (Lift.leader e box β₀ u X (N k) (D.testLevel k)) →
      (u, X) ∈ Lift.wrongVote e box β₀ ν (D.testLevel k) ∪
        Lift.wrongVote e box β₀ ν (D.testLevel (k - 1)) ∪
        Lift.wrongRejection box β₀ Ψ ν (D.testLevel (k - 1)) (D.conf (k - 1)) := by
  intro hgap
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_contra hno
  simp only [Set.mem_union, not_or] at hno
  obtain ⟨⟨hv, hv'⟩, hr⟩ := hno
  obtain ⟨-, hlead, hnr, -⟩ := service hK e box hβ₀ Ψ g D hD hA hk₀ hS u X ω hact hrew hN
    (show k₀ ≤ k by omega)
  -- no optimal arm is in `𝒲_{k+1}`, so the previous leader is sub-optimal
  have hW (o : α) (ho : gap ν o = 0) :
      o ∉ wellSampled β₀ (N (k + 1)) (D.testLevel (k + 1)) := fun h ↦
    hgap.ne' (gap_leader_eq_zero e box ν hv ho h)
  have hlead' : gap ν (leader e box β₀ u X (N k) (D.testLevel k)) ≠ 0 := fun h ↦ hW _ h hlead
  -- an optimal arm was rejected, by a sub-optimal one
  have ho : gap ν (bestArm ν) = 0 := gap_bestArm
  obtain ⟨-, d, hd, -, hvotes, hsize⟩ := not_not.1 fun h ↦ hW _ ho (hnr _ h)
  refine hr ⟨bestArm ν, d, ho, (gap_nonneg (ν := ν)).lt_of_ne' fun h ↦ hlead' ?_, hvotes, ?_⟩
  · exact gap_leader_eq_zero e box ν hv' h hd
  · exact (hsize.trans_lt (ENat.natCast_lt_top _)).ne

end Incognita.P019
