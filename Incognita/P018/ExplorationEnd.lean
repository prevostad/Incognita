/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExplorationRun
import Incognita.TransferBandits.PlanTestCommitMeasurable
import LMLExplore.Analysis.SpecialFunctions.Log.Basic

/-! # P018: the end of the exploration of `Plan-Test-Commit`

The deterministic part of the proof of [INC-P018, lem:risk]: on every value of the stacks, the
exploration ends (Step 1), its last state reads only the observations that it has made, and a run
that falls back on UCB1 plays UCB1 on the part of the stacks that the exploration has not read
(Step 3).

## Main statements

* `exists_ptcState_end`: the exploration ends.
* `ptcState_eq_of_end`, `ptcState_congr`: the last state is constant, and depends only on the
  observations made.
* `onlineRegret_restart_ucb`: the regret of a run that plays UCB1 without memory from a round on.
* `onlineRegret_ptcHist_fallback`: the regret of a run that falls back on UCB1. -/

@[expose] public section

open MeasureTheory Learning Bandits Incognita.TransferBandits

open Incognita.BatchedBandits (ucbArm)

open scoped ENNReal NNReal

namespace Incognita.P018

/-- The history of the first `n` rounds reads only the observations that it counts. -/
lemma stackHist_congr {α : Type*} (f : (n : ℕ) → (Fin n → α × ℝ) → α) {X X' : α → ℕ → ℝ} {n : ℕ}
    (h : ∀ a, ∀ l < onlineCount a (stackHist f X n), X' a l = X a l) {m : ℕ} (hm : m ≤ n) :
    stackHist f X' m = stackHist f X m := by
  classical
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt := onlineCount_stackHist_mono f X (f m (stackHist f X m)) hm
    beta_reduce at hlt
    rw [onlineCount_stackHist_succ, ite_eq_left rfl] at hlt
    rw [stackHist_succ, stackHist_succ, ih (by omega), h _ _ (by omega)]

variable {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace ι]
  {M : StructuredModel Θ α ι}

/-- [INC-P018, proof of Lemma `lem:risk`, Step 1] The levels at which numbers of pulls at most `m`
suffice are bounded, for the arms that have an alternative of finite prior evidence. -/
lemma exists_bound_of_isSufficient (hκ : M.divergenceBound ≠ ∞) (γ : Θ → EReal) (g : ℝ) (m : ℕ) :
    ∃ B : ℝ, ∀ (L : ℝ) (θ : Θ) (k : α) (q : α → ℝ≥0), (∃ ϑ ∈ M.suboptimalBy k g, γ ϑ ≠ ⊤) →
      (∀ a, q a ≤ m) → M.IsSufficient γ g L θ k q → L ≤ B := by
  have hk : ∀ k, ∃ B : ℝ, ∀ (L : ℝ) (θ : Θ) (q : α → ℝ≥0), (∃ ϑ ∈ M.suboptimalBy k g, γ ϑ ≠ ⊤) →
      (∀ a, q a ≤ m) → M.IsSufficient γ g L θ k q → L ≤ B := fun k ↦ by
    by_cases h : ∃ ϑ ∈ M.suboptimalBy k g, γ ϑ ≠ ⊤
    swap
    · exact ⟨0, fun L θ q h' ↦ (h h').elim⟩
    obtain ⟨ϑ, hϑ, htop⟩ := h
    set D : ℝ≥0∞ := ∑ _a : α, (m : ℝ≥0∞) * M.divergenceBound with hD
    have hD' : D ≠ ∞ := ENNReal.sum_ne_top.2 fun a _ ↦ ENNReal.mul_ne_top (by simp) hκ
    refine ⟨D.toReal + (γ ϑ).toReal, fun L θ q _ hq hs ↦ ?_⟩
    have h1 : ∑ a, (q a : ℝ≥0∞) * M.targetKL a θ ϑ ≤ D := by
      refine Finset.sum_le_sum fun a _ ↦ mul_le_mul' (by exact_mod_cast hq a) ?_
      exact le_add_left (le_sup_of_le_left (le_iSup_of_le a (le_iSup₂_of_le θ ϑ le_rfl)))
    have h2 : (L : EReal) ≤ (D : EReal) + γ ϑ :=
      (hs ϑ hϑ).trans (by gcongr)
    have hbot : γ ϑ ≠ ⊥ := fun h ↦ by simp [h] at h2
    rw [← EReal.coe_toReal htop hbot, ← ENNReal.ofReal_toReal hD', EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg] at h2
    exact_mod_cast h2
  choose B hB using hk
  obtain ⟨C, hC⟩ := Finite.exists_le B
  exact ⟨C, fun L θ k q h1 h2 h3 ↦ (hB k L θ q h1 h2 h3).trans (hC k)⟩

variable [Nonempty Θ] [Nonempty α] (e : Fin (Fintype.card α) ≃ α) (S : Schedule α) (g : ℝ) (T : ℕ)
  (γ : Θ → EReal) (X : α → ℕ → ℝ)

/-- [INC-P018, proof of Lemma `lem:risk`, Step 1] An iteration that does not end the exploration
carries out a plan `p ≠ n`, or makes a new plan, for an arm that has an alternative of finite prior
evidence. -/
lemma ptcStep_of_explore {s : PTCState α} (hs : s.phase = .explore)
    (h : (M.ptcStep e S g T γ X s).phase = .explore) :
    (∃ k p, s.plan = some (k, p) ∧ p ≠ s.counts ∧ (M.ptcStep e S g T γ X s).margin = s.margin ∧
      (M.ptcStep e S g T γ X s).counts = fun a ↦ min (p a) (2 * s.counts a)) ∨
    ((M.ptcStep e S g T γ X s).margin = s.margin + 1 ∧
      ∃ (θ : Θ) (k : α) (q : α → ℝ≥0), (∃ ϑ ∈ M.suboptimalBy k g, γ ϑ ≠ ⊤) ∧
        (∀ a, q a ≤ S.maxPulls T) ∧
          M.IsSufficient γ g ((1 + (s.margin + 1) * S.slack T) * Real.log T) θ k q) := by
  have hreplan (θ : Θ) (k : α) (hk : ∃ ϑ ∈ M.suboptimalBy k g, γ ϑ ≠ ⊤)
      (h : (M.ptcReplan S g T γ θ k s).phase = .explore) :
      (M.ptcReplan S g T γ θ k s).margin = s.margin + 1 ∧
      ∃ (θ : Θ) (k : α) (q : α → ℝ≥0), (∃ ϑ ∈ M.suboptimalBy k g, γ ϑ ≠ ⊤) ∧
        (∀ a, q a ≤ S.maxPulls T) ∧
          M.IsSufficient γ g ((1 + (s.margin + 1) * S.slack T) * Real.log T) θ k q := by
    unfold StructuredModel.ptcReplan at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ with hq
    obtain ⟨q, hq, hq'⟩ := hq
    exact ⟨rfl, θ, k, q, hk, fun a ↦ (hq a).2, hq'⟩
  have hstep : M.ptcStep e S g T γ X s =
      M.ptcDecide e S g T γ X s (M.ptcEstimate γ (S.level T) (S.radius T) X s.counts) := by
    simp only [StructuredModel.ptcStep, hs]
  rw [hstep] at h ⊢
  unfold StructuredModel.ptcDecide at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with htest
  push Not at htest
  obtain ⟨ϑ, hϑ, hlt⟩ := htest
  -- the test fails at an alternative, whose prior evidence is finite
  have hfin : γ ϑ ≠ ⊤ := fun htop ↦ by
    have hne : ∑ k, laplaceEvidence (S.level T) (s.counts k) (X k) (M.target ϑ k) ≠ ⊥ :=
      Finset.sum_induction _ (· ≠ (⊥ : EReal)) (fun a b ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩)
        EReal.zero_ne_bot fun k _ ↦ laplaceEvidence_ne_bot _ _ _ _
    rw [StructuredModel.totalEvidence, htop, EReal.add_top_of_ne_bot hne] at hlt
    exact not_top_lt hlt
  rcases hplan : s.plan with _ | ⟨k', p⟩
  · simp only [hplan] at h ⊢
    exact .inr (hreplan _ _ ⟨ϑ, hϑ, hfin⟩ h)
  · simp only [hplan] at h ⊢
    split_ifs at h ⊢ with h'
    · exact .inl ⟨k', p, rfl, h'.2.1, rfl, rfl⟩
    · exact .inr (hreplan _ _ ⟨ϑ, hϑ, hfin⟩ h)

/-- When the learner commits to `k`, the evidence of the observations made passes the test against
the alternatives of `k`. -/
lemma le_totalEvidence_of_commit {s : PTCState α} {k : α} (hs : s.phase = .explore)
    (h : (M.ptcStep e S g T γ X s).phase = .commit k) : ∀ ϑ ∈ M.suboptimalBy k g,
      (Real.log T : EReal) ≤
        M.totalEvidence (S.level T) γ X (M.ptcStep e S g T γ X s).counts ϑ := by
  have hreplan (θ : Θ) (k' : α) : (M.ptcReplan S g T γ θ k' s).phase ≠ .commit k := by
    unfold StructuredModel.ptcReplan
    dsimp only
    split_ifs <;> exact fun h ↦ by cases h
  have hstep : M.ptcStep e S g T γ X s =
      M.ptcDecide e S g T γ X s (M.ptcEstimate γ (S.level T) (S.radius T) X s.counts) := by
    simp only [StructuredModel.ptcStep, hs]
  rw [hstep] at h ⊢
  unfold StructuredModel.ptcDecide at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with htest
  · cases h
    exact htest
  rcases hplan : s.plan with _ | ⟨k', p⟩
  · simp only [hplan] at h
    exact (hreplan _ _ h).elim
  · simp only [hplan] at h
    split_ifs at h
    · rw [hs] at h
      cases h
    · exact (hreplan _ _ h).elim

variable {S T}

/-- [INC-P018, Lemma `lem:risk`, first claim] **The exploration ends**, on every value of the prior
data and of the stacks. Each iteration makes a new plan or a pull, so the sum of the number of plans
and of the counts increases. -/
lemma exists_ptcState_end (hκ : M.divergenceBound ≠ ∞) (hT : S.start ≤ T) :
    ∃ i, (M.ptcState e S g T γ X i).phase ≠ .explore ∧
      ∀ j < i, (M.ptcState e S g T γ X j).phase = .explore := by
  classical
  suffices h : ∃ i, (M.ptcState e S g T γ X i).phase ≠ .explore from
    ⟨Nat.find h, Nat.find_spec h, fun j hj ↦ not_not.1 (Nat.find_min h hj)⟩
  by_contra! hex
  have hT' : (S.start : ℝ) ≤ T := by exact_mod_cast hT
  have hlog := Real.one_le_log_natCast_of_three_le (S.three_le_start.trans hT)
  have hξ : 0 < S.slack T := Real.rpow_pos_of_pos (by linarith [S.one_le_width T hT']) _
  obtain ⟨B, hB⟩ := exists_bound_of_isSufficient hκ γ g (S.maxPulls T)
  set C : ℝ := |B| / (S.slack T * Real.log T) with hC
  have hpot : ∀ i, i ≤ (M.ptcState e S g T γ X i).margin +
      ∑ a, (M.ptcState e S g T γ X i).counts a ∧
        ((M.ptcState e S g T γ X i).margin : ℝ) ≤ C := fun i ↦ by
    induction i with
    | zero => exact ⟨Nat.zero_le _, by rw [ptcState_zero]; push_cast; positivity⟩
    | succ i ih =>
      have hnext := hex (i + 1)
      have hmono := fun a ↦ ptcState_counts_mono (M := M) e g γ X hT a i.le_succ
      have hb := (ptcState_bounds (M := M) e g γ X hT i).2
      rw [ptcState_succ] at hnext ⊢
      simp only [Nat.succ_eq_add_one, ptcState_succ] at hmono
      rcases ptcStep_of_explore e S g T γ X (hex i) hnext with
        ⟨k, p, hplan, hne, hmar, hcounts⟩ | ⟨hmar, θ, k, q, hk, hq, hs⟩
      · rw [hmar]
        refine ⟨?_, ih.2⟩
        obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
        have hpos : 0 < (M.ptcState e S g T γ X i).counts a :=
          lt_of_lt_of_le (Nat.ceil_pos.2 (Real.sqrt_pos.2 (by linarith)))
            (ptcState_counts_mono (M := M) e g γ X hT a i.zero_le)
        have hlt : ∑ a, (M.ptcState e S g T γ X i).counts a <
            ∑ a, (M.ptcStep e S g T γ X (M.ptcState e S g T γ X i)).counts a := by
          refine Finset.sum_lt_sum (fun a _ ↦ hmono a) ⟨a, Finset.mem_univ a, ?_⟩
          rw [hcounts]
          have := (hb k p hplan a).1
          exact lt_min (lt_of_le_of_ne this (Ne.symm ha)) (by omega)
        omega
      · rw [hmar]
        have hle := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hmono a
        refine ⟨by omega, ?_⟩
        have h1 := (hB _ θ k q hk hq hs).trans (le_abs_self B)
        rw [hC, le_div_iff₀ (by positivity)]
        push_cast
        nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C + Fintype.card α * S.maxPulls T)
  obtain ⟨h1, h2⟩ := hpot n
  have h3 : ∑ a, (M.ptcState e S g T γ X n).counts a ≤ Fintype.card α * S.maxPulls T := by
    simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
      (ptcState_bounds (M := M) e g γ X hT n).1 a
  have h1' : (n : ℝ) ≤ (M.ptcState e S g T γ X n).margin +
      (∑ a, (M.ptcState e S g T γ X n).counts a : ℕ) := by exact_mod_cast h1
  have h3' : ((∑ a, (M.ptcState e S g T γ X n).counts a : ℕ) : ℝ) ≤
      Fintype.card α * S.maxPulls T := by exact_mod_cast h3
  linarith

/-- The exploration is shorter than the horizon. -/
lemma sum_counts_le (hT : S.start ≤ T) (i : ℕ) :
    ∑ a, (M.ptcState e S g T γ X i).counts a ≤ Fintype.card α * S.maxPulls T ∧
      Fintype.card α * S.maxPulls T ≤ T := by
  refine ⟨by simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
    (ptcState_bounds (M := M) e g γ X hT i).1 a, ?_⟩
  have hK : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h1 : (S.maxPulls T : ℝ) ≤ T / Fintype.card α :=
    (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ hK, mul_comm] at h1
  exact_mod_cast h1

variable (S T)

/-- After the end of the exploration the state is constant. -/
lemma ptcState_eq_of_end {i j : ℕ} (hi : (M.ptcState e S g T γ X i).phase ≠ .explore)
    (hij : i ≤ j) : M.ptcState e S g T γ X j = M.ptcState e S g T γ X i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rw [ptcState_succ, ih]
    unfold StructuredModel.ptcStep
    split
    · rename_i h; exact (hi h).elim
    · rfl

/-- The state `i` reads only the observations made before it. -/
lemma ptcState_congr {X X' : α → ℕ → ℝ} {n : α → ℕ} (hX : ∀ a, ∀ l < n a, X' a l = X a l) {i : ℕ}
    (hn : ∀ j < i, ∀ a, (M.ptcState e S g T γ X j).counts a ≤ n a) :
    M.ptcState e S g T γ X' i = M.ptcState e S g T γ X i := by
  induction i with
  | zero => rw [ptcState_zero, ptcState_zero]
  | succ i ih =>
    rw [ptcState_succ, ptcState_succ, ih fun j hj ↦ hn j (hj.trans i.lt_succ_self)]
    exact M.ptcStep_congr e S g T γ _ fun a l hl ↦ by
      rw [hX a l (hl.trans_le (hn i i.lt_succ_self a))]

variable {S T}

omit [MeasurableSpace α] in
open Classical in
/-- UCB1 at two equal rounds, after two equal histories. -/
lemma ucbArm_congr {n m : ℕ} (hnm : n = m) {h : Fin n → α × ℝ} {h' : Fin m → α × ℝ}
    (hh : ∀ j : Fin n, h j = h' (Fin.cast hnm j)) :
    ucbArm e n (pairsHist h) = ucbArm e m (pairsHist h') := by
  subst hnm
  exact congrArg _ (congrArg _ (funext hh))

open Classical in
/-- [INC-P018, proof of Lemma `lem:risk`, Step 3] **A run that plays UCB1 without memory** in the
rounds `N ≤ n < N + R`: its regret is that of its first `N` rounds plus the regret of UCB1 on the
part of the stacks that these rounds have not read. -/
lemma onlineRegret_restart_ucb (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ) {N R : ℕ}
    {c : α → ℕ} (hc : ∀ a, onlineCount a (stackHist f X N) = c a)
    (h : ∀ n (hn : N ≤ n), n < N + R → f n (stackHist f X n) =
      ucbArm e (n - N) (pairsHist fun j ↦ stackHist f X n ⟨N + j, by omega⟩))
    (ν : ProbabilityTheory.Kernel α ℝ) :
    onlineRegret ν (stackHist f X (N + R)) = ∑ a, gap ν a * c a +
      onlineRegret ν (stackHist (fun n h ↦ ucbArm e n (pairsHist h)) (fun a l ↦ X a (c a + l))
        R) := by
  set H := stackHist f X with hH
  set U : (n : ℕ) → Fin n → α × ℝ := stackHist (fun n h ↦ ucbArm e n (pairsHist h))
    (fun a l ↦ X a (c a + l)) with hU
  have key : ∀ r ≤ R, (∀ (j : ℕ) (hj : j < r), H (N + r) ⟨N + j, by omega⟩ = U r ⟨j, hj⟩) ∧
      ∀ a, onlineCount a (H (N + r)) = c a + onlineCount a (U r) := fun r ↦ by
    induction r with
    | zero =>
      refine fun _ ↦ ⟨fun j hj ↦ (Nat.not_lt_zero _ hj).elim, fun a ↦ ?_⟩
      have h3 : onlineCount a (U 0) = 0 := by simp [onlineCount]
      rw [h3]
      exact hc a
    | succ r ih =>
      intro hr
      have ih := ih (by omega)
      have harm : f (N + r) (H (N + r)) = ucbArm e r (pairsHist (U r)) := by
        rw [h (N + r) (by omega) (by omega)]
        exact ucbArm_congr e (Nat.add_sub_cancel_left N r) fun j ↦
          ih.1 j (by have := j.isLt; omega)
      have hHs : H (N + (r + 1)) = Fin.snoc (α := fun _ ↦ α × ℝ) (H (N + r))
          (f (N + r) (H (N + r)), X (f (N + r) (H (N + r)))
            (onlineCount (f (N + r) (H (N + r))) (H (N + r)))) := stackHist_succ _ _ _
      have hUs : U (r + 1) = Fin.snoc (α := fun _ ↦ α × ℝ) (U r)
          (ucbArm e r (pairsHist (U r)), X (ucbArm e r (pairsHist (U r)))
            (c (ucbArm e r (pairsHist (U r))) +
              onlineCount (ucbArm e r (pairsHist (U r))) (U r))) := stackHist_succ _ _ _
      refine ⟨fun j hj ↦ ?_, fun a ↦ ?_⟩
      · rw [hHs, hUs, harm, ih.2]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
        · simpa [Fin.snoc, hj', show N + j < N + r by omega] using ih.1 j hj'
        · simp [Fin.snoc]
      · have h1 := onlineCount_stackHist_succ f X (N + r) a
        have h2 := onlineCount_stackHist_succ (fun n h ↦ ucbArm e n (pairsHist h))
          (fun a l ↦ X a (c a + l)) r a
        rw [← hH, harm] at h1
        rw [← hU] at h2
        rw [← add_assoc, h1, h2, ih.2, add_assoc]
  simp only [onlineRegret, (key R le_rfl).2, Nat.cast_add, mul_add, Finset.sum_add_distrib]

open Classical in
/-- [INC-P018, proof of Lemma `lem:risk`, Step 3] **A run that falls back on UCB1**: its regret is
the cost of the exploration plus the regret of UCB1 on the part of the stacks that the exploration
has not read. -/
lemma onlineRegret_ptcHist_fallback (hT : S.start ≤ T) {i : ℕ}
    (hi : ∀ j < i, (M.ptcState e S g T γ X j).phase = .explore)
    (hf : (M.ptcState e S g T γ X i).phase = .fallback) (θ : Θ) :
    onlineRegret (M.target θ) (M.ptcHist e S g T γ X) =
      ∑ a, gap (M.target θ) a * (M.ptcState e S g T γ X i).counts a +
        onlineRegret (M.target θ) (stackHist (fun n h ↦ ucbArm e n (pairsHist h))
          (fun a l ↦ X a ((M.ptcState e S g T γ X i).counts a + l))
            (T - ∑ a, (M.ptcState e S g T γ X i).counts a)) := by
  have hNT := (sum_counts_le (M := M) e g γ X hT i).1.trans (sum_counts_le (M := M) e g γ X hT i).2
  have hend : (M.ptcState e S g T γ X i).phase ≠ .explore := by rw [hf]; exact fun h ↦ by cases h
  have hle := fun b ↦ onlineCount_le_counts (M := M) e g γ X hT (fun _ ↦ rfl) hi le_rfl b
  have hafter := fun r ↦ ptcArm_after_exploration (M := M) e g γ X hT (fun _ ↦ rfl) hi hend
    (Nat.le_add_right _ r)
  set c := (M.ptcState e S g T γ X i).counts with hc
  have h := onlineRegret_restart_ucb e (fun _ h ↦ M.ptcArm e S g T γ h) X (N := ∑ a, c a)
    (R := T - ∑ a, c a) (fun a ↦ le_antisymm (hle a) (le_onlineCount_of_sum_le _ X hle le_rfl a))
    (fun n hn _ ↦ ?_) (M.target θ)
  · rw [Nat.add_sub_cancel' hNT] at h
    exact h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine (hafter r).trans ?_
    simp only [StructuredModel.ptcPlay, hf]
    rfl

end Incognita.P018
