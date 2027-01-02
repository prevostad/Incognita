/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StackLearner
public import Incognita.P019.DuelLaw
public import Incognita.P019.FiniteMeans

/-! # P019: the runs of the stack learners

Two facts on the learners of `Incognita.BatchedBandits.StackLearner`, for the proofs of
[INC-P019, Lemmas `lem:pairbox` and `lem:unlift`].

* `integral_pullCount_stackLearner_le`: a bound on the count of an arm that holds on every run with
  given seeds and stacks gives a bound on its expectation.
* `nextRequest_chainArm`: a learner that follows the requests of a chain on the observed stacks
  pulls an arm only if the chain, on the true stacks, reads more samples of it than its count; when
  no request is unknown, the chain has read observed samples only.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter Incognita.BatchedBandits

namespace Incognita.P019

/-! ### From the runs to the expectation -/

/-- A bound on the count of `a` that holds on every run of a stack learner with given seeds and
stacks gives a bound on its expectation. In a run, the observed stacks `X'` agree with the stacks
`p.2` on the samples already read. -/
lemma integral_pullCount_stackLearner_le {α : Type*} [Finite α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {R : Type*} [MeasurableSpace R]
    (P : Measure R) [IsProbabilityMeasure P] {f : ℕ → R × (α → ℕ → ℝ) × (α → ℕ) → α}
    (hf : ∀ n, Measurable (f n)) (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α) (t : ℕ)
    {Φ : R × (ℕ → α → ℝ) → ℝ} (hΦ : Measurable Φ) (hΦ0 : ∀ p, 0 ≤ Φ p)
    (hΦi : Integrable Φ (P.prod (streamMeasure ν)))
    (h : ∀ (p : R × (ℕ → α → ℝ)) (ω : ℕ → Round Unit α ℝ),
      (∀ n, ∃ X' : α → ℕ → ℝ, (∀ c, ∀ i < pullCount IT.action c n ω, p.2 i c = X' c i) ∧
        IT.action n ω = f n (p.1, X', fun c ↦ pullCount IT.action c n ω)) →
      (pullCount IT.action a t ω : ℝ) ≤ Φ p) :
    ∫ ω, (pullCount IT.action a t ω : ℝ)
      ∂(trajMeasure (stackLearner P f hf) (Environment.bandit ν)) ≤
        ∫ p, Φ p ∂(P.prod (streamMeasure ν)) := by
  have hm : Measurable fun ω : ℕ → Round Unit α ℝ ↦ (pullCount IT.action a t ω : ℝ) :=
    measurable_from_nat.comp (measurable_pullCount IT.measurable_action a t)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    hm.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hΦ0)
    hΦ.aestronglyMeasurable]
  refine ENNReal.toReal_mono hΦi.lintegral_lt_top.ne ?_
  simp only [ENNReal.ofReal_natCast]
  have hf' : Measurable fun h : Hist Unit α ℝ t ↦ (pullCount' t h a : ENNReal) :=
    measurable_from_nat.comp (measurable_pullCount' t a)
  have hc (ω : ℕ → Round Unit α ℝ) : pullCount IT.action a t ω = pullCount' t (IT.hist t ω) a :=
    pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)
  have hΦ' : Measurable fun p ↦ ENNReal.ofReal (Φ p) := hΦ.ennreal_ofReal
  simp only [hc]
  rw [stackLearner, (lintegral_hist_mixture P _ _ (Environment.bandit ν) t hf').2]
  simp only [← hc]
  rw [lintegral_prod _ hΦ'.aemeasurable]
  refine lintegral_mono fun u ↦ ?_
  set alg : Algorithm Unit α ℝ := Algorithm.deterministic
    (fun n x ↦ f n (u, histStack n x.1, pullCount' n x.1))
    fun n ↦ (measurable_stackLearner_policy hf n).comp (measurable_const.prodMk measurable_fst)
  rw [(IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).lintegral_pullCount_eq_arrayMeasure
    _ ν a t]
  have hrun := (LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit alg
    ν).action_ae_all_eq_deterministic
  refine (lintegral_mono_ae (g := fun ω : ArrayModel.ProbSpace α ℝ ↦ ENNReal.ofReal (Φ (u, ω.2)))
    ?_).trans_eq (measurePreserving_snd.lintegral_comp (f := fun x ↦ ENNReal.ofReal (Φ (u, x)))
      (hΦ'.comp measurable_prodMk_left))
  filter_upwards [hrun] with ω hω
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal (h (u, ω.2) (fun n ↦ ⟨(), ArrayModel.action alg n ω,
    ArrayModel.reward alg n ω⟩) fun n ↦ ?_)
  refine ⟨histStack n (history (noObs _) (ArrayModel.action alg) (ArrayModel.reward alg) n ω),
    fun c i hi ↦ ?_, (hω n).trans ?_⟩
  · exact (histStack_history_eq (fun n ↦ congrFun (ArrayModel.reward_eq alg n) ω) le_rfl hi).symm
  · congr 3
    funext c
    exact (pullCount_eq_pullCount' (O := noObs _) (R' := ArrayModel.reward alg)).symm

/-- For ends that increase to infinity, every round after the end `E k` is in a phase of rank at
least `k`. -/
lemma phaseIndex_spec {E : ℕ → ℕ} (hE : Tendsto E atTop atTop) {k n : ℕ} (h : E k ≤ n) :
    k ≤ phaseIndex E n ∧ E (phaseIndex E n) ≤ n ∧ n < E (phaseIndex E n + 1) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hE.eventually_gt_atTop n)
  have hbdd : BddAbove {k | E k ≤ n} := ⟨b, fun i hi ↦ not_lt.1 fun h ↦
    absurd (hb i h.le) (not_lt.2 hi)⟩
  refine ⟨le_csSup hbdd h, Nat.sSup_mem ⟨k, h⟩ hbdd, not_le.1 fun h1 ↦ ?_⟩
  exact absurd (le_csSup hbdd h1) (not_le.2 (Nat.lt_succ_self _))

/-- **The count of an arm of a learner that works in phases** [INC-P019, proofs of Lemmas
`lem:pairbox` and `lem:unlift`]. If `a` is pulled in the phase `k ≥ k₀` only when its count is at
most `g k + G k`, `g` being deterministic and `G k ≥ 0` a function of the seeds and of the stacks,
then its expected count at `t` is at most `E k₀ + 1 + g K + ∑_{k ≤ K} E[G k]`, `K` being the phase
of `t`. A wrong leader of the phase `k` is a case where `G k` is at least the end of the phase. -/
lemma integral_pullCount_le_of_phases {α : Type*} [Finite α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {R : Type*} [MeasurableSpace R]
    (P : Measure R) [IsProbabilityMeasure P] {f : ℕ → R × (α → ℕ → ℝ) × (α → ℕ) → α}
    (hf : ∀ n, Measurable (f n)) (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α)
    {E : ℕ → ℕ} (hE : Tendsto E atTop atTop) (k₀ : ℕ) {g : ℕ → ℝ}
    (hg : Monotone g) (hg0 : ∀ k, 0 ≤ g k) {G : ℕ → R × (ℕ → α → ℝ) → ℝ}
    (hG : ∀ k, Measurable (G k)) (hG0 : ∀ k p, 0 ≤ G k p)
    (hGi : ∀ k, Integrable (G k) (P.prod (streamMeasure ν)))
    (h : ∀ k, k₀ ≤ k → ∀ n, E k ≤ n → n < E (k + 1) → ∀ (p : R × (ℕ → α → ℝ)) (X' : α → ℕ → ℝ)
      (N : α → ℕ), (∀ c, ∀ i < N c, p.2 i c = X' c i) → N a ≤ n → f n (p.1, X', N) = a →
        (N a : ℝ) ≤ g k + G k p) (t : ℕ) :
    ∫ ω, (pullCount IT.action a t ω : ℝ)
      ∂(trajMeasure (stackLearner P f hf) (Environment.bandit ν)) ≤
        E k₀ + 1 + g (phaseIndex E t) +
          ∑ k ∈ Ico k₀ (phaseIndex E t + 1), ∫ p, G k p ∂(P.prod (streamMeasure ν)) := by
  set K := phaseIndex E t
  let Φ : R × (ℕ → α → ℝ) → ℝ := fun p ↦ E k₀ + 1 + g K + ∑ k ∈ Ico k₀ (K + 1), G k p
  have hsum (p) : 0 ≤ ∑ k ∈ Ico k₀ (K + 1), G k p := sum_nonneg fun k _ ↦ hG0 k p
  have hΦ : Measurable Φ := measurable_const.add (Finset.measurable_sum _ fun k _ ↦ hG k)
  have hSi := integrable_finsetSum (Ico k₀ (K + 1)) fun k _ ↦ hGi k
  refine (integral_pullCount_stackLearner_le P hf ν a t hΦ
    (fun p ↦ by have := hsum p; have := hg0 K; positivity) ((integrable_const _).add hSi)
      fun p ω hrun ↦ ?_).trans_eq ?_
  · have hE0 : (0 : ℝ) ≤ E k₀ := Nat.cast_nonneg _
    have h1 := (pullCount_le_max_of_forall_add_one (A := IT.action) (c := a) (ω := ω)
      (g := fun _ ↦ Φ p) monotone_const (Nat.zero_le t) fun n _ hn han ↦ ?_).1
    · refine h1.trans (max_le ?_ le_rfl)
      rw [pullCount_zero, Pi.zero_apply, Nat.cast_zero]
      exact add_nonneg (by linarith [hg0 K]) (hsum p)
    have hcount := pullCount_le (A := IT.action) a n ω
    rcases lt_or_ge n (E k₀) with hn0 | hn0
    · have h2 : (pullCount IT.action a n ω : ℝ) ≤ E k₀ := by exact_mod_cast hcount.trans hn0.le
      simp only [Φ]
      linarith [hsum p, hg0 K]
    · obtain ⟨h2, h3, h4⟩ := phaseIndex_spec hE hn0
      have h5 : phaseIndex E n ≤ K := (phaseIndex_spec hE (h3.trans hn.le)).1
      obtain ⟨X', hX', hact⟩ := hrun n
      have h6 := h _ h2 n h3 h4 p X' _ hX' hcount (hact.symm.trans han)
      have h7 : G (phaseIndex E n) p ≤ ∑ k ∈ Ico k₀ (K + 1), G k p :=
        single_le_sum (fun k _ ↦ hG0 k p) (mem_Ico.2 ⟨h2, by omega⟩)
      simp only [Φ]
      linarith [hg h5]
  · simp only [Φ]
    rw [integral_add (integrable_const _) hSi, integral_finsetSum _ fun k _ ↦ hGi k]
    simp

/-! ### The requests of a chain -/

section Requests

variable (box : Algorithm Unit (Fin 2) ℝ) {T : ℕ} (w : ℕ → ℕ → unitInterval) {x y x' y' : ℕ → ℝ}
  {N : Fin 2 → ℕ}

/-- The requests of the first `n T + m` steps of a chain: the samples read by the first `n` duels,
and those of the first `m` rounds of the next one. -/
lemma card_chainArm_add (x y : ℕ → ℝ) (n : ℕ) {m : ℕ} (hm : m ≤ T) (c : Fin 2) :
    #{r ∈ range (n * T + m) | chainArm box T w x y r = c} =
      ![(chainRead box T w x y n).1, (chainRead box T w x y n).2] c +
        pullCount (ArrayModel.action box) c m (w n, duelArray x y (chainRead box T w x y n)) := by
  have h1 : #{r ∈ range (n * T) | chainArm box T w x y r = c} =
      ![(chainRead box T w x y n).1, (chainRead box T w x y n).2] c := by
    have h0 := card_chainArm_eq box T w x y n
    fin_cases c
    · exact h0
    · have h2 := chainRead_fst_add_snd box T w x y n
      have h3 := card_filter_add_card_filter_not (s := range (n * T))
        fun r ↦ chainArm box T w x y r = 0
      have h4 (r : ℕ) : ¬ chainArm box T w x y r = 0 ↔ chainArm box T w x y r = 1 := by omega
      simp only [h4, card_range] at h3
      change #{r ∈ range (n * T) | chainArm box T w x y r = 1} = (chainRead box T w x y n).2
      omega
  rw [card_filter, sum_range_add, ← card_filter, h1, add_right_inj, pullCount_eq_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := (mem_range.1 hi).trans_le hm
  have h1 : (n * T + i) / T = n := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi', add_zero]
  have h2 : (n * T + i) % T = i := Nat.mul_add_mod_of_lt hi'
  simp only [chainArm, h1, h2]

/-- A step of a chain depends only on the samples read by the steps before it. -/
lemma chainArm_congr (hT : 0 < T) (hx : ∀ i < N 0, x i = x' i) (hy : ∀ i < N 1, y i = y' i) {r : ℕ}
    (h : ∀ c, #{i ∈ range r | chainArm box T w x y i = c} ≤ N c) :
    chainArm box T w x' y' r = chainArm box T w x y r := by
  have hr : r / T * T + r % T = r := by rw [mul_comm]; exact Nat.div_add_mod r T
  have hc (c : Fin 2) := card_chainArm_add box w x y (r / T) (Nat.mod_lt r hT).le c
  rw [hr] at hc
  have h0 := (hc 0).symm.trans_le (h 0)
  have h1 := (hc 1).symm.trans_le (h 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hread : chainRead box T w x' y' (r / T) = chainRead box T w x y (r / T) := by
    have h2 : (chainRead box T w x' y' (r / T)).1 = (chainRead box T w x y (r / T)).1 := by
      rw [chainRead_fst, chainRead_fst]
      exact sum_congr rfl fun κ hκ ↦ chainCost_congr box T (fun i hi ↦ hx i (by omega))
        (fun i hi ↦ hy i (by omega)) (mem_range.1 hκ)
    have h3 := chainRead_fst_add_snd box T w x y (r / T)
    have h4 := chainRead_fst_add_snd box T w x' y' (r / T)
    exact Prod.ext h2 (by omega)
  have hh := ArrayModel.hist_congr box (r % T)
    (ω := (w (r / T), duelArray x y (chainRead box T w x y (r / T))))
    (ω' := (w (r / T), duelArray x' y' (chainRead box T w x y (r / T)))) (fun _ _ ↦ rfl)
    fun i a hi ↦ by
      fin_cases a
      · exact hx _ (by simp only [Fin.zero_eta] at hi; omega)
      · exact hy _ (by simp only [Fin.mk_one] at hi; omega)
  simp only [chainArm, hread, ArrayModel.action, hh]

/-- **The first unknown request of a chain.** A learner follows the requests of the first `n` duels
of a chain, computed on the observed stacks `x', y'`. Either it pulls an arm whose count is smaller
than the number of samples that these duels read on the true stacks `x, y`, or it plays `b`, and
then the duels read observed samples only. -/
lemma nextRequest_chainArm (hT : 0 < T) (hx : ∀ i < N 0, x i = x' i) (hy : ∀ i < N 1, y i = y' i)
    (n : ℕ) (b : Fin 2) {a : Fin 2} (ha : nextRequest (chainArm box T w x' y') N (n * T) b = a) :
    N a < ![(chainRead box T w x y n).1, (chainRead box T w x y n).2] a ∨
      (chainRead box T w x y n).1 ≤ N 0 ∧ (chainRead box T w x y n).2 ≤ N 1 ∧ a = b := by
  set A := chainArm box T w x y with hA
  set A' := chainArm box T w x' y'
  have hcard (c : Fin 2) : #{r ∈ range (n * T) | A r = c} =
      ![(chainRead box T w x y n).1, (chainRead box T w x y n).2] c := by
    simpa using card_chainArm_add box w x y n (Nat.zero_le T) c
  -- as long as the requests are known, the two chains agree
  have key (r : ℕ) (hr : ∀ s < r, #{i ∈ range s | A' i = A' s} < N (A' s)) :
      (∀ s < r, A' s = A s) ∧ ∀ c, #{i ∈ range r | A i = c} ≤ N c := by
    induction r with
    | zero => simp
    | succ r ih =>
      obtain ⟨h1, h2⟩ := ih fun s hs ↦ hr s (by omega)
      have h3 : A' r = A r := chainArm_congr box w hT hx hy h2
      have h4 : ∀ s < r + 1, A' s = A s := fun s hs ↦
        (Nat.lt_succ_iff.1 hs).eq_or_lt.elim (fun h ↦ h ▸ h3) (h1 s)
      refine ⟨h4, fun c ↦ ?_⟩
      rw [range_add_one, filter_insert]
      split_ifs with hc
      · have h5 := hr r (Nat.lt_succ_self r)
        rw [filter_congr fun i hi ↦ by rw [h1 i (mem_range.1 hi), h3, hc], h3, hc] at h5
        exact (card_insert_le _ _).trans h5
      · exact h2 c
  by_cases hall : ∀ r < n * T, #{i ∈ range r | A' i = A' r} < N (A' r)
  · right
    rw [nextRequest_of_forall hall] at ha
    have h := (key _ hall).2
    simp only [hcard] at h
    exact ⟨h 0, h 1, ha.symm⟩
  · left
    have hex : ∃ r, r < n * T ∧ N (A' r) ≤ #{i ∈ range r | A' i = A' r} := by
      simpa only [not_forall, not_lt, exists_prop] using hall
    classical
    obtain ⟨hr, hle⟩ := Nat.find_spec hex
    set r := Nat.find hex
    have hlt (s : ℕ) (hs : s < r) : #{i ∈ range s | A' i = A' s} < N (A' s) :=
      not_le.1 fun h ↦ Nat.find_min hex hs ⟨hs.trans hr, h⟩
    obtain ⟨h1, h2⟩ := key r hlt
    have h3 : A' r = A r := chainArm_congr box w hT hx hy h2
    rw [nextRequest_of_isLeast hr hle hlt, h3] at ha
    rw [filter_congr fun i hi ↦ by rw [h1 i (mem_range.1 hi), h3], h3, ha] at hle
    rw [← hcard]
    refine hle.trans_lt (card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _
      (range_subset_range.2 hr.le))).2 ⟨r, ?_, by simp⟩))
    exact mem_filter.2 ⟨mem_range.2 hr, ha⟩

end Requests

end Incognita.P019
