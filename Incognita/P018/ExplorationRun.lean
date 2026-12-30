/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Lower
public import Incognita.TransferBandits.PlanTestCommit
import Incognita.P001.LocalGaussianTendsto
import Incognita.P001.ScreenRun
import Incognita.P013.RoundedHistory
import Incognita.TransferBandits.PlanTestCommitMeasurable

/-! # P018: the exploration of `Plan-Test-Commit`, round by round

The learner recomputes, at each round, the states of its loop from the rewards that it has observed.
On the stacks `X` these states are those of the loop run on `X` (`ptcState`), and at the end of an
iteration the numbers of pulls are the counts of the state. This is the link between the loop of
[INC-P018, alg:ptc] and the regret, which the proofs of [INC-P018, lem:risk and lem:run] use without
comment.

## Main statements

* `ptcPlans_nonempty`: a plan exists as soon as real numbers of pulls suffice (the remark after
  alg:ptc).
* `ptcState_bounds`, `ptcState_counts_mono`: the counts are nondecreasing and at most `m_T`.
* `onlineCount_le_counts`: before the end of the iteration `i`, no arm has more pulls than in the
  state `i`.
* `onlineRegret_ptcHist_le`: if the learner commits to an optimal arm, its regret is at most the
  cost of its exploration. -/

@[expose] public section

open MeasureTheory Learning Bandits Incognita.TransferBandits

open Incognita.BatchedBandits (allocationCost firstArgmax firstArgmax_spec)

open scoped ENNReal NNReal

namespace Incognita.P018

/-! ### The stacks read in a history -/

section Stack

variable {α : Type*} (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ)

/-- One more round of the stack model adds one pull to the arm chosen. -/
lemma onlineCount_stackHist_succ [DecidableEq α] (n : ℕ) (a : α) :
    onlineCount a (stackHist f X (n + 1)) =
      onlineCount a (stackHist f X n) + if f n (stackHist f X n) = a then 1 else 0 := by
  rw [stackHist_succ, P013.onlineCount_snoc]

lemma onlineCount_stackHist_mono (a : α) : Monotone fun n ↦ onlineCount a (stackHist f X n) := by
  classical
  exact monotone_nat_of_le_succ fun n ↦ by rw [onlineCount_stackHist_succ]; omega

/-- The numbers of pulls in the stack model are LML's `pullCount` of the arms chosen. -/
lemma onlineCount_stackHist_eq_pullCount [DecidableEq α] (n : ℕ) (a : α) :
    onlineCount a (stackHist f X n) =
      pullCount (fun j (_ : Unit) ↦ f j (stackHist f X j)) a n () := by
  induction n with
  | zero => simp [onlineCount]
  | succ n ih => rw [onlineCount_stackHist_succ, ih, pullCount_add_one]

/-- In the stack model, the stacks observed are the stacks `X`, as far as they have been read. -/
lemma observedStack_stackHist [Nonempty α] (n : ℕ) (a : α) (i : ℕ)
    (hi : i < onlineCount a (stackHist f X n)) : observedStack (stackHist f X n) a i = X a i := by
  classical
  have h := P001.tableOf_run X (fun j ↦ f j (stackHist f X j)) n a i
  rw [← onlineCount_stackHist_eq_pullCount, ite_eq_left hi] at h
  rw [← h]
  unfold observedStack StochasticBandits.ScreenCore.tableOf
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs := Finset.mem_range.1 hs
  have hcount : pullCount (fun j (_ : Unit) ↦ if hj : j < n then (stackHist f X n ⟨j, hj⟩).1
      else Classical.arbitrary α) a s () =
      pullCount (fun j (_ : Unit) ↦ f j (stackHist f X j)) a s () := by
    refine congrArg Finset.card (Finset.filter_congr fun u hu ↦ ?_)
    have hu := (Finset.mem_range.1 hu).trans hs
    simp only [hu, dite_true, P001.stackHist_apply]
  rw [hcount]
  simp only [hs, dite_true, P001.stackHist_apply]

/-- If the arms have been pulled at most `c` times after `∑ c` rounds, then they have been pulled
`c` times, and at least `c` times later. -/
lemma le_onlineCount_of_sum_le [Fintype α] {c : α → ℕ}
    (h : ∀ a, onlineCount a (stackHist f X (∑ b, c b)) ≤ c a) {n : ℕ} (hn : ∑ b, c b ≤ n) (a : α) :
    c a ≤ onlineCount a (stackHist f X n) := by
  have h1 := (Finset.sum_eq_sum_iff_of_le fun b _ ↦ h b).1
    (P002.sum_onlineCount (stackHist f X (∑ b, c b))) a (Finset.mem_univ a)
  exact h1.symm.trans_le (onlineCount_stackHist_mono f X a hn)

end Stack

variable {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace ι]
  {M : StructuredModel Θ α ι}

/-! ### The plans -/

/-- [INC-P018, the remark after alg:ptc] **A plan exists** as soon as real numbers of pulls suffice:
a real solution, rounded up, costs at most `K` more. -/
lemma ptcPlans_nonempty {γ : Θ → EReal} {g L : ℝ} {m : ℕ} {n : α → ℕ} {θ : Θ} {k : α}
    {q : α → ℝ≥0} (hq : ∀ a, n a ≤ q a ∧ q a ≤ m) (hs : M.IsSufficient γ g L θ k q) :
    (M.ptcPlans γ g L m n θ k).Nonempty := by
  have hceil {q : α → ℝ≥0} (hq : ∀ a, n a ≤ q a ∧ q a ≤ m) (hs : M.IsSufficient γ g L θ k q) :
      (∀ a, n a ≤ ⌈q a⌉₊ ∧ ⌈q a⌉₊ ≤ m) ∧ M.IsSufficient γ g L θ k (fun a ↦ (⌈q a⌉₊ : ℝ≥0)) :=
    ⟨fun a ↦ ⟨by exact_mod_cast (hq a).1.trans (Nat.le_ceil _), Nat.ceil_le.2 (hq a).2⟩,
      hs.mono fun a ↦ Nat.le_ceil _⟩
  have hfin : {p : α → ℕ | (∀ a, n a ≤ p a ∧ p a ≤ m) ∧
      M.IsSufficient γ g L θ k (fun a ↦ (p a : ℝ≥0))}.Finite :=
    (Set.Finite.pi' fun _ ↦ Set.finite_Iic m).subset fun p hp a ↦ (hp.1 a).2
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image _
    (fun p : α → ℕ ↦ allocationCost (fun a ↦ (p a : ℝ≥0)) (M.target θ)) hfin ⟨_, hceil hq hs⟩
  refine ⟨p, hp.1, hp.2, fun q hq hs ↦ (hmin _ (hceil hq hs)).trans ?_⟩
  have hK : (Fintype.card α : ℝ) = ∑ _a : α, 1 := by simp
  simp only [allocationCost]
  rw [hK, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h1 : ((⌈q a⌉₊ : ℝ≥0) : ℝ) ≤ q a + 1 := by
    exact_mod_cast (Nat.ceil_lt_add_one (zero_le (a := q a))).le
  have h2 : gap (M.target θ) a ≤ 1 := by
    simpa using gap_le_of_mem_Icc (a := a) (mean_mem_Icc (M.target_mem θ))
  nlinarith [gap_nonneg (ν := M.target θ) (a := a)]

/-! ### The states of the loop -/

variable [Nonempty Θ] [Nonempty α] (e : Fin (Fintype.card α) ≃ α) (S : Schedule α) (g : ℝ) (T : ℕ)
  (γ : Θ → EReal) (X : α → ℕ → ℝ)

lemma ptcState_zero : M.ptcState e S g T γ X 0 =
    { counts := fun _ ↦ initialPulls T, margin := 0, plan := none, phase := .explore } := rfl

lemma ptcState_succ (i : ℕ) :
    M.ptcState e S g T γ X (i + 1) = M.ptcStep e S g T γ X (M.ptcState e S g T γ X i) :=
  Function.iterate_succ_apply' ..

/-- One iteration: the counts do not decrease, they do not change when the exploration ends, and
they stay below the plan, which stays below `m_T`. -/
lemma ptcStep_bounds {s : PTCState α} (hs : ∀ a, s.counts a ≤ S.maxPulls T)
    (hp : ∀ k p, s.plan = some (k, p) → ∀ a, s.counts a ≤ p a ∧ p a ≤ S.maxPulls T) :
    (∀ a, s.counts a ≤ (M.ptcStep e S g T γ X s).counts a) ∧
      ((M.ptcStep e S g T γ X s).phase ≠ .explore →
        (M.ptcStep e S g T γ X s).counts = s.counts) ∧
      (∀ a, (M.ptcStep e S g T γ X s).counts a ≤ S.maxPulls T) ∧
      ∀ k p, (M.ptcStep e S g T γ X s).plan = some (k, p) →
        ∀ a, (M.ptcStep e S g T γ X s).counts a ≤ p a ∧ p a ≤ S.maxPulls T := by
  have hreplan (θ : Θ) (k : α) : (∀ a, s.counts a ≤ (M.ptcReplan S g T γ θ k s).counts a) ∧
      ((M.ptcReplan S g T γ θ k s).phase ≠ .explore →
        (M.ptcReplan S g T γ θ k s).counts = s.counts) ∧
      (∀ a, (M.ptcReplan S g T γ θ k s).counts a ≤ S.maxPulls T) ∧
      ∀ k' p, (M.ptcReplan S g T γ θ k s).plan = some (k', p) →
        ∀ a, (M.ptcReplan S g T γ θ k s).counts a ≤ p a ∧ p a ≤ S.maxPulls T := by
    unfold StructuredModel.ptcReplan
    dsimp only
    split_ifs with h
    · obtain ⟨q, hq, hq'⟩ := h
      have h1 := (Classical.epsilon_spec (ptcPlans_nonempty hq hq')).1
      refine ⟨fun a ↦ le_min (h1 a).1 (by omega), fun h ↦ (h rfl).elim,
        fun a ↦ (min_le_left _ _).trans (h1 a).2, fun k' p hkp a ↦ ?_⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hkp)
      exact ⟨min_le_left _ _, (h1 a).2⟩
    · exact ⟨fun a ↦ le_rfl, fun _ ↦ rfl, hs, hp⟩
  unfold StructuredModel.ptcStep
  split
  swap
  · exact ⟨fun a ↦ le_rfl, fun _ ↦ rfl, hs, hp⟩
  unfold StructuredModel.ptcDecide
  dsimp only
  split_ifs with h
  · exact ⟨fun a ↦ le_rfl, fun _ ↦ rfl, hs, hp⟩
  split
  · rename_i hphase _ k' p hplan
    split_ifs with h'
    · have h1 := hp k' p hplan
      refine ⟨fun a ↦ le_min (h1 a).1 (by omega), fun h ↦ (h hphase).elim,
        fun a ↦ (min_le_left _ _).trans (h1 a).2, fun k'' p' hkp a ↦ ?_⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hplan.symm.trans hkp))
      exact ⟨min_le_left _ _, (h1 a).2⟩
    · exact hreplan _ _
  · exact hreplan _ _

variable {S T}

/-- The counts of the states are at most the plan, which is at most `m_T`. -/
lemma ptcState_bounds (hT : S.start ≤ T) (i : ℕ) :
    (∀ a, (M.ptcState e S g T γ X i).counts a ≤ S.maxPulls T) ∧
      ∀ k p, (M.ptcState e S g T γ X i).plan = some (k, p) →
        ∀ a, (M.ptcState e S g T γ X i).counts a ≤ p a ∧ p a ≤ S.maxPulls T := by
  induction i with
  | zero => exact ⟨fun _ ↦ S.initialPulls_le T (by exact_mod_cast hT), fun k p h ↦ by cases h⟩
  | succ i ih =>
    rw [ptcState_succ]
    exact (ptcStep_bounds e S g T γ X ih.1 ih.2).2.2

lemma ptcState_counts_mono (hT : S.start ≤ T) (a : α) :
    Monotone fun i ↦ (M.ptcState e S g T γ X i).counts a := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [ptcState_succ]
  exact (ptcStep_bounds e S g T γ X (ptcState_bounds e g γ X hT i).1
    (ptcState_bounds e g γ X hT i).2).1 a

/-! ### The learner plays the loop -/

variable {H : (n : ℕ) → Fin n → α × ℝ}

/-- If the counts of the states before `i` have been pulled at the round `n`, the learner computes
the states of the loop up to `i`. -/
lemma ptcState_observedStack (hH : ∀ n, H n = stackHist (fun _ h ↦ M.ptcArm e S g T γ h) X n)
    {n i : ℕ} (h : ∀ j < i, ∀ a, (M.ptcState e S g T γ X j).counts a ≤ onlineCount a (H n)) :
    M.ptcState e S g T γ (observedStack (H n)) i = M.ptcState e S g T γ X i := by
  induction i with
  | zero => rw [ptcState_zero, ptcState_zero]
  | succ i ih =>
    rw [ptcState_succ, ptcState_succ, ih fun j hj ↦ h j (hj.trans i.lt_succ_self)]
    refine M.ptcStep_congr e S g T γ _ fun a l hl ↦ ?_
    have hl' := hl.trans_le (h i i.lt_succ_self a)
    rw [hH] at hl' ⊢
    rw [observedStack_stackHist _ _ _ _ _ hl']

/-- The arm pulled when the iteration `i` is the first one that ends the exploration or whose pulls
are not all made. -/
lemma ptcArm_eq_ptcPlay (hT : S.start ≤ T)
    (hH : ∀ n, H n = stackHist (fun _ h ↦ M.ptcArm e S g T γ h) X n) {n i : ℕ}
    (h : ∀ j < i, (M.ptcState e S g T γ X j).phase = .explore ∧
      ∀ a, (M.ptcState e S g T γ X j).counts a ≤ onlineCount a (H n))
    (hi : (M.ptcState e S g T γ X i).phase ≠ .explore ∨
      ∃ a, onlineCount a (H n) < (M.ptcState e S g T γ X i).counts a) :
    M.ptcArm e S g T γ (H n) = StructuredModel.ptcPlay e (M.ptcState e S g T γ X i) (H n) := by
  classical
  have hst : ∀ j ≤ i, M.ptcState e S g T γ (observedStack (H n)) j = M.ptcState e S g T γ X j :=
    fun j hj ↦ ptcState_observedStack e g γ X hH fun l hl ↦ (h l (hl.trans_le hj)).2
  have hex : ∃ j, (M.ptcState e S g T γ (observedStack (H n)) j).phase ≠ .explore ∨
      ∃ a, onlineCount a (H n) < (M.ptcState e S g T γ (observedStack (H n)) j).counts a :=
    ⟨i, by rwa [hst i le_rfl]⟩
  have hfind : Nat.find hex = i := by
    refine (Nat.find_eq_iff hex).2 ⟨by rwa [hst i le_rfl], fun j hj ↦ ?_⟩
    rw [hst j hj.le]
    push Not
    exact h j hj
  unfold StructuredModel.ptcArm
  rw [ite_eq_right (not_lt.2 hT), dite_eq_left hex]
  convert rfl using 2
  rw [← hst i le_rfl, ← hfind]

/-- **Before the end of the pulls of the iteration `i`**, no arm has more pulls than in the state
`i`. -/
lemma onlineCount_le_counts (hT : S.start ≤ T)
    (hH : ∀ n, H n = stackHist (fun _ h ↦ M.ptcArm e S g T γ h) X n) {n i : ℕ}
    (hi : ∀ j < i, (M.ptcState e S g T γ X j).phase = .explore)
    (hn : n ≤ ∑ a, (M.ptcState e S g T γ X i).counts a) (a : α) :
    onlineCount a (H n) ≤ (M.ptcState e S g T γ X i).counts a := by
  classical
  induction n using Nat.strong_induction_on generalizing i a with
  | _ n ih =>
  rcases n with _ | n
  · simp [onlineCount]
  -- the first iteration whose pulls are not all made
  have hex : ∃ j, n < ∑ a, (M.ptcState e S g T γ X j).counts a := ⟨i, hn⟩
  set j := Nat.find hex with hj
  have hjn : n < ∑ a, (M.ptcState e S g T γ X j).counts a := Nat.find_spec hex
  have hji : j ≤ i := Nat.find_min' hex hn
  have hlt : ∀ l < j, ∑ a, (M.ptcState e S g T γ X l).counts a ≤ n := fun l hl ↦
    not_lt.1 (Nat.find_min hex hl)
  have hle : ∀ l < j, ∀ a, (M.ptcState e S g T γ X l).counts a ≤ onlineCount a (H n) :=
    fun l hl a ↦ by
      rw [hH]
      refine le_onlineCount_of_sum_le _ X (fun b ↦ ?_) (hlt l hl) a
      rw [← hH]
      exact ih _ (Nat.lt_succ_of_le (hlt l hl)) (fun l' hl' ↦ hi l' (hl'.trans (hl.trans_le hji)))
        le_rfl b
  have hcj := ih n n.lt_succ_self (fun l hl ↦ hi l (hl.trans_le hji)) hjn.le
  have hsome : ∃ b, onlineCount b (H n) < (M.ptcState e S g T γ X j).counts b := by
    by_contra! hcon
    have := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hcon b
    rw [P002.sum_onlineCount] at this
    omega
  -- its state is still an exploration, since the end of the exploration makes no pull
  have hphase : (M.ptcState e S g T γ X j).phase = .explore := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, ptcState_zero]
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt h0
    rw [zero_add] at hl
    by_contra hcon
    have hb := ptcState_bounds (M := M) e g γ X hT l
    rw [hl, ptcState_succ] at hcon hjn
    rw [(ptcStep_bounds e S g T γ X hb.1 hb.2).2.1 hcon] at hjn
    exact absurd (hlt l (by omega)) (by omega)
  have harm := ptcArm_eq_ptcPlay e g γ X hT hH
    (fun l hl ↦ ⟨hi l (hl.trans_le hji), hle l hl⟩) (.inr hsome)
  refine le_trans ?_ (ptcState_counts_mono e g γ X hT a hji)
  rw [hH, onlineCount_stackHist_succ, ← hH, harm]
  split_ifs with ha
  swap
  · exact hcj a
  obtain ⟨b, hb⟩ := hsome
  have h1 := firstArgmax_spec e
    (fun k ↦ ((M.ptcState e S g T γ X j).counts k : ℝ) - onlineCount k (H n)) b
  simp only [StructuredModel.ptcPlay, hphase] at ha
  rw [ha] at h1
  have h2 : (onlineCount b (H n) : ℝ) < (M.ptcState e S g T γ X j).counts b := by exact_mod_cast hb
  have h3 : (onlineCount a (H n) : ℝ) < (M.ptcState e S g T γ X j).counts a := by linarith
  exact_mod_cast h3

/-- **After the exploration**, in the first state `i` that ends it, the learner plays the arm of
`ptcPlay` in this state. -/
lemma ptcArm_after_exploration (hT : S.start ≤ T)
    (hH : ∀ n, H n = stackHist (fun _ h ↦ M.ptcArm e S g T γ h) X n) {n i : ℕ}
    (hi : ∀ j < i, (M.ptcState e S g T γ X j).phase = .explore)
    (hend : (M.ptcState e S g T γ X i).phase ≠ .explore)
    (hn : ∑ a, (M.ptcState e S g T γ X i).counts a ≤ n) :
    M.ptcArm e S g T γ (H n) = StructuredModel.ptcPlay e (M.ptcState e S g T γ X i) (H n) := by
  refine ptcArm_eq_ptcPlay e g γ X hT hH (fun j hj ↦ ⟨hi j hj, fun a ↦ ?_⟩) (.inl hend)
  rw [hH]
  refine le_onlineCount_of_sum_le _ X (fun b ↦ ?_) (le_trans (Finset.sum_le_sum fun b _ ↦
    ptcState_counts_mono e g γ X hT b hj.le) hn) a
  rw [← hH]
  exact onlineCount_le_counts e g γ X hT hH (fun l hl ↦ hi l (hl.trans hj)) le_rfl b

/-- **The regret of a run that commits to an optimal arm** is at most the cost of its
exploration. -/
lemma onlineRegret_ptcHist_le (hT : S.start ≤ T) {i : ℕ} {k : α}
    (hi : ∀ j < i, (M.ptcState e S g T γ X j).phase = .explore)
    (hk : (M.ptcState e S g T γ X i).phase = .commit k) {θ : Θ} (hθ : gap (M.target θ) k = 0) :
    onlineRegret (M.target θ) (M.ptcHist e S g T γ X) ≤
      ∑ a, gap (M.target θ) a * (M.ptcState e S g T γ X i).counts a := by
  classical
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rcases eq_or_ne a k with rfl | ha
  · simp [hθ]
  refine mul_le_mul_of_nonneg_left ?_ gap_nonneg
  set H : (n : ℕ) → Fin n → α × ℝ := stackHist (fun _ h ↦ M.ptcArm e S g T γ h) X with hH
  suffices h : ∀ n, onlineCount a (H n) ≤ (M.ptcState e S g T γ X i).counts a by
    exact_mod_cast h T
  intro n
  rcases le_total n (∑ a, (M.ptcState e S g T γ X i).counts a) with hn | hn
  · exact onlineCount_le_counts e g γ X hT (fun _ ↦ rfl) hi hn a
  induction n, hn using Nat.le_induction with
  | base => exact onlineCount_le_counts e g γ X hT (fun _ ↦ rfl) hi le_rfl a
  | succ n hn ih =>
    rw [hH, onlineCount_stackHist_succ, ← hH, ptcArm_after_exploration e g γ X hT (fun _ ↦ rfl) hi
      (by rw [hk]; exact fun h ↦ by cases h) hn, ite_eq_right, add_zero]
    · exact ih
    · simp only [StructuredModel.ptcPlay, hk]
      exact ha.symm

end Incognita.P018
