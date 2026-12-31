/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExplorationRun
public import Incognita.P018.MonotonePurchases
public import Incognita.TransferBandits.AnytimePlanTestCommit
import Incognita.P010.Decomposition
import Incognita.P018.BadEventCost
import Incognita.TransferBandits.AnytimePlanTestCommitMeasurable

/-! # P018, `lem:explore`: short explorations and slow targets

The points of [INC-P018, def:apaths] exist, by `lem:paths` in the variables of the suboptimal arms.
So the path of an estimate, chosen by a fixed rule, is nondecreasing, and it is at most `√w_u L_u`.

At each round of an exploration the learner pulls an arm that has fewer than `m_u` pulls. So the
explorations are short, and each one ends before its epoch. This makes the estimate of an epoch the
same in all the later histories, which the paper uses without comment.

## Main statements

* `exists_isEpochPath`, `estimatePath_le`, `epochPath_mono`, `aptTarget_le`: the paths.
* `aptPhase_explore`, `card_aptExploration_le`: the goals are at most `m_u`, and the exploration of
  the epoch `u` takes at most `K m_u` rounds.
* `exists_estimateTime`, `aptEstimate_aptHist_eq`: (E1) ends in its epoch, and the estimate of the
  epoch does not change later.
* `short_explorations` [INC-P018, lem:explore]. -/

@[expose] public section

open MeasureTheory Bandits Incognita.TransferBandits

open Incognita.BatchedBandits (allocationCost firstArgmax firstArgmax_spec)

open scoped ENNReal NNReal Pointwise

namespace Incognita.P018

section Run

variable {α : Type*} (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ)

/-- The numbers of pulls after `t` rounds, read in a later history of the stack model. -/
lemma countAt_stackHist {t n : ℕ} (h : t ≤ n) (k : α) :
    countAt (stackHist f X n) t k = onlineCount k (stackHist f X t) := by
  rw [countAt, P010.take_stackHist, min_eq_left h]

/-- **A step of a run** "pull each arm `k` until `n_k ≥ g k`", completed at the round `n`, ends at a
time `τ ≤ n` that all the histories of at least `τ` rounds give. -/
lemma exists_goalTime {t₀ n : ℕ} {g : α → ℕ} (h0 : t₀ ≤ n)
    (hg : ∀ k, g k ≤ onlineCount k (stackHist f X n)) :
    ∃ τ, t₀ ≤ τ ∧ τ ≤ n ∧ (∀ k, g k ≤ onlineCount k (stackHist f X τ)) ∧
      ∀ n', τ ≤ n' → goalTime (stackHist f X n') t₀ g = τ := by
  set A : Set ℕ := {t | t₀ ≤ t ∧ ∀ k, g k ≤ onlineCount k (stackHist f X t)}
  have hA : sInf A ∈ A := Nat.sInf_mem ⟨n, h0, hg⟩
  refine ⟨sInf A, hA.1, Nat.sInf_le ⟨h0, hg⟩, hA.2, fun n' hn' ↦ ?_⟩
  rw [goalTime_eq_sInf]
  have h1 : sInf A ∈ {t | t₀ ≤ t ∧ ∀ k, g k ≤ countAt (stackHist f X n') t k} :=
    ⟨hA.1, fun k ↦ by rw [countAt_stackHist f X hn']; exact hA.2 k⟩
  refine le_antisymm (Nat.sInf_le h1) (Nat.sInf_le ?_)
  have h2 := Nat.sInf_mem ⟨_, h1⟩
  refine ⟨h2.1, fun k ↦ ?_⟩
  rw [← countAt_stackHist f X ((Nat.sInf_le h1).trans hn')]
  exact h2.2 k

end Run

section Paths

variable {Θ α ι : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [Fintype ι]
  [MeasurableSpace ι] {M : StructuredModel Θ α ι} {S : Schedule α}

/-- The purchases that suffice until the epoch `u'` suffice until an earlier one. -/
lemma sufficientPurchases_anti {n : ι → ℕ} {v u u' : ℕ} (h : u ≤ u') (θ' : Θ) :
    M.sufficientPurchases S n v u' θ' ⊆ M.sufficientPurchases S n v u θ' :=
  fun _ hx s hs ↦ hx s ⟨hs.1, hs.2.trans h⟩

open Classical in
/-- [INC-P018, def:apaths] **The path exists**: `lem:paths` applies to the sets `S_{v,u}(θ')`, in
the coordinates of the suboptimal arms. -/
lemma exists_isEpochPath (hK : 2 ≤ Fintype.card α) {θ' : Θ} (hθ' : θ' ∈ M.uniqueOptimal)
    (n : ι → ℕ) (v : ℕ) : ∃ z, M.IsEpochPath S n v θ' z := by
  set b := bestArm (M.target θ') with hb
  let f : Fin (Fintype.card α - 1) ≃ {k // k ≠ b} := (Fintype.equivFinOfCardEq (by simp)).symm
  have hsum (g : α → ℝ) : ∑ k ∈ Finset.univ.erase b, g k = ∑ i, g (f i) := by
    rw [f.sum_comp fun k ↦ g k]
    exact Finset.sum_subtype _ (by simp) g
  have hcost (x : α → ℝ≥0) : allocationCost x (M.target θ') =
      ∑ i, gap (M.target θ') (f i) * x (f i) := by
    rw [← hsum fun k ↦ gap (M.target θ') k * x k, allocationCost,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ b), hb, gap_bestArm, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  -- the sets in the coordinates of the suboptimal arms
  let D : ℕ → Set (Fin (Fintype.card α - 1) → ℝ) := fun u ↦ {x | 0 ≤ x ∧ ∀ s ∈ Set.Icc v u,
    ∀ ϑ ∈ M.suboptimalAt b,
      M.missingEvidence S n s θ' ϑ ≤ ∑ i, x i * (M.targetKL (f i) θ' ϑ).toReal}
  have hD (x : α → ℝ≥0) (u : ℕ) :
      x ∈ M.sufficientPurchases S n v u θ' ↔ (fun i ↦ (x (f i) : ℝ)) ∈ D u := by
    refine ⟨fun h ↦ ⟨fun i ↦ (x (f i)).coe_nonneg, fun s hs ϑ hϑ ↦ ?_⟩, fun h s hs ϑ hϑ ↦ ?_⟩
    · exact (h s hs ϑ hϑ).trans_eq (hsum fun k ↦ x k * (M.targetKL k θ' ϑ).toReal)
    · exact (h.2 s hs ϑ hϑ).trans_eq (hsum fun k ↦ x k * (M.targetKL k θ' ϑ).toReal).symm
  set J : Set ℕ := {u | v ≤ u ∧ (M.sufficientPurchases S n v u θ').Nonempty} with hJ
  have hcl (u : ℕ) : IsClosed (D u) ∧ Convex ℝ (D u) := by
    simp only [D, Set.ofPred_and, Set.ofPred_forall]
    exact ⟨isClosed_Ici.inter <| isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ isClosed_iInter
      fun ϑ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop),
      (convex_Ici 0).inter <| convex_iInter₂ fun s _ ↦ convex_iInter₂ fun ϑ _ ↦ convex_halfSpace_ge
        ⟨fun x y ↦ by simp [add_mul, Finset.sum_add_distrib],
          fun c x ↦ by simp [mul_assoc, Finset.mul_sum]⟩ _⟩
  have hadd (u : ℕ) : D u + Set.Ici 0 ⊆ D u := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨add_nonneg hx.1 hy, fun s hs ϑ hϑ ↦ (hx.2 s hs ϑ hϑ).trans ?_⟩
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Set.mem_Ici.1 hy i)) ENNReal.toReal_nonneg
  obtain ⟨z, hz, hzm, hzc⟩ := monotone_purchases (d := Fintype.card α - 1) (by omega)
    (δ := fun i ↦ gap (M.target θ') (f i)) (fun i ↦ hθ' _ (f i).property) (I := J)
    ⟨fun u hu u' hu' w hw ↦ ⟨hu.1.trans hw.1, hu'.2.mono (sufficientPurchases_anti hw.2 θ')⟩⟩
    (S := D) (fun u hu ↦ hu.2.elim fun x hx ↦ ⟨_, (hD x u).1 hx⟩)
    (fun u _ ↦ (hcl u).1) (fun u _ ↦ (hcl u).2) (fun u _ x hx ↦ hx.1)
    (fun u _ u' _ h x hx ↦ ⟨hx.1, fun s hs ↦ hx.2 s ⟨hs.1, hs.2.trans h⟩⟩) (fun u _ ↦ hadd u)
  -- back to all the arms
  let Z : ℕ → α → ℝ≥0 := fun u k ↦ if h : k ≠ b then (z u (f.symm ⟨k, h⟩)).toNNReal else 0
  have hZ (u : ℕ) (hu : u ∈ J) (i : Fin (Fintype.card α - 1)) : (Z u (f i) : ℝ) = z u i := by
    simp only [Z, (f i).property, ne_eq, not_false_eq_true, dite_true, Subtype.coe_eta,
      Equiv.symm_apply_apply]
    exact Real.coe_toNNReal _ ((hz u hu).1 i)
  refine ⟨Z, ⟨fun u hu hne ↦ ?_, fun u _ _ ↦ by simp [Z, ← hb], fun u u' hu huu hne k ↦ ?_,
    fun u hu hne ↦ ?_⟩⟩
  · rw [hD, funext (hZ u ⟨hu, hne⟩)]
    exact hz u ⟨hu, hne⟩
  · dsimp only [Z]
    split_ifs with h
    · exact Real.toNNReal_le_toNNReal (hzm ⟨hu, hne.mono (sufficientPurchases_anti huu θ')⟩
        ⟨hu.trans huu, hne⟩ huu _)
    · exact le_rfl
  · rw [hcost]
    simp only [hZ u ⟨hu, hne⟩]
    refine (hzc u ⟨hu, hne⟩).trans (mul_le_mul_right (le_iInf₂ fun x hx ↦ ?_) _)
    rw [hcost]
    refine ENNReal.ofReal_le_ofReal (csInf_le ⟨0, ?_⟩ ⟨_, (hD x u).1 hx, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg gap_nonneg (hy.1 i)

/-- The path of an estimate, or `0`, is at most `√w_u L_u`. -/
lemma estimatePath_le (n : ι → ℕ) (v : ℕ) (o : Option Θ) (u : ℕ) (k : α) :
    (M.estimatePath S n v o u k : ℝ) ≤ √(S.width (S.epochHorizon u)) * S.logEpoch u := by
  have hc : 0 ≤ √(S.width (S.epochHorizon u)) * S.logEpoch u :=
    mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (S.one_le_logEpoch u))
  rcases o with _ | θ'
  · exact hc
  · rw [← Real.coe_toNNReal _ hc, NNReal.coe_le_coe]
    change M.epochPath S n v θ' u k ≤ _
    unfold StructuredModel.epochPath
    dsimp only
    split_ifs
    exacts [min_le_right _ _, le_rfl]

/-- [INC-P018, def:apaths] The path of a parameter of `Θ_1` is nondecreasing. -/
lemma epochPath_mono (hK : 2 ≤ Fintype.card α) (hS : M.IsSlowSchedule S) {θ' : Θ}
    (hθ' : θ' ∈ M.uniqueOptimal) (n : ι → ℕ) {v u u' : ℕ} (hvu : v ≤ u) (huu : u ≤ u') (k : α) :
    M.epochPath S n v θ' u k ≤ M.epochPath S n v θ' u' k := by
  have hc : (√(S.width (S.epochHorizon u)) * S.logEpoch u).toNNReal ≤
      (√(S.width (S.epochHorizon u')) * S.logEpoch u').toNNReal :=
    Real.toNNReal_le_toNNReal <| mul_le_mul (Real.sqrt_le_sqrt (hS.width_mono _ _
      (S.start_le_epochHorizon u) (Real.exp_le_exp.2 (S.logEpoch_mono huu)))) (S.logEpoch_mono huu)
      (zero_le_one.trans (S.one_le_logEpoch u)) (Real.sqrt_nonneg _)
  have hp := Classical.epsilon_spec (exists_isEpochPath (S := S) hK hθ' n v)
  unfold StructuredModel.epochPath
  dsimp only
  split_ifs with h h' h'
  · exact min_le_min (hp.le_of_le u u' hvu huu h' k) hc
  · exact (min_le_right _ _).trans hc
  · exact (h (h'.mono (sufficientPurchases_anti huu θ'))).elim
  · exact hc

omit [Nonempty α] [MeasurableSpace α] in
/-- The numbers `α_u` are in `[0, 1]`. -/
lemma epochStep_mem (u : ℕ) : S.epochStep u ∈ Set.Icc (0 : ℝ) 1 := by
  have hw := S.one_le_width _ (S.start_le_epochHorizon u)
  exact ⟨Real.rpow_nonneg (zero_le_one.trans hw) _,
    Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)⟩

omit [Nonempty α] [MeasurableSpace α] in
lemma epochWeight_nonneg (u v : ℕ) : 0 ≤ S.epochWeight u v :=
  mul_nonneg (epochStep_mem v).1 (Finset.prod_nonneg fun s _ ↦ sub_nonneg.2 (epochStep_mem s).2)

omit [Nonempty α] [MeasurableSpace α] in
/-- `a_{u+1,v} = (1 - α_{u+1}) a_{u,v}` for `v ≤ u`. -/
lemma epochWeight_succ {u v : ℕ} (h : v ≤ u) :
    S.epochWeight (u + 1) v = (1 - S.epochStep (u + 1)) * S.epochWeight u v := by
  rw [Schedule.epochWeight, Schedule.epochWeight, ← Finset.insert_Ioc_right_eq_Ioc_add_one h,
    Finset.prod_insert (by simp)]
  ring

/-- The targets are at most `√w_u L_u`: the weights have a sum of at most `1`. -/
lemma aptTarget_le (n : ι → ℕ) (E : ℕ → Option Θ) (u : ℕ) (k : α) :
    M.aptTarget S n E u k ≤ √(S.width (S.epochHorizon u)) * S.logEpoch u := by
  have hc : 0 ≤ √(S.width (S.epochHorizon u)) * S.logEpoch u :=
    mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (S.one_le_logEpoch u))
  refine (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (estimatePath_le n v (E v) u k)
    (epochWeight_nonneg u v)).trans ?_
  rw [← Finset.sum_mul, S.sum_epochWeight]
  exact mul_le_of_le_one_left hc (sub_le_self _ (Finset.prod_nonneg fun s _ ↦
    sub_nonneg.2 (epochStep_mem s).2))

omit [Nonempty α] [MeasurableSpace α] in
/-- The rounds `⌊e^{L_{u-1}}⌋ ≤ n < ⌊e^{L_u}⌋` are in the epoch `u`. -/
lemma epochOf_eq {n u : ℕ} (hn : n ∈ Set.Ico (S.epochEnd (u - 1)) (S.epochEnd u)) :
    S.epochOf n = u := by
  have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.2 fun h ↦ by subst h; exact (hn.1.trans_lt hn.2).false
  refine (S.epochOf_eq_iff hu).2 ⟨?_, (Nat.le_floor_iff (Real.exp_pos _).le).1 hn.2⟩
  exact (Nat.floor_lt (Real.exp_pos _).le).1 (Nat.lt_succ_of_le hn.1)

omit [Fintype ι] in
/-- The truncation `√w_u L_u` of the paths is at most `m_u`. -/
lemma sqrt_mul_logEpoch_le (hS : M.IsSlowSchedule S) (u : ℕ) :
    √(S.width (S.epochHorizon u)) * S.logEpoch u ≤ S.maxPulls (S.epochHorizon u) := by
  have hw := S.one_le_width _ (S.start_le_epochHorizon u)
  rw [hS.maxPulls_eq (S.start_le_epochHorizon u), S.log_epochHorizon]
  refine le_trans ?_ (Nat.le_ceil _)
  gcongr
  · exact zero_le_one.trans (S.one_le_logEpoch u)
  · exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

/-- In an exploration the goals are at most `m_u`, and one of them is not reached. -/
lemma aptPhase_explore (hS : M.IsSlowSchedule S) {s : Source ι} {n u : ℕ} {h : Fin n → α × ℝ}
    (hu : S.epochOf n = u) {g : α → ℕ} (hp : M.aptPhase S s h = .explore g) :
    (∀ k, g k ≤ S.maxPulls (S.epochHorizon u)) ∧ ∃ k, onlineCount k h < g k := by
  unfold StructuredModel.aptPhase at hp
  simp only [hu] at hp
  split_ifs at hp with h1 h2
  · obtain rfl := APTPhase.explore.inj hp
    exact ⟨fun _ ↦ S.initialPulls_le _ (S.start_le_epochHorizon u), h2⟩
  · split at hp
    · cases hp
    · split_ifs at hp with h3
      obtain rfl := APTPhase.explore.inj hp
      refine ⟨fun k ↦ ?_, h3⟩
      unfold StructuredModel.aptGoal
      split_ifs
      exacts [le_rfl, Nat.ceil_le.2 ((aptTarget_le _ _ u k).trans (sqrt_mul_logEpoch_le hS u))]

/-- After (E1), each arm has at least `n_{0,u}` pulls. -/
lemma initialPulls_le_of_not_explore {s : Source ι} {n u : ℕ} {h : Fin n → α × ℝ}
    (hu : S.epochOf n = u) (hu1 : 1 ≤ u) (hp : ¬∃ g, M.aptPhase S s h = .explore g) (k : α) :
    initialPulls (S.epochHorizon u) ≤ onlineCount k h := by
  by_contra! hk
  refine hp ⟨fun _ ↦ initialPulls (S.epochHorizon u), ?_⟩
  unfold StructuredModel.aptPhase
  simp only [hu]
  rw [ite_eq_right (by omega), ite_eq_left ⟨k, hk⟩]

section Learner

variable (e : Fin (Fintype.card α) ≃ α) (s : Source ι) (X : α → ℕ → ℝ)

/-- [INC-P018, proof of Lemma `lem:explore`] **The exploration of the epoch `u` takes at most
`K m_u` rounds**: each one pulls an arm that has fewer than `m_u` pulls. -/
lemma card_aptExploration_le (hS : M.IsSlowSchedule S) (u : ℕ) :
    (M.aptExploration S e s X u).card ≤ Fintype.card α * S.maxPulls (S.epochHorizon u) := by
  classical
  let a : ℕ → α := fun n ↦ M.aptArm S e s (M.aptHist S e s X n)
  have hmem {n : ℕ} (hn : n ∈ M.aptExploration S e s X u) :
      onlineCount (a n) (M.aptHist S e s X n) < S.maxPulls (S.epochHorizon u) := by
    obtain ⟨hn, g, hg⟩ := Finset.mem_filter.1 hn
    obtain ⟨h1, k, hk⟩ := aptPhase_explore hS (epochOf_eq (by simpa using hn)) hg
    have h2 := firstArgmax_spec e (fun k ↦ (g k : ℝ) - onlineCount k (M.aptHist S e s X n)) k
    have ha : firstArgmax e (fun k ↦ (g k : ℝ) - onlineCount k (M.aptHist S e s X n)) = a n := by
      simp only [a, StructuredModel.aptArm, hg, StructuredModel.aptPlay]
    rw [ha] at h2
    have h3 : (onlineCount k (M.aptHist S e s X n) : ℝ) < g k := by exact_mod_cast hk
    refine lt_of_lt_of_le ?_ (h1 (a n))
    exact_mod_cast (by linarith : (onlineCount (a n) (M.aptHist S e s X n) : ℝ) < g (a n))
  have hlt {n n' : ℕ} (h : n < n') (ha : a n = a n') :
      onlineCount (a n) (M.aptHist S e s X n) < onlineCount (a n') (M.aptHist S e s X n') := by
    rw [← ha]
    refine Nat.lt_of_lt_of_le ?_ (onlineCount_stackHist_mono _ X (a n) h)
    beta_reduce
    rw [Nat.succ_eq_add_one, onlineCount_stackHist_succ]
    split_ifs with h1
    exacts [Nat.lt_succ_self _, (h1 rfl).elim]
  have hinj : Set.InjOn (fun n ↦ (a n, onlineCount (a n) (M.aptHist S e s X n)))
      (M.aptExploration S e s X u) := by
    intro n _ n' _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rcases lt_trichotomy n n' with h3 | h3 | h3
    exacts [absurd h2 (hlt h3 h1).ne, h3, absurd h2 (hlt h3 h1.symm).ne']
  refine (Finset.card_le_card_of_injOn (t := Finset.univ ×ˢ
    Finset.range (S.maxPulls (S.epochHorizon u))) _ (fun n hn ↦ ?_) hinj).trans_eq (by simp)
  simpa using hmem hn

omit [Fintype ι] in
/-- [INC-P018, Lemma `lem:explore`] `K (m_u + 1) ≤ e^{L_u / 2}`, which is less than the
length of the epoch `u`. -/
lemma card_mul_le_exp (hS : M.IsSlowSchedule S) {u : ℕ} (hu : 1 ≤ u) :
    (Fintype.card α * (S.maxPulls (S.epochHorizon u) + 1) : ℝ) ≤ Real.exp (S.logEpoch u / 2) ∧
      Real.exp (S.logEpoch u / 2) < (S.epochEnd u : ℝ) - S.epochEnd (u - 1) := by
  have hT := S.start_le_epochHorizon u
  constructor
  · rw [Real.exp_half]
    refine le_trans ?_ (hS.card_mul_le_sqrt _ hT)
    rw [hS.maxPulls_eq hT]
    gcongr
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hu
    rw [Nat.add_sub_cancel]
    have hT := S.start_le_epochHorizon v
    -- `L_{v+1} ≥ L_v + 1`
    have h1 : S.logEpoch v + 1 ≤ S.logEpoch (v + 1) := by
      have := (one_le_div (zero_lt_one.trans_le (S.one_le_width _ hT))).2 (width_le_log hS hT)
      rw [S.log_epochHorizon] at this
      change _ ≤ S.logEpoch v * (1 + 1 / S.width (S.epochHorizon v))
      rw [mul_add, mul_one, mul_one_div]
      linarith
    have h2 : Real.exp 1 * S.epochHorizon v ≤ Real.exp (S.logEpoch (v + 1)) := by
      rw [Schedule.epochHorizon, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 : (16 : ℝ) ≤ S.epochHorizon v := le_trans (by exact_mod_cast hS.sixteen_le_start) hT
    have h4 : (S.epochEnd v : ℝ) ≤ S.epochHorizon v := Nat.floor_le (Real.exp_pos _).le
    have h5 : Real.exp (S.logEpoch (v + 1)) < S.epochEnd (v + 1) + 1 := Nat.lt_floor_add_one _
    have h6 := mul_le_mul_of_nonneg_right Real.exp_one_gt_d9.le (zero_le_one.trans
      ((by norm_num : (1 : ℝ) ≤ 16).trans h3))
    have hy := Real.exp_pos (S.logEpoch (v + 1) / 2)
    rw [← add_halves (S.logEpoch (v + 1)), Real.exp_add] at h2 h5
    nlinarith

/-- Some round of the epoch `u` is not in its exploration. -/
lemma exists_not_explore (hS : M.IsSlowSchedule S) {u : ℕ} (hu : 1 ≤ u) :
    ∃ n ∈ Set.Ico (S.epochEnd (u - 1)) (S.epochEnd u),
      ¬∃ g, M.aptPhase S s (M.aptHist S e s X n) = .explore g := by
  classical
  by_contra! h
  have h1 : M.aptExploration S e s X u = Finset.Ico (S.epochEnd (u - 1)) (S.epochEnd u) :=
    Finset.filter_eq_self.2 fun n hn ↦ h n (by simpa using hn)
  have h2 := card_aptExploration_le e s X hS u
  rw [h1, Nat.card_Ico] at h2
  obtain ⟨h3, h4⟩ := card_mul_le_exp hS hu
  have h5 : ((S.epochEnd u - S.epochEnd (u - 1) : ℕ) : ℝ) ≤
      Fintype.card α * S.maxPulls (S.epochHorizon u) := by exact_mod_cast h2
  rw [Nat.cast_sub (S.epochEnd_mono (Nat.sub_le u 1))] at h5
  linarith [(Nat.cast_nonneg (Fintype.card α) : (0 : ℝ) ≤ _)]

/-- **(E1) ends in its epoch**, at a time that all the later histories give. -/
lemma exists_estimateTime (hS : M.IsSlowSchedule S) {u : ℕ} (hu : 1 ≤ u) :
    ∃ τ, S.epochEnd (u - 1) ≤ τ ∧ τ ≤ S.epochEnd u ∧
      (∀ k, initialPulls (S.epochHorizon u) ≤ onlineCount k (M.aptHist S e s X τ)) ∧
      ∀ n, τ ≤ n → StructuredModel.estimateTime S (M.aptHist S e s X n) u = τ := by
  obtain ⟨n, hn, hp⟩ := exists_not_explore (M := M) e s X hS hu
  obtain ⟨τ, h1, h2, h3, h4⟩ := exists_goalTime (fun _ h ↦ M.aptArm S e s h) X hn.1
    (initialPulls_le_of_not_explore (epochOf_eq hn) hu hp)
  exact ⟨τ, h1, h2.trans hn.2.le, h3, h4⟩

/-- After (E1), the admissible estimates of the epoch `u` read the stacks at the counts of the end
of (E1). -/
lemma aptEstimates_aptHist {u τ n : ℕ} (hn : τ ≤ n)
    (hτ : StructuredModel.estimateTime S (M.aptHist S e s X n) u = τ) :
    M.aptEstimates S s (observedStack (M.aptHist S e s X n))
        (countAt (M.aptHist S e s X n) (StructuredModel.estimateTime S (M.aptHist S e s X n) u)) u =
      M.aptEstimates S s X (fun k ↦ onlineCount k (M.aptHist S e s X τ)) u := by
  have hc (k : α) : countAt (M.aptHist S e s X n) τ k = onlineCount k (M.aptHist S e s X τ) :=
    countAt_stackHist _ X hn k
  have h (θ' : Θ) (k : α) := cellDist_congr (h := S.level (S.epochHorizon u)) (M.target θ' k)
    (n := min (onlineCount k (M.aptHist S e s X τ)) (S.maxPulls (S.epochHorizon u)))
    (y := observedStack (M.aptHist S e s X n) k) (y' := X k) fun i hi ↦ by
      rw [StructuredModel.aptHist, observedStack_stackHist]
      exact (hi.trans_le (min_le_left _ _)).trans_le (onlineCount_stackHist_mono _ X k hn)
  simp only [StructuredModel.aptEstimates, hτ, hc, h]

/-- **The estimate of an epoch does not change after (E1)**: that of the run is the one that every
history gives from then on. -/
lemma aptEstimate_aptHist_eq {u τ n : ℕ} (hn : τ ≤ n) (hτu : τ ≤ S.epochEnd u)
    (hτ : ∀ n, τ ≤ n → StructuredModel.estimateTime S (M.aptHist S e s X n) u = τ) :
    M.aptEstimate S s (M.aptHist S e s X n) u = M.runEstimate S e s X u := by
  classical
  exact congrArg (fun D : Set Θ ↦ if hD : D.Nonempty then some hD.some else none)
    ((aptEstimates_aptHist e s X hn (hτ n hn)).trans
      (aptEstimates_aptHist e s X hτu (hτ _ hτu)).symm)

omit [Fintype ι] in
/-- An estimate is admissible. -/
lemma mem_aptEstimates_of_eq_some {n u : ℕ} {h : Fin n → α × ℝ} {θ' : Θ}
    (hθ' : M.aptEstimate S s h u = some θ') : θ' ∈ M.aptEstimates S s (observedStack h)
      (countAt h (StructuredModel.estimateTime S h u)) u := by
  unfold StructuredModel.aptEstimate at hθ'
  dsimp only at hθ'
  split_ifs at hθ' with hD
  exact Option.some.inj hθ' ▸ hD.some_mem

/-- The estimates of the past epochs, in a history of at least `⌊e^{L_u}⌋` rounds, or of the
epoch `u` after (E1), are those of the run. -/
lemma aptEstimate_eq_runEstimate (hS : M.IsSlowSchedule S) {n u v : ℕ} (hv : v ∈ Set.Icc 1 u)
    (hn : S.epochEnd (u - 1) ≤ n)
    (hu : ∀ k, initialPulls (S.epochHorizon u) ≤ onlineCount k (M.aptHist S e s X n)) :
    M.aptEstimate S s (M.aptHist S e s X n) v = M.runEstimate S e s X v := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := exists_estimateTime (M := M) e s X hS hv.1
  refine aptEstimate_aptHist_eq e s X ?_ h2 h4
  rcases hv.2.eq_or_lt with rfl | h
  · obtain ⟨τ', h1', h2', h3', h4'⟩ := exists_goalTime (fun _ h ↦ M.aptArm S e s h) X hn hu
    have h5 := h4 _ (le_max_left τ τ')
    have h6 := h4' _ (le_max_right τ τ')
    exact (h5.symm.trans h6).trans_le h2'
  · exact h2.trans ((S.epochEnd_mono (Nat.le_sub_one_of_lt h)).trans hn)

/-- The target of the epoch `u` of a run is the average of the paths of the estimates of the run. -/
lemma runTarget_eq (hS : M.IsSlowSchedule S) (u : ℕ) (k : α) :
    M.runTarget S e s X u k = ∑ v ∈ Finset.Icc 1 u, S.epochWeight u v *
      M.estimatePath S s.1 v (M.runEstimate S e s X v) u k := by
  unfold StructuredModel.runTarget StructuredModel.aptTarget
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨hv1, hvu⟩ := Finset.mem_Icc.1 hv
  obtain ⟨τ, -, h2, -, h4⟩ := exists_estimateTime (M := M) e s X hS hv1
  rw [aptEstimate_aptHist_eq e s X (h2.trans (S.epochEnd_mono hvu)) h2 h4]

end Learner

end Paths

/-- [INC-P018, Lemma `lem:explore`] Consider `Anytime Plan-Test-Commit` with a slow schedule. For
every `u ≥ 1`, the exploration of the epoch `u` takes at most `K (m_u + 1) ≤ e^{L_u / 2}` rounds,
which is less than the length of the epoch. For `u ≥ 2`, coordinatewise,
`z̄_u = (1 - α_u) ∑_{v < u} a_{u-1,v} z_{v,u} + α_u z_{u,u} ≥ (1 - α_u) z̄_{u-1}`. That the
divergences are continuous is not used. -/
@[nolint unusedArguments]
theorem short_explorations {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    {M : StructuredModel Θ α ι} (_hM : M.HasContinuousDivergences) {S : Schedule α}
    (hS : M.IsSlowSchedule S)
    (e : Fin (Fintype.card α) ≃ α) (s : Source ι) (X : α → ℕ → ℝ) :
    (∀ u : ℕ, 1 ≤ u →
      (M.aptExploration S e s X u).card ≤
        Fintype.card α * (S.maxPulls (S.epochHorizon u) + 1) ∧
      (Fintype.card α * (S.maxPulls (S.epochHorizon u) + 1) : ℝ) ≤ Real.exp (S.logEpoch u / 2) ∧
      Real.exp (S.logEpoch u / 2) < (S.epochEnd u : ℝ) - S.epochEnd (u - 1)) ∧
    ∀ u : ℕ, 2 ≤ u → ∀ k,
      M.runTarget S e s X u k =
        (1 - S.epochStep u) * ∑ v ∈ Finset.Icc 1 (u - 1), S.epochWeight (u - 1) v *
            M.estimatePath S s.1 v (M.runEstimate S e s X v) u k +
          S.epochStep u * M.estimatePath S s.1 u (M.runEstimate S e s X u) u k ∧
      (1 - S.epochStep u) * M.runTarget S e s X (u - 1) k ≤ M.runTarget S e s X u k := by
  refine ⟨fun u hu ↦ ⟨(card_aptExploration_le e s X hS u).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _)), card_mul_le_exp hS hu⟩, fun u hu k ↦ ?_⟩
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hu)
  rw [Nat.add_sub_cancel]
  have h1 : M.runTarget S e s X (u + 1) k =
      (1 - S.epochStep (u + 1)) * ∑ v ∈ Finset.Icc 1 u, S.epochWeight u v *
          M.estimatePath S s.1 v (M.runEstimate S e s X v) (u + 1) k +
        S.epochStep (u + 1) *
          M.estimatePath S s.1 (u + 1) (M.runEstimate S e s X (u + 1)) (u + 1) k := by
    rw [runTarget_eq e s X hS, Finset.sum_Icc_succ_top (by omega), Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [epochWeight_succ (Finset.mem_Icc.1 hv).2, mul_assoc]
    · rw [Schedule.epochWeight, Finset.Ioc_self, Finset.prod_empty, mul_one]
  refine ⟨h1, ?_⟩
  have hα := epochStep_mem (S := S) (u + 1)
  rw [h1, runTarget_eq e s X hS]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv ↦
    mul_le_mul_of_nonneg_left ?_ (epochWeight_nonneg u v)) (sub_nonneg.2 hα.2))
    (mul_nonneg hα.1 (NNReal.coe_nonneg _))
  rcases h : M.runEstimate S e s X v with _ | θ'
  · exact le_rfl
  · exact_mod_cast epochPath_mono hK hS (mem_aptEstimates_of_eq_some s h).1 s.1
      (Finset.mem_Icc.1 hv).2 (Nat.le_succ u) k

end Incognita.P018
