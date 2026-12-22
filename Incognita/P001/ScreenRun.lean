/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.CoreRun
public import Incognita.P001.ScreenCost

/-! # P001, `thm:u-upper`, Step 1: a run of Screen-Core on a reward table

The deterministic part of Step 1 of the proof of [INC-P001, Theorem `thm:u-upper`] ("what Stage 1
determines", "what Stage 2 reads"). Screen-Core (`ScreenCore.nextArm`) is run on a reward table `x`:
the `(i + 1)`-th pull of `k` returns `x k i`. No probability appears here.

* `active_congr`, …, `virtualArm_congr`: the quantities of Stage 1 read only the entries `x k i`,
  `i < N`, of the arms `k` still active at the cycle `i`.
* `screenCore_run`: Stage 1 pulls each arm `k` exactly `pulls σp A N x k` times; then the round `s`
  of Stage 2 pulls `c (W s)`, where `W` is the discretization of the core, whose rewards are the
  entries `x (c k) (N + i)` plus the noises.
-/

@[expose] public section

open Finset Learning

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.ScreenCore

section Congr

variable {α : Type*} [Fintype α] {σp A : ℝ} {N : ℕ} {x x' : α → ℕ → ℝ}

lemma active_antitone (σp A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) : Antitone (active σp A N x) :=
  antitone_nat_of_succ_le fun n ↦ active_succ_subset σp A N x n

/-- The active sets `S_n`, `n ≤ m`, read only the entries `x k i`, `i < m`, `k ∈ S_i`. -/
lemma active_congr {m : ℕ} (h : ∀ i < m, ∀ k ∈ active σp A N x i, x' k i = x k i) {n : ℕ}
    (hn : n ≤ m) : active σp A N x' n = active σp A N x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : ∀ k ∈ active σp A N x n, ∑ j ∈ range (n + 1), x' k j = ∑ j ∈ range (n + 1), x k j :=
      fun k hk ↦ sum_congr rfl fun j hj ↦ h j ((mem_range.1 hj).trans_le hn) k
        (active_antitone σp A N x (Nat.lt_succ_iff.1 (mem_range.1 hj)) hk)
    simp only [active, ih (Nat.le_of_succ_le hn)]
    exact filter_congr fun k hk ↦ forall₂_congr fun i hi ↦ by rw [hs i hi, hs k hk]

lemma cycleStart_congr {m : ℕ} (h : ∀ i < m, ∀ k ∈ active σp A N x i, x' k i = x k i) {n : ℕ}
    (hn : n ≤ m + 1) : cycleStart σp A N x' n = cycleStart σp A N x n :=
  sum_congr rfl fun j hj ↦ by
    rw [active_congr h (Nat.lt_succ_iff.1 ((mem_range.1 hj).trans_le hn))]

lemma meanHat_congr (h : ∀ i < N, ∀ k ∈ active σp A N x i, x' k i = x k i) {k : α}
    (hk : k ∈ active σp A N x N) : meanHat N x' k = meanHat N x k := by
  unfold meanHat
  rw [sum_congr rfl fun i hi ↦ h i (mem_range.1 hi) k
    (active_antitone σp A N x (mem_range.1 hi).le hk)]

lemma garble_congr (σbar : ℝ) (h : ∀ i < N, ∀ k ∈ active σp A N x i, x' k i = x k i) {k : α}
    (hk : k ∈ active σp A N x N) : garble σbar N x' k = garble σbar N x k := by
  unfold garble varHat
  rw [meanHat_congr h hk, sum_congr rfl fun i hi ↦ by
    rw [h i (mem_range.1 hi) k (active_antitone σp A N x (mem_range.1 hi).le hk)]]

variable [DecidableEq α] [Nonempty α] (e : α ≃ Fin (Fintype.card α))

omit [Nonempty α] in
lemma pulls_congr (h : ∀ i < N, ∀ k ∈ active σp A N x i, x' k i = x k i) (k : α) :
    pulls σp A N x' k = pulls σp A N x k := by
  unfold pulls
  rw [filter_congr fun n hn ↦ by rw [active_congr h (mem_range.1 hn).le]]

lemma refArm_congr (h : ∀ i < N, ∀ k ∈ active σp A N x i, x' k i = x k i) :
    refArm e σp A N x' = refArm e σp A N x := by
  unfold refArm
  rw [active_congr h le_rfl, filter_congr fun k hk ↦ forall₂_congr fun i hi ↦ by
    rw [meanHat_congr h hi, meanHat_congr h hk]]

lemma virtualArm_congr (h : ∀ i < N, ∀ k ∈ active σp A N x i, x' k i = x k i) (k : α) :
    virtualArm e σp A N x' k = virtualArm e σp A N x k := by
  unfold virtualArm
  rw [active_congr h le_rfl, refArm_congr e h]

end Congr

section Survivors

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (e : α ≃ Fin (Fintype.card α))
  {σp : ℝ}

omit [DecidableEq α] in
/-- Some arm survives each cycle. -/
lemma active_nonempty (hσp : 0 ≤ σp) (A : ℝ) {N n : ℕ} (hn : n ≤ N) (x : α → ℕ → ℝ) :
    (active σp A N x n).Nonempty := by
  classical
  obtain ⟨b, hb, -⟩ := exists_mem_active_ge hσp A N x (fun _ ↦ 0) n hn
  exact ⟨b, hb⟩

omit [DecidableEq α] in
/-- `firstIn e s` is an arm of `s`. -/
lemma firstIn_mem {s : Finset α} (hs : s.Nonempty) : firstIn e s ∈ s := by
  have h : (s.image e).Nonempty := hs.image e
  unfold firstIn
  rw [dite_eq_left h]
  obtain ⟨k, hk, hk'⟩ := mem_image.1 (min'_mem _ h)
  rwa [← hk', Equiv.symm_apply_apply]

/-- The reference arm is a survivor with the largest empirical mean. -/
lemma refArm_spec (hσp : 0 ≤ σp) (A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) :
    refArm e σp A N x ∈ active σp A N x N ∧
      ∀ i ∈ active σp A N x N, meanHat N x i ≤ meanHat N x (refArm e σp A N x) := by
  obtain ⟨b, hb, hmax⟩ := exists_max_image _ (meanHat N x) (active_nonempty hσp A le_rfl x)
  exact mem_filter.1 (firstIn_mem e (s := (active σp A N x N).filter fun k ↦
    ∀ i ∈ active σp A N x N, meanHat N x i ≤ meanHat N x k) ⟨b, mem_filter.2 ⟨hb, hmax⟩⟩)

/-- The virtual arms are survivors. -/
lemma virtualArm_mem (hσp : 0 ≤ σp) (A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) (k : α) :
    virtualArm e σp A N x k ∈ active σp A N x N := by
  unfold virtualArm
  split_ifs with h
  exacts [h, (refArm_spec e hσp A N x).1]

omit [Nonempty α] in
/-- A survivor of Stage 1 is pulled `N` times in it. -/
lemma pulls_of_mem_active {A : ℝ} {N : ℕ} {x : α → ℕ → ℝ} {k : α}
    (hk : k ∈ active σp A N x N) : pulls σp A N x k = N := by
  unfold pulls
  rw [filter_true_of_mem fun n hn ↦ active_antitone σp A N x (mem_range.1 hn).le hk, card_range]

/-- `nthIn e s` enumerates `s`: each arm of `s` once at the offsets `o < |s|`. -/
lemma card_filter_nthIn (s : Finset α) (k : α) :
    ((range s.card).filter fun o ↦ nthIn e s o = k).card = if k ∈ s then 1 else 0 := by
  have hcard : (s.image e).card = s.card := card_image_of_injective s e.injective
  have hmem : ∀ o < s.card, nthIn e s o ∈ s := fun o ho ↦ by
    unfold nthIn
    rw [dite_eq_left ho]
    obtain ⟨j, hj, hj'⟩ := mem_image.1 (orderEmbOfFin_mem (s.image e) hcard ⟨o, ho⟩)
    rwa [← hj', Equiv.symm_apply_apply]
  have hinj : Set.InjOn (nthIn e s) (range s.card) := fun o ho o' ho' h ↦ by
    have ho := mem_range.1 (mem_coe.1 ho)
    have ho' := mem_range.1 (mem_coe.1 ho')
    unfold nthIn at h
    rw [dite_eq_left ho, dite_eq_left ho'] at h
    simpa using ((s.image e).orderEmbOfFin hcard).injective (e.symm.injective h)
  have himg : (range s.card).image (nthIn e s) = s :=
    eq_of_subset_of_card_le (image_subset_iff.2 fun o ho ↦ hmem o (mem_range.1 ho))
      (by rw [card_image_of_injOn hinj, card_range])
  split_ifs with hk
  · rw [← himg] at hk
    obtain ⟨o, ho, rfl⟩ := mem_image.1 hk
    rw [card_eq_one]
    exact ⟨o, ext fun o' ↦ by
      rw [mem_filter, mem_singleton]
      exact ⟨fun h ↦ hinj (mem_coe.2 h.1) (mem_coe.2 ho) h.2, fun h ↦ by
        rw [h]; exact ⟨ho, rfl⟩⟩⟩
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun o ho h ↦ hk (h ▸ hmem o (mem_range.1 ho)))

end Survivors

section Run

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (e : α ≃ Fin (Fintype.card α))
  (π : DiscretePolicy α) {σp : ℝ}

omit [DecidableEq α] [Nonempty α] in
/-- The cycle that contains the round `t`. -/
lemma cycleOf_eq {A : ℝ} {N n t : ℕ} {x : α → ℕ → ℝ} (hn : n < N) (h1 : cycleStart σp A N x n ≤ t)
    (h2 : t < cycleStart σp A N x (n + 1)) : cycleOf σp A N x t = n := by
  have hmono : Monotone (cycleStart σp A N x) := monotone_nat_of_le_succ fun j ↦ by
    simp only [cycleStart, sum_range_succ]; omega
  have h : (range N).filter (fun j ↦ cycleStart σp A N x (j + 1) ≤ t) = range n := by
    ext j
    rw [mem_filter, mem_range, mem_range]
    refine ⟨fun ⟨_, hj⟩ ↦ by_contra fun hc ↦ ?_, fun hj ↦ ⟨hj.trans hn, (hmono hj).trans h1⟩⟩
    have := hmono (show n + 1 ≤ j + 1 by omega)
    omega
  rw [cycleOf, h, card_range]

omit [Fintype α] [Nonempty α] in
/-- The table read from a run on the table `x`: the entries already read. -/
lemma tableOf_run (x : α → ℕ → ℝ) (V : ℕ → α) (t : ℕ) (k : α) (i : ℕ) :
    tableOf t V (fun s ↦ x (V s) (pullCount (fun j (_ : Unit) ↦ V j) (V s) s ())) k i =
      if i < pullCount (fun j (_ : Unit) ↦ V j) k t () then x k i else 0 := by
  induction t with
  | zero => simp [tableOf]
  | succ t ih =>
    rw [tableOf, sum_range_succ, ← tableOf, ih, pullCount_add_one]
    by_cases hk : V t = k
    · subst hk
      simp only [true_and, ite_true]
      rcases lt_trichotomy i (pullCount (fun j (_ : Unit) ↦ V j) (V t) t ()) with h | h | h
      · simp [h, h.ne', h.trans (Nat.lt_succ_self _)]
      · simp [h]
      · simp [h.not_gt, h.ne, show ¬ i < pullCount (fun j (_ : Unit) ↦ V j) (V t) t () + 1 by omega]
    · simp [hk]

omit [Fintype α] [Nonempty α] in
/-- The pulls of `t + s` rounds are those of the first `t` rounds and those of the next `s`. -/
lemma pullCount_add (V : ℕ → α) (k : α) (t s : ℕ) :
    pullCount (fun j (_ : Unit) ↦ V j) k (t + s) () = pullCount (fun j (_ : Unit) ↦ V j) k t () +
      pullCount (fun j (_ : Unit) ↦ V (t + j)) k s () := by
  simp only [pullCount_eq_sum, sum_range_add]

/-- **A run of Screen-Core on a reward table** [INC-P001, proof of `thm:u-upper`, Step 1]. Let the
arms `V` be those of the policy when the `(i + 1)`-th pull of `k` returns `x k i`, and let
`N = ⌊δT/K⌋ ≥ 1`. In Stage 1, which lasts `L = cycleStart σp A N x N` rounds, each arm `k` is pulled
`pulls σp A N x k` times. The round `s` of Stage 2 pulls `c (W s)`, where the virtual arms `W` are
those of the discretization of `π` on the `T - L` remaining rounds; the rewards it reads are the
entries of index `≥ N` of the stacks of the survivors, plus the noises. -/
lemma screenCore_run {σbar δ A : ℝ} (hσp : 0 ≤ σp) {T N : ℕ} (hN : N = ⌊δ * T / Fintype.card α⌋₊)
    (hN0 : N ≠ 0) {u : ℝ} {g : ℕ → ℝ} {x : α → ℕ → ℝ} {V : ℕ → α}
    (hV : ∀ t, V t = nextArm e σbar σp δ A π T u g t V
      fun s ↦ x (V s) (pullCount (fun j (_ : Unit) ↦ V j) (V s) s ())) :
    (∀ k, pullCount (fun j (_ : Unit) ↦ V j) k (cycleStart σp A N x N) () = pulls σp A N x k) ∧
    ∃ W : ℕ → α, (∀ s, V (cycleStart σp A N x N + s) = virtualArm e σp A N x (W s)) ∧
      W = coreArm e π (T - cycleStart σp A N x N) (meanHat N x (refArm e σp A N x)) σbar u
        fun s k ↦ x (virtualArm e σp A N x (W s)) (N + pullCount (fun j (_ : Unit) ↦
          virtualArm e σp A N x (W j)) (virtualArm e σp A N x (W s)) s ()) +
            √(garble σbar N x (virtualArm e σp A N x k)) * g s := by
  set S := active σp A N x with hS
  set b := cycleStart σp A N x with hb
  have hbs : ∀ n, b (n + 1) = b n + (S n).card := fun n ↦ sum_range_succ _ _
  have hmono : ∀ y : α → ℕ → ℝ, Monotone (cycleStart σp A N y) := fun y ↦
    monotone_nat_of_le_succ fun j ↦ by simp only [cycleStart, sum_range_succ]; omega
  -- the entries read before the end of the cycle `n` contain those that decide `S_0, …, S_n`
  have hread : ∀ n, (∀ k, pullCount (fun j (_ : Unit) ↦ V j) k (b n) () =
      ((range n).filter fun j ↦ k ∈ S j).card) → ∀ t, b n ≤ t → ∀ i < n, ∀ k ∈ S i,
        tableOf t V (fun s ↦ x (V s) (pullCount (fun j (_ : Unit) ↦ V j) (V s) s ())) k i =
          x k i := by
    intro n hn t ht i hi k hk
    rw [tableOf_run, ite_eq_left]
    refine lt_of_lt_of_le ?_ (monotone_pullCount k () ht)
    dsimp only
    rw [hn]
    calc i < (range (i + 1)).card := by simp
      _ ≤ _ := card_le_card fun j hj ↦ mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 hj; omega),
          active_antitone σp A N x (Nat.lt_succ_iff.1 (mem_range.1 hj)) hk⟩
  -- the pulls at the end of each cycle
  have hcount : ∀ n ≤ N, ∀ k, pullCount (fun j (_ : Unit) ↦ V j) k (b n) () =
      ((range n).filter fun j ↦ k ∈ S j).card := by
    intro n
    induction n with
    | zero => intro _ k; simp [hb, cycleStart]
    | succ n ih =>
      intro hn k
      have hn' : n < N := hn
      have hcyc : ∀ o < (S n).card, V (b n + o) = nthIn e (S n) o := by
        intro o ho
        have hc := hread n (ih hn'.le) (b n + o) (Nat.le_add_right _ _)
        set X := tableOf (b n + o) V
          (fun s ↦ x (V s) (pullCount (fun j (_ : Unit) ↦ V j) (V s) s ())) with hX
        have h1 : cycleStart σp A N X n = b n := cycleStart_congr hc (Nat.le_succ n)
        have h2 : cycleStart σp A N X (n + 1) = b (n + 1) := cycleStart_congr hc le_rfl
        have h3 : b n + o < cycleStart σp A N X (n + 1) := by rw [h2, hbs]; omega
        have h4 : cycleOf σp A N X (b n + o) = n := cycleOf_eq hn' (by omega) h3
        rw [hV, nextArm, ← hN, ite_eq_right hN0, ← hX, ite_eq_left (h3.trans_le (hmono X hn)),
          stageOneArm, h4, h1, active_congr hc le_rfl, Nat.add_sub_cancel_left]
      rw [hbs, pullCount_add, ih hn'.le, range_add_one, filter_insert]
      have h5 : pullCount (fun j (_ : Unit) ↦ V (b n + j)) k (S n).card () =
          if k ∈ S n then 1 else 0 := by
        rw [← card_filter_nthIn e]
        exact congrArg card (filter_congr fun o ho ↦ by
          simp only [hcyc o (mem_range.1 ho)])
      rw [h5]
      split_ifs with hk
      · rw [card_insert_of_notMem (by simp)]
      · rw [add_zero]
  have hpulls : ∀ k, pullCount (fun j (_ : Unit) ↦ V j) k (b N) () = pulls σp A N x k :=
    fun k ↦ hcount N le_rfl k
  refine ⟨hpulls, ?_⟩
  -- Stage 2
  have hstage : ∀ s, V (b N + s) = virtualArm e σp A N x (coreArm e π (T - b N)
      (meanHat N x (refArm e σp A N x)) σbar u (fun s' k ↦ x (V (b N + s'))
        (pullCount (fun j (_ : Unit) ↦ V j) (V (b N + s')) (b N + s') ()) +
          √(garble σbar N x (virtualArm e σp A N x k)) * g s') s) := by
    intro s
    have hc := hread N (hcount N le_rfl) (b N + s) (Nat.le_add_right _ _)
    set X := tableOf (b N + s) V
      (fun s ↦ x (V s) (pullCount (fun j (_ : Unit) ↦ V j) (V s) s ())) with hX
    have h1 : cycleStart σp A N X N = b N := cycleStart_congr hc (Nat.le_succ N)
    rw [hV, nextArm, ← hN, ite_eq_right hN0, ← hX, h1, ite_eq_right (by omega), stageTwoArm, h1,
      Nat.add_sub_cancel_left, virtualArm_congr e hc, refArm_congr e hc,
      meanHat_congr hc (refArm_spec e hσp A N x).1]
    simp only [virtualArm_congr e hc, garble_congr σbar hc (virtualArm_mem e hσp A N x _)]
  refine ⟨_, hstage, ?_⟩
  set W := coreArm e π (T - b N) (meanHat N x (refArm e σp A N x)) σbar u (fun s' k ↦
    x (V (b N + s')) (pullCount (fun j (_ : Unit) ↦ V j) (V (b N + s')) (b N + s') ()) +
      √(garble σbar N x (virtualArm e σp A N x k)) * g s') with hW
  conv_lhs => rw [hW]
  congr 1
  funext s k
  simp only [pullCount_add, hstage, hpulls, pulls_of_mem_active (virtualArm_mem e hσp A N x _)]

end Run

end Incognita.P001
