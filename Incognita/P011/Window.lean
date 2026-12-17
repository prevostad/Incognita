/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Postponed
public import Incognita.P011.Thinned

/-! # P011, `lem:window`: counts in a window of the postponed learner

[INC-P011, Lemma `lem:window`]: in the window `s ≤ n < T` of a batch (rounds from `0`), the
postponed learner plays the actions `σ n` of the original learner in the order of the list
`Postponed.order` (the rounds with a frequent arm first). Its count `n'_c(t)` of an arm `c` over
`[s, t)` is the count of `c` among the first `t - s` rounds of this list; it equals the original
count `n_c(t)` after the window (i), exceeds it by at most `m̄` for a frequent arm and not at all
for a rare one (ii), is `0` for a rare arm in the first `T - s - m̄` rounds (iii), and the choice of
the scale makes `m̄` small (iv).

The lemma is about the window only: `window_core` proves it for any `σ : ℕ → α`, any window
`s < T` and any `L ≥ 1`; the two frozen statements are its instances for the postponement `Π^y`
(`T = ⌈t̃_k ^ y⌉₊`, `s < T` by Lemma `lem:thinned`(i)) and the full postponement `Π^(∞)`
(`T = t (k + 1)`), with `L = 1 + log s ≥ 1`.

## Main statements

* `Incognita.P011.take_filter_prefix_filter_take`: the first `j` elements of a list that satisfy
  `p` are among its first `k`, when at most `k - j` elements fail `p`.
* `Incognita.P011.map_reorder_range'`, `Incognita.P011.windowCount_arm`: `n'_c(t)` as a count over
  the first `t - s` rounds of `Postponed.order`.
* `Incognita.P011.windowCount_arm_of_le`, `windowCount_arm_le`, `windowCount_arm_eq_zero`: items
  (i), (ii), (iii) (Steps 1–3 of the paper's proof).
* `Incognita.P011.scale_mem`: the scale `r(v)` exists (the pigeonhole argument of Definition
  `def:postponed`).
* `Incognita.P011.rareCount_lt`: `m̄ < K Δ / L ^ (2 r + 2)` (Step 4).
* `Incognita.P011.window`, `Incognita.P011.window_full`: the frozen statements
  `Incognita.Statements.P011.window` and `Incognita.Statements.P011.window_full`.

## Implementation notes

The paper's Steps 2–3 locate the `i`-th round with a frequent (rare) arm; here this is a prefix
relation between lists (`take_filter_prefix_filter_take`), which gives item (ii) for a frequent arm
without the paper's case split `i ≤ M` / `i > M`.
-/

@[expose] public section

namespace Incognita.P011

open Incognita.BatchedBandits Incognita.BatchedBandits.Postponed

section Window

/-- If `q = !p`, the first `j` elements of `l` that satisfy `p` are a prefix of those among the
first `k` elements of `l`, as soon as `j ≤ k - |{x ∈ l : q x}|`. -/
lemma take_filter_prefix_filter_take {β : Type*} (l : List β) {p q : β → Bool}
    (hq : ∀ x, q x = !p x) {j k : ℕ} (h : j ≤ k - (l.filter q).length) :
    (l.filter p).take j <+: (l.take k).filter p := by
  refine List.prefix_of_prefix_length_le (List.take_prefix j _)
    ((List.take_prefix k l).filter p) ?_
  rcases le_or_gt l.length k with hk | hk
  · rw [List.take_of_length_le hk]
    rw [List.length_take]
    exact min_le_right _ _
  · have e1 := List.length_eq_length_filter_add (l := l.take k) p
    have e2 : ((l.take k).filter q).length ≤ (l.filter q).length :=
      ((List.take_sublist k l).filter q).length_le
    have e3 : (l.filter q) = l.filter (fun x ↦ !p x) := List.filter_congr fun x _ ↦ hq x
    have e4 : ((l.take k).filter q) = (l.take k).filter (fun x ↦ !p x) :=
      List.filter_congr fun x _ ↦ hq x
    rw [List.length_take, min_eq_left hk.le] at e1
    rw [e3] at h e2
    rw [e4] at e2
    have := List.length_take_le j (l.filter p)
    omega

variable {α : Type*} [DecidableEq α]

/-- The number of elements of `Finset.Ico s t` that satisfy `q`, as a count over the list of the
rounds `s ≤ n < t`. -/
lemma card_filter_Ico_eq_countP (q : ℕ → Prop) [DecidablePred q] (s t : ℕ) :
    ((Finset.Ico s t).filter q).card = (List.range' s (t - s)).countP (fun n ↦ q n) := by
  rw [List.countP_eq_length_filter]
  rfl

/-- `windowCount` as a count over the list of the rounds `s ≤ n < t`. -/
lemma windowCount_eq_countP (f : ℕ → α) (s t : ℕ) (c : α) :
    windowCount f s t c = (List.range' s (t - s)).countP (fun n ↦ f n = c) :=
  card_filter_Ico_eq_countP _ s t

/-- The count over `[s, t)` is the count over `[s, T)` plus the count over `[T, t)`. -/
lemma windowCount_add (f : ℕ → α) {s T t : ℕ} (h1 : s ≤ T) (h2 : T ≤ t) (c : α) :
    windowCount f s t c = windowCount f s T c + windowCount f T t c := by
  simp only [windowCount_eq_countP]
  rw [show t - s = (T - s) + (t - T) by omega, ← List.range'_append_1, List.countP_append,
    show s + (T - s) = T by omega]

/-- Two action sequences that agree on `[s, t)` have the same counts there. -/
lemma windowCount_congr {f f' : ℕ → α} {s t : ℕ} (h : ∀ n, s ≤ n → n < t → f n = f' n)
    (c : α) : windowCount f s t c = windowCount f' s t c := by
  unfold windowCount
  congr 1
  exact Finset.filter_congr fun n hn ↦ by rw [Finset.mem_Ico] at hn; rw [h n hn.1 hn.2]

variable [Fintype α] (σ : ℕ → α) (s T : ℕ) (L : ℝ)

/-- The reordered window is a permutation of the window. -/
lemma order_perm : (order σ s T L).Perm (List.range' s (T - s)) := by
  unfold order
  simpa using List.filter_append_perm (fun n ↦ decide (σ n ∈ frequent σ s T L))
    (List.range' s (T - s))

lemma length_order : (order σ s T L).length = T - s := by
  simpa using (order_perm σ s T L).length_eq

/-- The rounds `s, …, s + i - 1` of the window go, under `ρ_v`, to the first `i` rounds of the
list `order`. -/
lemma map_reorder_range' {i : ℕ} (hi : s + i ≤ T) :
    (List.range' s i).map (reorder σ s T L) = (order σ s T L).take i := by
  have hlen := length_order σ s T L
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range', List.length_take]
    omega
  · intro j h1 h2
    simp only [List.length_map, List.length_range'] at h1
    simp [reorder, show s ≤ s + j ∧ s + j < T from ⟨by omega, by omega⟩,
      List.getElem?_eq_getElem (show j < (order σ s T L).length by omega)]

/-- For `s ≤ t ≤ T`, `n'_c(t)` counts `c` among the arms of the first `t - s` rounds of the list
`order`. -/
lemma windowCount_arm {t : ℕ} (hst : s ≤ t) (htT : t ≤ T) (c : α) :
    windowCount (arm σ s T L) s t c =
      ((order σ s T L).take (t - s)).countP (fun n ↦ σ n = c) := by
  rw [windowCount_eq_countP, ← map_reorder_range' σ s T L (by omega : s + (t - s) ≤ T),
    List.countP_map]
  rfl

/-- [INC-P011, proof of Lemma `lem:window`, Step 1] After the window, the counts agree. -/
lemma windowCount_arm_of_le {t : ℕ} (hsT : s ≤ T) (hTt : T ≤ t) (c : α) :
    windowCount (arm σ s T L) s t c = windowCount σ s t c := by
  rw [windowCount_add _ hsT hTt, windowCount_add _ hsT hTt,
    windowCount_arm σ s T L hsT le_rfl]
  congr 1
  · rw [List.take_of_length_le (by rw [length_order]), (order_perm σ s T L).countP_eq,
      windowCount_eq_countP]
  · refine windowCount_congr (fun n hn _ ↦ ?_) c
    simp [arm, reorder, show ¬ (s ≤ n ∧ n < T) by omega]

/-- `m̄(v)` is the number of rounds of the window whose arm is rare. -/
lemma rareCount_eq : rareCount σ s T L =
    ((List.range' s (T - s)).filter (fun n ↦ σ n ∉ frequent σ s T L)).length := by
  rw [← List.countP_eq_length_filter, ← card_filter_Ico_eq_countP,
    Finset.card_eq_sum_card_fiberwise (f := σ)
      (t := Finset.univ.filter fun c ↦ c ∉ frequent σ s T L)]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_filter] at hc
    rw [windowCount, Finset.filter_filter]
    congr 1
    exact Finset.filter_congr fun n _ ↦ ⟨fun h ↦ ⟨h ▸ hc.2, h⟩, fun h ↦ h.2⟩
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq, Finset.mem_univ,
      true_and] at hn ⊢
    exact hn.2

/-- [INC-P011, proof of Lemma `lem:window`, Steps 2–3] Item (ii): in the window, a frequent arm is
ahead of its original schedule by at most `m̄`, and a rare arm is behind it. -/
lemma windowCount_arm_le {t : ℕ} (hst : s ≤ t) (htT : t ≤ T) (c : α) :
    windowCount (arm σ s T L) s t c ≤
      windowCount σ s t c + if c ∈ frequent σ s T L then rareCount σ s T L else 0 := by
  set F := frequent σ s T L
  set R := List.range' s (T - s)
  have hR : R.take (t - s) = List.range' s (t - s) :=
    List.take_range'_of_length_ge (by omega)
  rw [windowCount_arm σ s T L hst htT, windowCount_eq_countP, ← hR]
  unfold order
  rw [List.take_append, List.countP_append]
  split_ifs with hc
  · have hB : ((R.filter fun n ↦ σ n ∉ F).take (t - s - (R.filter fun n ↦ σ n ∈ F).length)).countP
        (fun n ↦ σ n = c) = 0 := by
      refine List.countP_eq_zero.2 fun n hn ↦ ?_
      have := List.of_mem_filter (List.mem_of_mem_take hn)
      simp only [decide_eq_true_eq] at this
      simp only [decide_eq_true_eq]
      exact fun h ↦ this (h ▸ hc)
    rw [hB, add_zero, rareCount_eq]
    have hpre := take_filter_prefix_filter_take R (p := fun n ↦ decide (σ n ∈ F))
      (q := fun n ↦ decide (σ n ∉ F)) (fun n ↦ by simp) (j := t - s)
      (k := t - s + (R.filter fun n ↦ σ n ∉ F).length) (by omega)
    calc ((R.filter fun n ↦ σ n ∈ F).take (t - s)).countP (fun n ↦ σ n = c)
        ≤ ((R.take (t - s + (R.filter fun n ↦ σ n ∉ F).length)).filter
            fun n ↦ σ n ∈ F).countP (fun n ↦ σ n = c) := hpre.sublist.countP_le
      _ ≤ (R.take (t - s + (R.filter fun n ↦ σ n ∉ F).length)).countP (fun n ↦ σ n = c) :=
          List.filter_sublist.countP_le
      _ ≤ (R.take (t - s)).countP (fun n ↦ σ n = c) + (R.filter fun n ↦ σ n ∉ F).length := by
          rw [List.take_add, List.countP_append]
          gcongr
          exact List.countP_le_length.trans (List.length_take_le _ _)
  · have hA : ((R.filter fun n ↦ σ n ∈ F).take (t - s)).countP (fun n ↦ σ n = c) = 0 := by
      refine List.countP_eq_zero.2 fun n hn ↦ ?_
      have := List.of_mem_filter (List.mem_of_mem_take hn)
      simp only [decide_eq_true_eq] at this
      simp only [decide_eq_true_eq]
      exact fun h ↦ hc (h ▸ this)
    rw [hA, zero_add, add_zero]
    have hpre := take_filter_prefix_filter_take R (p := fun n ↦ decide (σ n ∉ F))
      (q := fun n ↦ decide (σ n ∈ F)) (fun n ↦ by simp)
      (j := t - s - (R.filter fun n ↦ σ n ∈ F).length) (k := t - s) le_rfl
    exact hpre.sublist.countP_le.trans List.filter_sublist.countP_le

/-- [INC-P011, proof of Lemma `lem:window`, Step 2] Item (iii): a rare arm is not played in the
first `T - s - m̄` rounds of the window. -/
lemma windowCount_arm_eq_zero {t : ℕ} (hst : s ≤ t) (c : α) (hc : c ∉ frequent σ s T L)
    (ht : t + rareCount σ s T L ≤ T) : windowCount (arm σ s T L) s t c = 0 := by
  have hlen := length_order σ s T L
  rw [windowCount_arm σ s T L hst (by omega)]
  rw [rareCount_eq] at ht
  unfold order at hlen ⊢
  rw [List.length_append] at hlen
  set F := frequent σ s T L
  set R := List.range' s (T - s)
  rw [List.take_append, List.countP_append,
    show t - s - (R.filter fun n ↦ σ n ∈ F).length = 0 by omega, List.take_zero,
    List.countP_nil, add_zero]
  refine List.countP_eq_zero.2 fun n hn ↦ ?_
  have := List.of_mem_filter (List.mem_of_mem_take hn)
  simp only [decide_eq_true_eq] at this
  simp only [decide_eq_true_eq]
  exact fun h ↦ hc (h ▸ this)

/-- [INC-P011, Definition `def:postponed`, frequent and rare arms] The scale exists: for `L ≥ 1`
the intervals `[Δ / L ^ (2r + 2), Δ / L ^ (2r))`, `1 ≤ r ≤ K + 1`, are disjoint, and there are `K`
arms (pigeonhole). So `r(v) ∈ {1, …, K + 1}` and no arm count lies in its interval. -/
lemma scale_mem (hL : 1 ≤ L) :
    1 ≤ scale σ s T L ∧ scale σ s T L ≤ Fintype.card α + 1 ∧ ∀ c : α,
      ¬ (((T - s : ℕ) : ℝ) / L ^ (2 * scale σ s T L + 2) ≤ windowCount σ s T c ∧
        (windowCount σ s T c : ℝ) < ((T - s : ℕ) : ℝ) / L ^ (2 * scale σ s T L)) := by
  refine Nat.sInf_mem (s := {r : ℕ | 1 ≤ r ∧ r ≤ Fintype.card α + 1 ∧ ∀ c : α,
    ¬ (((T - s : ℕ) : ℝ) / L ^ (2 * r + 2) ≤ windowCount σ s T c ∧
      (windowCount σ s T c : ℝ) < ((T - s : ℕ) : ℝ) / L ^ (2 * r))}) ?_
  by_contra hne
  have hall : ∀ i : Fin (Fintype.card α + 1), ∃ c : α,
      ((T - s : ℕ) : ℝ) / L ^ (2 * ((i : ℕ) + 1) + 2) ≤ windowCount σ s T c ∧
        (windowCount σ s T c : ℝ) < ((T - s : ℕ) : ℝ) / L ^ (2 * ((i : ℕ) + 1)) := by
    intro i
    by_contra h
    push Not at h
    exact hne ⟨(i : ℕ) + 1, by omega, by omega, fun c hc ↦ (h c hc.1).not_gt hc.2⟩
  choose f hf using hall
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hΔ : (0 : ℝ) ≤ ((T - s : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ i j : Fin (Fintype.card α + 1), (i : ℕ) < j → f i ≠ f j := by
    intro i j hlt heq
    have h1 := (hf i).1
    have h2 := (hf j).2
    rw [heq] at h1
    have : ((T - s : ℕ) : ℝ) / L ^ (2 * ((j : ℕ) + 1)) ≤
        ((T - s : ℕ) : ℝ) / L ^ (2 * ((i : ℕ) + 1) + 2) :=
      div_le_div_of_nonneg_left hΔ (by positivity) (pow_le_pow_right₀ hL (by omega))
    linarith
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h hfij
  · exact key j i h hfij.symm

variable {σ s T L} in
/-- [INC-P011, proof of Lemma `lem:window`, Step 4] Item (iv): with `r = r(v)`,
`m̄ < K Δ / L ^ (2r + 2)`, which is at most `K Δ / L⁴`, and at most `K m_c / L²` for a frequent
arm `c`. -/
lemma rareCount_lt (hL : 1 ≤ L) (hsT : s < T) (hK : 0 < Fintype.card α) :
    (rareCount σ s T L : ℝ) <
      Fintype.card α * ((T - s : ℕ) : ℝ) / L ^ (2 * scale σ s T L + 2) := by
  obtain ⟨-, -, hr⟩ := scale_mem σ s T L hL
  set r := scale σ s T L
  set Δ : ℝ := ((T - s : ℕ) : ℝ)
  have hΔ : 0 < Δ := by simp only [Δ]; exact_mod_cast (show 0 < T - s by omega)
  have hLp : 0 < L ^ (2 * r + 2) := by positivity
  rw [rareCount, Nat.cast_sum]
  set S := Finset.univ.filter fun c ↦ c ∉ frequent σ s T L
  have hrare : ∀ c ∈ S, (windowCount σ s T c : ℝ) < Δ / L ^ (2 * r + 2) := by
    intro c hc
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, frequent, not_le] at hc
    by_contra h
    exact hr c ⟨not_lt.1 h, hc⟩
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty]
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast hK
    positivity
  · calc ∑ c ∈ S, (windowCount σ s T c : ℝ) < ∑ c ∈ S, Δ / L ^ (2 * r + 2) :=
          Finset.sum_lt_sum_of_nonempty hS hrare
      _ = S.card * (Δ / L ^ (2 * r + 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Fintype.card α * (Δ / L ^ (2 * r + 2)) := by
          gcongr
          exact_mod_cast Finset.card_le_univ S
      _ = Fintype.card α * Δ / L ^ (2 * r + 2) := by ring

variable {σ s T L} in
/-- [INC-P011, Lemma `lem:window`] The four items for any actions `σ`, any window `s ≤ n < T`
with `s < T` and any `L ≥ 1`; item (i) holds for every `t ≥ T`. -/
lemma window_core (hL : 1 ≤ L) (hsT : s < T) (hK : 0 < Fintype.card α) (c : α) :
    (∀ t : ℕ, T ≤ t → windowCount (arm σ s T L) s t c = windowCount σ s t c) ∧
    (∀ t : ℕ, s < t → t ≤ T → windowCount (arm σ s T L) s t c ≤
      windowCount σ s t c + if c ∈ frequent σ s T L then rareCount σ s T L else 0) ∧
    (c ∉ frequent σ s T L → ∀ t : ℕ, s < t → t + rareCount σ s T L ≤ T →
      windowCount (arm σ s T L) s t c = 0) ∧
    (((if c ∈ frequent σ s T L then rareCount σ s T L else 0 : ℕ) : ℝ) ≤
      Fintype.card α * (windowCount σ s T c : ℝ) / L ^ 2) ∧
    (rareCount σ s T L : ℝ) < Fintype.card α * ((T - s : ℕ) : ℝ) / L ^ 4 := by
  have hlt := rareCount_lt (σ := σ) hL hsT hK
  have hr1 := (scale_mem σ s T L hL).1
  set r := scale σ s T L
  have hL0 : 0 < L := by linarith
  refine ⟨fun t ht ↦ windowCount_arm_of_le σ s T L hsT.le ht c,
    fun t hst htT ↦ windowCount_arm_le σ s T L hst.le htT c,
    fun hc t hst ht ↦ windowCount_arm_eq_zero σ s T L hst.le c hc ht, ?_, ?_⟩
  · split_ifs with hc
    · have hm : ((T - s : ℕ) : ℝ) / L ^ (2 * r) ≤ windowCount σ s T c := by
        simpa [frequent] using hc
      calc (rareCount σ s T L : ℝ)
          ≤ Fintype.card α * ((T - s : ℕ) : ℝ) / L ^ (2 * r + 2) := hlt.le
        _ = Fintype.card α * (((T - s : ℕ) : ℝ) / L ^ (2 * r)) / L ^ 2 := by
            rw [pow_add]; field_simp
        _ ≤ Fintype.card α * (windowCount σ s T c : ℝ) / L ^ 2 := by gcongr
    · simp only [Nat.cast_zero]
      positivity
  · refine hlt.trans_le (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hL (by omega)))

end Window

/-- [INC-P011, Lemma `lem:window`, the postponement `Π^y`] Counts in a window: the frozen
statement `Incognita.Statements.P011.window`. The hypotheses `MeasurableSingletonClass α` and
`hπ` are the setting of the paper, not used. -/
@[nolint unusedArguments]
theorem window {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {y : ℝ} (hy : 1 < y)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (_hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {k : ℕ} (hk : 1 ≤ k)
    (v : Learning.Hist Unit α ℝ ((g.thin hy).t k)) (c : α) :
    let σ := Incognita.BatchedBandits.batchActions (π (g.thin hy)) (hdet _) v
    let s := (g.thin hy).t k
    let T := ⌈((g.thin hy).t k : ℝ) ^ y⌉₊
    let L := 1 + Real.log ((g.thin hy).t k)
    let a' := Incognita.BatchedBandits.Postponed.arm σ s T L
    let F := Incognita.BatchedBandits.Postponed.frequent σ s T L
    let mbar := Incognita.BatchedBandits.Postponed.rareCount σ s T L
    (∀ t : ℕ, T ≤ t → t ≤ (g.thin hy).t (k + 1) →
      Incognita.BatchedBandits.Postponed.windowCount a' s t c =
        Incognita.BatchedBandits.Postponed.windowCount σ s t c) ∧
    (∀ t : ℕ, s < t → t ≤ T →
      Incognita.BatchedBandits.Postponed.windowCount a' s t c ≤
        Incognita.BatchedBandits.Postponed.windowCount σ s t c + if c ∈ F then mbar else 0) ∧
    (c ∉ F → ∀ t : ℕ, s < t → t + mbar ≤ T →
      Incognita.BatchedBandits.Postponed.windowCount a' s t c = 0) ∧
    (((if c ∈ F then mbar else 0 : ℕ) : ℝ) ≤
      Fintype.card α * (Incognita.BatchedBandits.Postponed.windowCount σ s T c : ℝ) / L ^ 2) ∧
    (mbar : ℝ) < Fintype.card α * ((T - s : ℕ) : ℝ) / L ^ 4 := by
  intro σ s T L a' F mbar
  have hsT : s < T := ((thinned_grid hy g).2 k hk).1
  have hs : (1 : ℝ) ≤ s := by
    have := (g.thin hy).two_le_t_one
    have := (g.thin hy).strictMono.monotone hk
    exact_mod_cast (show 1 ≤ s by omega)
  have hL : 1 ≤ L := by simp only [L]; linarith [Real.log_nonneg hs]
  obtain ⟨h1, h2, h3, h4, h5⟩ := window_core (σ := σ) hL hsT (by omega) c
  exact ⟨fun t ht _ ↦ h1 t ht, h2, h3, h4, h5⟩

/-- [INC-P011, Lemma `lem:window`, the full postponement `Π^(∞)`] Counts in a window that is the
whole batch: the frozen statement `Incognita.Statements.P011.window_full`. The hypotheses
`MeasurableSingletonClass α` and `hπ` are the setting of the paper, not used. -/
@[nolint unusedArguments]
theorem window_full {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (_hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {k : ℕ} (hk : 1 ≤ k)
    (v : Learning.Hist Unit α ℝ (g.t k)) (c : α) :
    let σ := Incognita.BatchedBandits.batchActions (π g) (hdet g) v
    let s := g.t k
    let T := g.t (k + 1)
    let L := 1 + Real.log (g.t k)
    let a' := Incognita.BatchedBandits.Postponed.arm σ s T L
    let F := Incognita.BatchedBandits.Postponed.frequent σ s T L
    let mbar := Incognita.BatchedBandits.Postponed.rareCount σ s T L
    (∀ t : ℕ, T ≤ t → t ≤ g.t (k + 1) →
      Incognita.BatchedBandits.Postponed.windowCount a' s t c =
        Incognita.BatchedBandits.Postponed.windowCount σ s t c) ∧
    (∀ t : ℕ, s < t → t ≤ T →
      Incognita.BatchedBandits.Postponed.windowCount a' s t c ≤
        Incognita.BatchedBandits.Postponed.windowCount σ s t c + if c ∈ F then mbar else 0) ∧
    (c ∉ F → ∀ t : ℕ, s < t → t + mbar ≤ T →
      Incognita.BatchedBandits.Postponed.windowCount a' s t c = 0) ∧
    (((if c ∈ F then mbar else 0 : ℕ) : ℝ) ≤
      Fintype.card α * (Incognita.BatchedBandits.Postponed.windowCount σ s T c : ℝ) / L ^ 2) ∧
    (mbar : ℝ) < Fintype.card α * ((T - s : ℕ) : ℝ) / L ^ 4 := by
  intro σ s T L a' F mbar
  have hsT : s < T := g.strictMono (Nat.lt_succ_self k)
  have hs : (1 : ℝ) ≤ s := by
    have := g.two_le_t_one
    have := g.strictMono.monotone hk
    exact_mod_cast (show 1 ≤ s by omega)
  have hL : 1 ≤ L := by simp only [L]; linarith [Real.log_nonneg hs]
  obtain ⟨h1, h2, h3, h4, h5⟩ := window_core (σ := σ) hL hsT (by omega) c
  exact ⟨fun t ht _ ↦ h1 t ht, h2, h3, h4, h5⟩

end Incognita.P011
