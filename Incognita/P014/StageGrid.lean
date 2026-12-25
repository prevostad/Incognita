/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses

/-! # P014: the grids built against a learner

The grids of the proofs of [INC-P014, Theorems `thm:price`(i) and `thm:adapt`(i)-(ii)]: the ends
double, except after the ranks of a set `S`, where `log t_{ℓ+1} ≈ X log t_ℓ`. The paper builds the
grid by stages, from finite sequences of ends; here a stage is a finite set `S` of ranks, and the
limit grid is that of the union of these sets.

* `exists_stepGrid`: the family of these grids; two sets with the same elements below `n` give the
  same ends up to the rank `n`;
* `mem_gridClass_of_doubling`: they are in `𝒢_X`, and in `𝒢_1` when `S` is finite;
* `exists_gridClass_frequently`: the limit grid. For a property `P` that holds at every large rank
  of every grid of `𝒢_1`, there is a grid of `𝒢_X` with infinitely many ranks `ℓ` at which it has
  the ends of a grid of `𝒢_1` with `P` up to the rank `ℓ + r`, but `log t_{ℓ+2} ≥ X^{2-r} log t_ℓ`.
-/

@[expose] public section

open Filter Topology
open Incognita.BatchedBandits

namespace Incognita.P014

/-- For `X ≥ 1`, there are grids `G S`, `S` a set of ranks, whose ends at least double, exactly
double after the ranks `ℓ ∉ S`, and satisfy `X log t_ℓ ≤ log t_{ℓ+1} ≤ log 2 + X log t_ℓ` for
`ℓ ∈ S`: `t_{ℓ+1} = max (2 t_ℓ) ⌈t_ℓ ^ X⌉`. The ends up to the rank `n` depend on `S ∩ [0, n)`. -/
lemma exists_stepGrid (K : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    ∃ G : Set ℕ → Grid K, (∀ S ℓ, 1 ≤ ℓ → 2 * (G S).t ℓ ≤ (G S).t (ℓ + 1)) ∧
      (∀ S ℓ, 1 ≤ ℓ → ℓ ∉ S → (G S).t (ℓ + 1) = 2 * (G S).t ℓ) ∧
      (∀ S ℓ, 1 ≤ ℓ → ℓ ∈ S → X * (G S).logEnd ℓ ≤ (G S).logEnd (ℓ + 1) ∧
        (G S).logEnd (ℓ + 1) ≤ Real.log 2 + X * (G S).logEnd ℓ) ∧
      ∀ S S' n, (∀ j < n, j ∈ S ↔ j ∈ S') → ∀ j ≤ n, (G S).t j = (G S').t j := by
  classical
  obtain ⟨t, ht0, ht1, hS, hS'⟩ : ∃ t : Set ℕ → ℕ → ℕ, (∀ S, t S 0 = 0) ∧
      (∀ S, t S 1 = max 2 K) ∧
      (∀ S ℓ, 1 ≤ ℓ → ℓ ∈ S → t S (ℓ + 1) = max (2 * t S ℓ) ⌈(t S ℓ : ℝ) ^ X⌉₊) ∧
      ∀ S ℓ, 1 ≤ ℓ → ℓ ∉ S → t S (ℓ + 1) = 2 * t S ℓ := by
    refine ⟨fun S n ↦ Nat.rec (motive := fun _ ↦ ℕ) 0 (fun n r ↦ if n = 0 then max 2 K else
      if n ∈ S then max (2 * r) ⌈(r : ℝ) ^ X⌉₊ else 2 * r) n, fun _ ↦ rfl, fun _ ↦ rfl,
      fun S ℓ hℓ h ↦ ?_, fun S ℓ hℓ h ↦ ?_⟩
    · exact (ite_eq_right (by omega)).trans (ite_eq_left h)
    · exact (ite_eq_right (by omega)).trans (ite_eq_right h)
  have hdbl (S : Set ℕ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 2 * t S ℓ ≤ t S (ℓ + 1) := by
    by_cases h : ℓ ∈ S
    · exact (hS S ℓ hℓ h).ge.trans' (le_max_left _ _)
    · exact (hS' S ℓ hℓ h).ge
  have hpos (S : Set ℕ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 1 ≤ t S ℓ := by
    induction ℓ, hℓ using Nat.le_induction with
    | base => rw [ht1]; omega
    | succ ℓ hℓ ih => have := hdbl S ℓ hℓ; omega
  let G : Set ℕ → Grid K := fun S ↦
    { t := t S
      t_zero := ht0 S
      strictMono := strictMono_nat_of_lt_succ fun ℓ ↦ by
        rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
        · change t S 0 < t S 1
          have := hpos S 1 le_rfl
          rw [ht0]
          omega
        · have := hpos S ℓ hℓ
          have := hdbl S ℓ hℓ
          omega
      le_t_one := (ht1 S).ge }
  refine ⟨G, hdbl, hS', fun S ℓ hℓ h ↦ ?_, fun S S' n hn j hj ↦ ?_⟩
  · have h1 : (1 : ℝ) ≤ t S ℓ := by exact_mod_cast hpos S ℓ hℓ
    have h0 : (0 : ℝ) < (t S ℓ : ℝ) ^ X := by positivity
    have h2 : (1 : ℝ) ≤ (t S ℓ : ℝ) ^ X := Real.one_le_rpow h1 (by linarith)
    have hstep : (t S (ℓ + 1) : ℝ) = max (2 * (t S ℓ : ℝ)) ⌈(t S ℓ : ℝ) ^ X⌉₊ := by
      rw [hS S ℓ hℓ h]
      push_cast
      rfl
    change X * Real.log (t S ℓ) ≤ Real.log (t S (ℓ + 1)) ∧
      Real.log (t S (ℓ + 1)) ≤ Real.log 2 + X * Real.log (t S ℓ)
    rw [← Real.log_rpow (by linarith), ← Real.log_mul two_ne_zero h0.ne', hstep]
    refine ⟨Real.log_le_log h0 ((Nat.le_ceil _).trans (le_max_right _ _)),
      Real.log_le_log (lt_max_of_lt_left (by linarith)) (max_le ?_ ?_)⟩
    · linarith [Real.self_le_rpow_of_one_le h1 hX]
    · linarith [Nat.ceil_lt_add_one h0.le]
  · change t S j = t S' j
    induction j with
    | zero => rw [ht0, ht0]
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [ht1, ht1]
      · by_cases h : j ∈ S
        · rw [hS S j hj0 h, hS S' j hj0 ((hn j (by omega)).1 h), ih (by omega)]
        · rw [hS' S j hj0 h, hS' S' j hj0 (fun h' ↦ h ((hn j (by omega)).2 h')), ih (by omega)]

/-- A grid whose ends at least double, with `log t_{ℓ+1} ≤ log 2 + X log t_ℓ` for large `ℓ`, is in
`𝒢_X`. -/
lemma mem_gridClass_of_doubling {K : ℕ} {X : ℝ} {g : Grid K}
    (hdbl : ∀ ℓ, 1 ≤ ℓ → 2 * g.t ℓ ≤ g.t (ℓ + 1))
    (hup : ∀ᶠ ℓ in atTop, g.logEnd (ℓ + 1) ≤ Real.log 2 + X * g.logEnd ℓ) : g ∈ gridClass K X := by
  have hL := g.tendsto_logEnd_atTop
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto (fun ℓ ↦ Real.log 2 / g.logEnd ℓ + X) atTop (𝓝 X) := by
      simpa using (tendsto_const_nhds.div_atTop hL).add_const X
    have h2 : Tendsto (fun ℓ ↦ ((Real.log 2 / g.logEnd (ℓ - 1) + X : ℝ) : EReal)) atTop
        (𝓝 (X : EReal)) :=
      (continuous_coe_real_ereal.tendsto X).comp (h1.comp (tendsto_sub_atTop_nat 1))
    refine (limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)).trans h2.limsup_eq.le
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually hup, eventually_ge_atTop 2] with ℓ h h3
    have hpos : 0 < g.logEnd (ℓ - 1) := g.logEnd_pos (by omega)
    rw [show ℓ - 1 + 1 = ℓ by omega] at h
    rw [EReal.coe_le_coe_iff, g.ratio_of_two_le h3, div_add' _ _ _ hpos.ne']
    exact div_le_div_of_nonneg_right h hpos.le
  · -- `B_ℓ / log t_ℓ ≥ t_ℓ / (2 log t_ℓ)`
    have h1 := ((Real.tendsto_exp_div_pow_atTop 1).comp hL).const_mul_atTop
      (show (0 : ℝ) < 1 / 2 by norm_num)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ by omega)
    have h2 : 2 * (g.t m : ℝ) ≤ g.t (m + 1) := by exact_mod_cast hdbl m (by omega)
    simp only [Function.comp_apply, g.exp_logEnd (show 1 ≤ m + 1 by omega), pow_one,
      Nat.add_sub_cancel, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (g.logEnd_nonneg _)

/-- **The limit grid** of the proofs of [INC-P014, Theorems `thm:price`(i) and `thm:adapt`(i)-(ii)].
Let `X ≥ 1`, `r ≤ 1`, and let `P` hold at every large rank of every grid of `𝒢_1`. There is a grid
`g ∈ 𝒢_X` such that, for infinitely many `ℓ`, `log t_{ℓ+2} ≥ X^{2-r} log t_ℓ` and `g` has the same
ends up to the rank `ℓ + r` as a grid `g' ∈ 𝒢_1` which has `P` at `ℓ` and doubles from `ℓ` on. -/
lemma exists_gridClass_frequently {K : ℕ} {X : ℝ} (hX : 1 ≤ X) {r : ℕ} (hr : r ≤ 1)
    {P : Grid K → ℕ → Prop} (hP : ∀ g ∈ gridClass K 1, ∀ᶠ ℓ in atTop, P g ℓ) :
    ∃ g ∈ gridClass K X, ∃ᶠ ℓ in atTop, X ^ (2 - r) * g.logEnd ℓ ≤ g.logEnd (ℓ + 2) ∧
      ∃ g' ∈ gridClass K 1, P g' ℓ ∧ (∀ j ≤ ℓ + r, g.t j = g'.t j) ∧
        ∀ j, ℓ ≤ j → g'.t (j + 1) = 2 * g'.t j := by
  classical
  obtain ⟨G, hdbl, hout, hin, hagree⟩ := exists_stepGrid K hX
  have hlog (S : Set ℕ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h : ℓ ∉ S) :
      (G S).logEnd (ℓ + 1) = Real.log 2 + (G S).logEnd ℓ := by
    rw [Grid.logEnd, hout S ℓ hℓ h, Nat.cast_mul, Nat.cast_two,
      Real.log_mul two_ne_zero ((G S).t_pos hℓ).ne', Grid.logEnd]
  -- a finite set of ranks gives a grid of `𝒢_1`
  have hfin (S : Finset ℕ) : G S ∈ gridClass K 1 := by
    refine mem_gridClass_of_doubling (hdbl S) ?_
    filter_upwards [eventually_gt_atTop (S.sup id), eventually_ge_atTop 1] with ℓ h1 h2
    rw [hlog S ℓ h2 fun h ↦ absurd (Finset.le_sup (f := id) (Finset.mem_coe.1 h)) (not_le.2 h1),
      one_mul]
  -- one stage: a rank `ℓ`, larger than `n` and than the elements of `S`, at which `P` holds
  have hstage (S : Finset ℕ) (n : ℕ) : ∃ ℓ, n + 1 ≤ ℓ ∧ (∀ j ∈ S, j < ℓ) ∧ P (G S) ℓ := by
    obtain ⟨ℓ, h1, h2, h3⟩ := ((hP _ (hfin S)).and ((eventually_ge_atTop (n + 1)).and
      (eventually_gt_atTop (S.sup id)))).exists
    exact ⟨ℓ, h2, fun j hj ↦ (Finset.le_sup (f := id) hj).trans_lt h3, h1⟩
  choose f hf1 hf2 hfP using hstage
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Finset ℕ,
      ∀ n, A (n + 1) = A n ∪ Finset.Ico (f (A n) n + r) (f (A n) n + 2) :=
    ⟨fun n ↦ Nat.rec (motive := fun _ ↦ Finset ℕ) ∅
      (fun n S ↦ S ∪ Finset.Ico (f S n + r) (f S n + 2)) n, fun _ ↦ rfl⟩
  -- after the stage `n`, no rank below `ℓ_n + 2` is added
  have hlater (n m : ℕ) (hnm : n + 1 ≤ m) : A (n + 1) ⊆ A m ∧
      ∀ j ∈ A m, j < f (A n) n + 2 → j ∈ A (n + 1) := by
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨subset_rfl, fun _ h _ ↦ h⟩
    | succ m hm ih =>
      refine ⟨ih.1.trans (hA m ▸ Finset.subset_union_left), fun j hj hj2 ↦ ?_⟩
      rcases Finset.mem_union.1 (hA m ▸ hj) with h | h
      · exact ih.2 j h hj2
      · have h1 : f (A n) n + 1 ∈ A (n + 1) := by
          rw [hA n]
          exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        have h2 := hf2 (A m) m _ (ih.1 h1)
        have h3 := (Finset.mem_Ico.1 h).1
        omega
  set S : Set ℕ := ⋃ n, (A n : Set ℕ)
  have hSA (n j : ℕ) (hj : j < f (A n) n + 2) : j ∈ S ↔ j ∈ A (n + 1) := by
    refine ⟨fun h ↦ ?_, fun h ↦ Set.mem_iUnion.2 ⟨n + 1, h⟩⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h
    rcases le_total (n + 1) m with h1 | h1
    · exact (hlater n m h1).2 j hm hj
    · have hmono : Monotone A := monotone_nat_of_le_succ fun n ↦ hA n ▸ Finset.subset_union_left
      exact hmono h1 hm
  refine ⟨G S, mem_gridClass_of_doubling (hdbl S) ?_, frequently_atTop.2 fun n ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    by_cases h : ℓ ∈ S
    · exact (hin S ℓ hℓ h).2
    · rw [hlog S ℓ hℓ h]
      nlinarith [(G S).logEnd_nonneg ℓ]
  · set ℓ := f (A n) n
    have hℓ : n + 1 ≤ ℓ := hf1 (A n) n
    have hmem (j : ℕ) (h1 : ℓ + r ≤ j) (h2 : j < ℓ + 2) : j ∈ S := by
      rw [hSA n j h2, hA n]
      exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨h1, h2⟩)
    refine ⟨ℓ, by omega, ?_, G (A n : Set ℕ), hfin _, hfP (A n) n, hagree _ _ _ fun j hj ↦ ?_,
      fun j hj ↦ hout _ j (by omega) fun h ↦ ?_⟩
    · have h1 := (hin S (ℓ + 1) (by omega) (hmem _ (by omega) (by omega))).1
      have hX0 : 0 ≤ X := by linarith
      refine le_trans ?_ h1
      interval_cases r
      · have h2 := (hin S ℓ (by omega) (hmem _ (by omega) (by omega))).1
        rw [show 2 - 0 = 2 from rfl, sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 hX0
      · rw [show 2 - 1 = 1 from rfl, pow_one]
        exact mul_le_mul_of_nonneg_left ((G S).logEnd_monotone (Nat.le_succ ℓ)) hX0
    · rw [hSA n j (by omega), hA n, Finset.mem_union, Finset.mem_Ico, Finset.mem_coe]
      exact ⟨fun h ↦ h.resolve_right (by omega), Or.inl⟩
    · have := hf2 (A n) n j h
      omega

end Incognita.P014
