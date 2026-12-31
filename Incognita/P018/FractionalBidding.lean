/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

/-! # P018, `lem:bidding`: fractional online bidding

The constraints (B2) are added, and the constraints (B3) with the weights `y_a = γ^{-a}`, `a < d`,
and `y_d = γ^{1-d} / (γ - 1)`. These weights are the differences of `s ↦ γ^{1-s} / (γ - 1)`, cut
after `d`, so the second sum dominates the first by Abel's inequality.

## Main statements

* `div_le_of_bidding`: the bound with any `ι` such that `ι n ≤ γ^n` for every `n ≥ 1`.
* `fractional_bidding` [INC-P018, lem:bidding]. -/

@[expose] public section

open Finset

namespace Incognita.P018

/-- Abel's inequality with tail sums: the numbers `W a - W (a + 1)`, `a < d`, have the tail sums
`W s ≥ 0`, so their sum with nonnegative nondecreasing weights is nonnegative. -/
lemma sum_sub_mul_nonneg_of_monotone {d : ℕ} {W q : ℕ → ℝ} (hW : ∀ s < d, 0 ≤ W s) (hd : W d = 0)
    (hq0 : ∀ a, 0 ≤ q a) (hq : Monotone q) :
    0 ≤ ∑ a ∈ range d, (W a - W (a + 1)) * q a := by
  rw [← sum_range_reflect]
  have h := mul_le_sum_mul_of_le_sum_range (m := (0 : ℝ)) (n := d)
    (f := fun i ↦ W (d - (i + 1)) - W (d - i)) (g := fun i ↦ q (d - 1 - i)) (fun k hk ↦ ?_)
    (fun i ↦ hq0 _) (fun i _ j _ hij ↦ hq (by omega))
  · rw [zero_mul] at h
    refine h.trans_eq (sum_congr rfl fun i hi ↦ ?_)
    have hi' := mem_range.1 hi
    rw [show d - (i + 1) = d - 1 - i by omega, show d - i = d - 1 - i + 1 by omega]
  · rw [sum_range_sub (fun i ↦ W (d - i)) k, Nat.sub_zero, hd, sub_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [hd]
    · exact hW _ (by omega)

/-- [INC-P018, lem:bidding] The bound of online bidding, with any number `ι ≥ 0` such that
`ι n ≤ γ^n` for every `n ≥ 1`. -/
lemma div_le_of_bidding {d : ℕ} (hd : 1 ≤ d) {γ ι : ℝ} (hγ : 1 < γ)
    (hι : ∀ n : ℕ, 1 ≤ n → ι * n ≤ γ ^ n) {β : ℝ}
    {q : Fin d → Fin d → ℝ} (hq : ∀ k a, 0 ≤ q k a) (hB1 : ∀ k, Monotone (q k))
    (hB2 : ∀ a, 1 ≤ ∑ k ∈ Ici a, q k a)
    (hB3 : ∀ a : Fin d, ∑ k : Fin d, γ ^ ((k : ℕ) + 1) * q k a ≤ β * γ ^ ((a : ℕ) + 1))
    (hι0 : 0 ≤ ι) :
    d * ι / ((γ - 1) * d + 1) ≤ β := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  -- the tail sums of the weights, and the weights
  set T : ℕ → ℝ := fun s ↦ if s < d then (γ ^ s)⁻¹ / (γ - 1) else 0 with hT
  have hTd : T d = 0 := by simp [hT]
  have hT0 : ∀ s, 0 ≤ T s := fun s ↦ by
    simp only [hT]; split_ifs <;> positivity
  have hy : ∀ a, 0 ≤ T a - T (a + 1) := fun a ↦ by
    by_cases h : a + 1 < d
    · simp only [hT, h, ite_true, show a < d by omega, sub_nonneg]
      gcongr
      · exact hγ.le
      · omega
    · simpa [hT, h] using hT0 a
  -- one good: its cost, with the weights, is at least its part of the first sum
  have hgood : ∀ k : Fin d, ι / (γ - 1) * ∑ a : Fin d, (if a ≤ k then q k a else 0) ≤
      ∑ a : Fin d, (T a - T (a + 1)) * (γ ^ ((k : ℕ) + 1) * q k a) := by
    intro k
    let c : ℕ → Fin d := fun n ↦ ⟨min n (d - 1), by omega⟩
    have hc : ∀ a : Fin d, c a = a := fun a ↦ Fin.ext (by simp only [c]; omega)
    have h := sum_sub_mul_nonneg_of_monotone (d := d) (q := fun n ↦ q k (c n))
      (W := fun s ↦ γ ^ ((k : ℕ) + 1) * T s - ι / (γ - 1) * ((k + 1 - s : ℕ) : ℝ))
      (fun s hs ↦ ?_) ?_ (fun a ↦ hq k _)
      (fun a b hab ↦ hB1 k (Fin.mk_le_mk.2 (min_le_min_right _ hab)))
    · rw [← Fin.sum_univ_eq_sum_range (fun a ↦ (γ ^ ((k : ℕ) + 1) * T a -
        ι / (γ - 1) * ((k + 1 - a : ℕ) : ℝ) - (γ ^ ((k : ℕ) + 1) * T (a + 1) -
        ι / (γ - 1) * ((k + 1 - (a + 1) : ℕ) : ℝ))) * q k (c a)) d] at h
      rw [← sub_nonneg, mul_sum, ← sum_sub_distrib]
      refine h.trans_eq (sum_congr rfl fun a _ ↦ ?_)
      rw [hc]
      split_ifs with hak
      · have hak' : (a : ℕ) ≤ k := hak
        rw [show (k : ℕ) + 1 - a = (k - a) + 1 by omega,
          show (k : ℕ) + 1 - (a + 1) = k - a by omega]
        push_cast
        ring
      · have hak' : (k : ℕ) < a := not_le.1 hak
        rw [show (k : ℕ) + 1 - a = 0 by omega, show (k : ℕ) + 1 - (a + 1) = 0 by omega]
        ring
    · simp only [hT, hs, ite_true]
      rw [sub_nonneg]
      rcases Nat.lt_or_ge k s with hks | hks
      · rw [show (k : ℕ) + 1 - s = 0 by omega, Nat.cast_zero, mul_zero]
        positivity
      · have hpow : γ ^ ((k : ℕ) + 1) = γ ^ (k + 1 - s : ℕ) * γ ^ s := by
          rw [← pow_add]; congr 1; omega
        calc ι / (γ - 1) * ((k + 1 - s : ℕ) : ℝ) = ι * ((k + 1 - s : ℕ) : ℝ) / (γ - 1) := by ring
          _ ≤ γ ^ (k + 1 - s : ℕ) / (γ - 1) := by gcongr; exact hι _ (by omega)
          _ = γ ^ ((k : ℕ) + 1) * ((γ ^ s)⁻¹ / (γ - 1)) := by rw [hpow]; field_simp
    · simp [hTd, show (k : ℕ) + 1 - d = 0 by omega]
  -- the sum of the weights times the costs `γ^a`
  have hsum : ∑ a : Fin d, (T a - T (a + 1)) * γ ^ ((a : ℕ) + 1) = ((γ - 1) * d + 1) / (γ - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    rw [Fin.sum_univ_eq_sum_range (fun a ↦ (T a - T (a + 1)) * γ ^ (a + 1)) (n + 1),
      sum_range_succ, sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun a ha ↦ ?_]
    · simp only [hT, sum_const, card_range, nsmul_eq_mul, mul_one, lt_add_iff_pos_right,
        Nat.lt_one_iff, ite_true, lt_irrefl, ite_false, sub_zero]
      push_cast
      field_simp
      ring
    · have ha' := mem_range.1 ha
      simp only [hT, show a < n + 1 by omega, show a + 1 < n + 1 by omega, ite_true]
      field_simp
      ring
  have hmain : ι / (γ - 1) * d ≤ β * (((γ - 1) * d + 1) / (γ - 1)) :=
    calc ι / (γ - 1) * d = ι / (γ - 1) * ∑ _a : Fin d, (1 : ℝ) := by simp
      _ ≤ ι / (γ - 1) * ∑ a : Fin d, ∑ k ∈ Ici a, q k a := by
          gcongr with a
          exact hB2 a
      _ = ∑ k : Fin d, ι / (γ - 1) * ∑ a : Fin d, (if a ≤ k then q k a else 0) := by
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun a _ ↦ ?_
          rw [← sum_filter]
          congr 1
          ext k
          simp
      _ ≤ ∑ k : Fin d, ∑ a : Fin d, (T a - T (a + 1)) * (γ ^ ((k : ℕ) + 1) * q k a) :=
          sum_le_sum fun k _ ↦ hgood k
      _ = ∑ a : Fin d, (T a - T (a + 1)) * ∑ k : Fin d, γ ^ ((k : ℕ) + 1) * q k a := by
          rw [sum_comm]
          exact sum_congr rfl fun a _ ↦ (mul_sum _ _ _).symm
      _ ≤ ∑ a : Fin d, (T a - T (a + 1)) * (β * γ ^ ((a : ℕ) + 1)) :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hB3 a) (hy a)
      _ = β * (((γ - 1) * d + 1) / (γ - 1)) := by
          rw [← hsum, mul_sum]
          exact sum_congr rfl fun a _ ↦ by ring
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right hmain hγ1.le
  field_simp at this
  linarith

/-- [INC-P018, Lemma `lem:bidding`] Let `d ≥ 1`, `γ > 1`, `π_a = γ^a` for `a ∈ [d]` and
`ι = min_{n ≥ 1} γ^n / n`. Let `β > 0`, and let `(q_k(a))_{k,a ∈ [d]}` be nonnegative numbers with
(B1) `q_k(a)` is nondecreasing in `a`, for every `k`;
(B2) `∑_{k ≥ a} q_k(a) ≥ 1` for every `a`;
(B3) `∑_k π_k q_k(a) ≤ β π_a` for every `a`. Then `β ≥ d ι / ((γ - 1) d + 1)`. That `β > 0` is not
used. -/
@[nolint unusedArguments]
theorem fractional_bidding {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 1 < γ) {β : ℝ} (_hβ : 0 < β)
    {q : Fin d → Fin d → ℝ} (hq : ∀ k a, 0 ≤ q k a) (hB1 : ∀ k, Monotone (q k))
    (hB2 : ∀ a, 1 ≤ ∑ k ∈ Ici a, q k a)
    (hB3 : ∀ a : Fin d, ∑ k : Fin d, γ ^ ((k : ℕ) + 1) * q k a ≤ β * γ ^ ((a : ℕ) + 1)) :
    d * (⨅ n : ℕ+, γ ^ (n : ℕ) / (n : ℝ)) / ((γ - 1) * d + 1) ≤ β := by
  have h0 : ∀ n : ℕ+, 0 ≤ γ ^ (n : ℕ) / (n : ℝ) := fun n ↦ by positivity
  refine div_le_of_bidding hd hγ (fun n hn ↦ ?_) hq hB1 hB2 hB3 (Real.iInf_nonneg h0)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← le_div_iff₀ hn0]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 h0⟩ (⟨n, hn⟩ : ℕ+)

end Incognita.P018
