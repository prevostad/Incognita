/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferAlgorithm

/-! # The exploration rate of KL-UCB-`d`-Transfer

[INC-P002, lem:delta]: the exploration rate `δ_t = log (t ∨ 3) + log log (t ∨ 3)` of
KL-UCB-`d`-Transfer (`explorationRate`) satisfies `∑_{t=1}^{T-1} e^{-δ_t} ≤ 1 + log log T` for
`T ≥ 3`, and at most `e^z` rounds `t ≥ 1` have `δ_t ≤ z`.

## Main statements

* `sum_exp_neg_explorationRate_le`: the sum of `e^{-δ_t}`.
* `card_explorationRate_le`: the number of rounds with `δ_t ≤ z`.

## Implementation notes

The paper compares `e^{-δ_t} = 1/(t log t)` with `∫_{t-1}^t du/(u log u)`; here the comparison
is the telescoping bound `1/(t log t) ≤ log log t - log log (t - 1)` for `t ≥ 4`, from
`log x ≥ 1 - 1/x`.
-/

@[expose] public section

namespace Incognita.TransferBandits

/-- `1 < log 3`. -/
private lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact Real.exp_one_lt_d9.trans (by norm_num)

/-- `e^{-δ_t} = 1 / (m log m)` with `m = t ∨ 3`. -/
lemma exp_neg_explorationRate (t : ℕ) :
    Real.exp (-explorationRate t) =
      1 / (max (t : ℝ) 3 * Real.log (max (t : ℝ) 3)) := by
  have hm : (3 : ℝ) ≤ max (t : ℝ) 3 := le_max_right _ _
  have hlog : 0 < Real.log (max (t : ℝ) 3) :=
    Real.log_pos (by linarith)
  rw [explorationRate, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
    Real.exp_log (by linarith), Real.exp_log hlog, one_div, mul_inv]

/-- The telescoping bound `1/(t log t) ≤ log log t - log log (t - 1)` for `t ≥ 4`. -/
lemma one_div_mul_log_le_log_log_sub {t : ℝ} (ht : 4 ≤ t) :
    1 / (t * Real.log t) ≤ Real.log (Real.log t) - Real.log (Real.log (t - 1)) := by
  have ha : 0 < Real.log (t - 1) := Real.log_pos (by linarith)
  have hab : Real.log (t - 1) < Real.log t := Real.log_lt_log (by linarith) (by linarith)
  have hb : 0 < Real.log t := ha.trans hab
  -- `log t - log (t - 1) ≥ 1/t`
  have h1 : 1 / t ≤ Real.log t - Real.log (t - 1) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := t / (t - 1))
      (div_pos (by linarith) (by linarith))
    rw [Real.log_div (by positivity) (by linarith), inv_div] at h
    have : 1 - (t - 1) / t = 1 / t := by field_simp; ring
    linarith
  -- `log log t - log log (t - 1) ≥ (log t - log (t - 1)) / log t`
  have h2 : (Real.log t - Real.log (t - 1)) / Real.log t ≤
      Real.log (Real.log t) - Real.log (Real.log (t - 1)) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := Real.log t / Real.log (t - 1)) (by positivity)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have : 1 - Real.log (t - 1) / Real.log t = (Real.log t - Real.log (t - 1)) / Real.log t := by
      field_simp
    linarith
  calc 1 / (t * Real.log t) = (1 / t) / Real.log t := by rw [div_div]
    _ ≤ (Real.log t - Real.log (t - 1)) / Real.log t := by gcongr
    _ ≤ _ := h2

/-- The sum of `e^{-δ_t}` over `t = 1, …, T - 1`, for `T ≥ 4`, telescoped from `t = 4`. -/
lemma sum_exp_neg_explorationRate_le_aux (k : ℕ) :
    ∑ t ∈ Finset.Ico 1 (k + 4), Real.exp (-explorationRate t) ≤
      1 / Real.log 3 + Real.log (Real.log ((k : ℝ) + 3)) - Real.log (Real.log 3) := by
  induction k with
  | zero =>
    have h : ∀ t ∈ Finset.Ico 1 4, Real.exp (-explorationRate t) = 1 / (3 * Real.log 3) := by
      intro t ht
      have ht3 : (t : ℝ) ≤ 3 := by
        exact_mod_cast (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 ht).2)
      rw [exp_neg_explorationRate, max_eq_right ht3]
    rw [Finset.sum_congr rfl h, Finset.sum_const]
    simp only [zero_add, Nat.card_Ico, Nat.reduceSub, CharP.cast_eq_zero, nsmul_eq_mul,
      Nat.cast_ofNat]
    have : (0 : ℝ) < Real.log 3 := zero_lt_one.trans one_lt_log_three
    have e : (3 : ℝ) * (1 / (3 * Real.log 3)) = 1 / Real.log 3 := by field_simp
    linarith
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega), exp_neg_explorationRate]
    have hk : (4 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    rw [max_eq_left (by linarith)]
    have h := one_div_mul_log_le_log_log_sub hk
    push_cast at h ⊢
    have e1 : ((k : ℝ) + 4 - 1) = (k : ℝ) + 3 := by ring
    have e2 : ((k : ℝ) + 1 + 3) = (k : ℝ) + 4 := by ring
    rw [e1] at h
    rw [e2]
    linarith

/-- **The exploration rate, sum** [INC-P002, lem:delta]: for `T ≥ 3`,
`∑_{t=1}^{T-1} e^{-δ_t} ≤ 1 + log log T`. -/
lemma sum_exp_neg_explorationRate_le {T : ℕ} (hT : 3 ≤ T) :
    ∑ t ∈ Finset.Ico 1 T, Real.exp (-explorationRate t) ≤ 1 + Real.log (Real.log T) := by
  have hl3 : 1 < Real.log 3 := one_lt_log_three
  have hll3 : 0 ≤ Real.log (Real.log 3) := Real.log_nonneg hl3.le
  rcases hT.eq_or_lt with rfl | hT4
  · -- `T = 3`: two terms equal to `1/(3 log 3)`
    have h : ∀ t ∈ Finset.Ico 1 3, Real.exp (-explorationRate t) = 1 / (3 * Real.log 3) := by
      intro t ht
      have ht3 : (t : ℝ) ≤ 3 := by
        exact_mod_cast (Finset.mem_Ico.1 ht).2.le
      rw [exp_neg_explorationRate, max_eq_right ht3]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : 2 * (1 / (3 * Real.log 3)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    push_cast
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, T = k + 4 := ⟨T - 4, by omega⟩
    have h := sum_exp_neg_explorationRate_le_aux k
    have hinv : 1 / Real.log 3 ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hmono : Real.log (Real.log ((k : ℝ) + 3)) ≤ Real.log (Real.log ((k : ℝ) + 4)) := by
      have h3 : 0 < Real.log ((k : ℝ) + 3) :=
        Real.log_pos (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
      exact Real.log_le_log h3 (Real.log_le_log (by positivity) (by linarith))
    push_cast
    linarith

/-- **The exploration rate, count** [INC-P002, lem:delta]: at most `e^z` rounds `t ≥ 1` have
`δ_t ≤ z` (here among `1, …, N`, for every `N`), since `δ_t ≥ log t`. -/
lemma card_explorationRate_le (z : ℝ) (N : ℕ) :
    (((Finset.Icc 1 N).filter fun t ↦ explorationRate t ≤ z).card : ℝ) ≤ Real.exp z := by
  have hsub : (Finset.Icc 1 N).filter (fun t ↦ explorationRate t ≤ z) ⊆
      Finset.Icc 1 ⌊Real.exp z⌋₊ := by
    intro t ht
    obtain ⟨ht1, htz⟩ := Finset.mem_filter.1 ht
    have h1 : 1 ≤ t := (Finset.mem_Icc.1 ht1).1
    have htpos : (0 : ℝ) < t := by exact_mod_cast h1
    have hm : (3 : ℝ) ≤ max (t : ℝ) 3 := le_max_right _ _
    have hlog : Real.log t ≤ explorationRate t := by
      have hll : 0 ≤ Real.log (Real.log (max (t : ℝ) 3)) :=
        Real.log_nonneg (one_lt_log_three.le.trans (Real.log_le_log (by norm_num) hm))
      have : Real.log t ≤ Real.log (max (t : ℝ) 3) :=
        Real.log_le_log htpos (le_max_left _ _)
      rw [explorationRate]
      linarith
    have hte : (t : ℝ) ≤ Real.exp z := (Real.log_le_iff_le_exp htpos).1 (hlog.trans htz)
    exact Finset.mem_Icc.2 ⟨h1, Nat.le_floor hte⟩
  calc (((Finset.Icc 1 N).filter fun t ↦ explorationRate t ≤ z).card : ℝ)
      ≤ (Finset.Icc 1 ⌊Real.exp z⌋₊).card := by exact_mod_cast Finset.card_le_card hsub
    _ = ⌊Real.exp z⌋₊ := by simp
    _ ≤ Real.exp z := Nat.floor_le (Real.exp_pos z).le

end Incognita.TransferBandits
