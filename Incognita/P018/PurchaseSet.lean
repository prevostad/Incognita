/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PurchasePrice
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # P018, `lem:goods`: the purchase sets and the bound `Γ_d ≤ e`

## Main statements

* `purchaseSet_subset`: a convex set closed under the addition of nonnegative vectors contains
  `P_i` when it contains `p_j` for every `j ≥ i`.
* `priceOfGoods_le_succ`: `Γ_d ≤ Γ_{d+1}` (Step 1 of the paper).
* `priceOfGoods_le_exp`: `Γ_d ≤ e` (Step 2 of the paper). The integral of the paper is written as
  the finite sum of its values on the intervals `[c_j, c_{j+1}]`, whose weights are differences of
  logarithms. -/

@[expose] public section

open Finset Incognita.TransferBandits

open scoped ENNReal NNReal Pointwise

namespace Incognita.P018

variable {m d : ℕ} {p : Fin m → Fin d → ℝ} {i : Fin m}

section PurchaseSet

/-- A convex set that is stable under the addition of nonnegative vectors contains `P_i` when it
contains `p_j` for every `j ≥ i`. -/
lemma purchaseSet_subset {S : Set (Fin d → ℝ)} (hS : Convex ℝ S) (hup : S + Set.Ici 0 ⊆ S)
    (h : ∀ j, i ≤ j → p j ∈ S) : purchaseSet p i ⊆ S :=
  (Set.add_subset_add_right
    (convexHull_min (Set.image_subset_iff.2 fun j hj ↦ h j hj) hS)).trans hup

lemma convex_purchaseSet (p : Fin m → Fin d → ℝ) (i : Fin m) : Convex ℝ (purchaseSet p i) :=
  (convex_convexHull ℝ _).add (convex_Ici 0)

lemma isClosed_purchaseSet (p : Fin m → Fin d → ℝ) (i : Fin m) : IsClosed (purchaseSet p i) :=
  isClosed_Ici.add_left_of_isCompact ((Set.toFinite _).isCompact_convexHull ℝ)

lemma mem_purchaseSet_of_le {x y : Fin d → ℝ} (hx : x ∈ purchaseSet p i) (hxy : x ≤ y) :
    y ∈ purchaseSet p i := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨a, ha, y - a, sub_nonneg.2 ((le_add_of_nonneg_right hb).trans hxy), by simp⟩

lemma mem_purchaseSet_of_index_le {j : Fin m} (hij : i ≤ j) : p j ∈ purchaseSet p i :=
  purchaseSet_antitone p hij (self_mem_purchaseSet p j)

lemma nonneg_of_mem_purchaseSet (h0 : 0 ≤ p) {x : Fin d → ℝ} (hx : x ∈ purchaseSet p i) :
    0 ≤ x := by
  refine purchaseSet_subset (convex_Ici 0) ?_ (fun j _ ↦ h0 j) hx
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact add_nonneg (Set.mem_Ici.1 ha) (Set.mem_Ici.1 hb)

end PurchaseSet

/-- [INC-P018, lem:goods, Step 1] `Γ_d ≤ Γ_{d+1}`: a good that no point uses changes nothing. -/
lemma priceOfGoods_le_succ (d : ℕ) : priceOfGoods d ≤ priceOfGoods (d + 1) := by
  refine iSup_le fun n ↦ iSup₂_le fun p hp ↦ ?_
  let p' : Fin (n + 1) → Fin (d + 1) → ℝ := fun i ↦ Fin.cons 0 (p i)
  have hsum : ∀ i, ∑ k, p' i k = ∑ k, p i k := fun i ↦ by simp [p', Fin.sum_univ_succ]
  have h0 : 0 ≤ p' := fun i k ↦ by
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp [p']
    · simpa [p'] using hp.1 i k
  refine le_trans (le_iInf₂ fun β hβ ↦ ?_)
    (purchasePrice_le_priceOfGoods h0 (by simpa only [hsum] using hp.2))
  obtain ⟨h1, z, hz⟩ := hβ
  refine iInf₂_le β ⟨h1, fun i ↦ z i ∘ Fin.succ, fun i j hij k ↦ hz.monotone hij _, fun i ↦ ?_,
    fun i ↦ ?_⟩
  · refine purchaseSet_subset (S := LinearMap.funLeft ℝ ℝ Fin.succ ⁻¹' purchaseSet p i)
      ((convex_purchaseSet p i).linear_preimage _) ?_ (fun j hij ↦ ?_) (hz.mem i)
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mem_purchaseSet_of_le (Set.mem_preimage.1 ha)
        fun k ↦ le_add_of_nonneg_right (hb k.succ)
    · have : LinearMap.funLeft ℝ ℝ Fin.succ (p' j) = p j := by
        ext k; simp [p', LinearMap.funLeft_apply]
      rw [Set.mem_preimage, this]
      exact mem_purchaseSet_of_index_le hij
  · have h := hz.sum_le i
    rw [hsum, Fin.sum_univ_succ] at h
    have := nonneg_of_mem_purchaseSet h0 (hz.mem i) 0
    simp only [Pi.zero_apply] at this
    simp only [Function.comp_apply]
    linarith

section Exp

variable {a b E E' : ℝ}

/-- The weight `log (E ∧ b) - log (E ∧ a)` of `[a, b]` for `dy / y` on `(0, E]` is nonnegative. -/
lemma log_min_sub_log_min_nonneg (ha : 0 < a) (hab : a ≤ b) (hE : 0 ≤ E) :
    0 ≤ Real.log (min E b) - Real.log (min E a) := by
  rcases hE.eq_or_lt with rfl | hE
  · simp [ha.le, ha.le.trans hab]
  · exact sub_nonneg.2 (Real.log_le_log (lt_min hE ha) (min_le_min_left _ hab))

/-- The weight of `[a, b]` for `dy / y` on `(0, E]` is nondecreasing in `E`. -/
lemma log_min_sub_log_min_mono (ha : 0 < a) (hab : a ≤ b) (hE : 0 ≤ E) (h : E ≤ E') :
    Real.log (min E b) - Real.log (min E a) ≤ Real.log (min E' b) - Real.log (min E' a) := by
  rcases le_total E a with hEa | haE
  · rw [min_eq_left hEa, min_eq_left (hEa.trans hab), sub_self]
    exact log_min_sub_log_min_nonneg ha hab (hE.trans h)
  · rw [min_eq_right haE, min_eq_right (haE.trans h)]
    exact sub_le_sub_right (Real.log_le_log (lt_min (ha.trans_le haE) (ha.trans_le hab))
      (min_le_min_right _ h)) _

/-- A purchase of cost `a` on `[a, b]`, with the weight `dy / y` on `(0, E]`, costs at most the
length of the interval. -/
lemma mul_log_min_sub_log_min_le (ha : 0 < a) (hab : a ≤ b) :
    a * (Real.log (min E b) - Real.log (min E a)) ≤ min E b - min E a := by
  rcases le_total E a with hEa | haE
  · simp [min_eq_left hEa, min_eq_left (hEa.trans hab)]
  · rw [min_eq_right haE]
    have hm : a ≤ min E b := le_min haE hab
    have hm0 : 0 < min E b := ha.trans_le hm
    have h := Real.log_le_sub_one_of_pos (div_pos hm0 ha)
    rw [Real.log_div hm0.ne' ha.ne'] at h
    calc a * (Real.log (min E b) - Real.log a) ≤ a * (min E b / a - 1) := by gcongr
      _ = min E b - a := by field_simp

/-- [INC-P018, lem:goods, Step 2] `Γ_d ≤ e`: at each horizon, buy the average of the points `p_j`
over the costs `y ≤ e c_i` with the weight `dy / y`. -/
lemma priceOfGoods_le_exp (d : ℕ) : priceOfGoods d ≤ ENNReal.ofReal (Real.exp 1) := by
  refine iSup_le fun n ↦ iSup₂_le fun p hp ↦ ?_
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set c : Fin (n + 1) → ℝ := fun i ↦ ∑ k, p i k with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i ↦ sum_nonneg fun k _ ↦ hp.1 i k
  have hcm : Monotone c := hp.2
  -- the costs, extended by the largest end point
  set C : ℕ → ℝ := fun j ↦ if h : j < n + 1 then c ⟨j, h⟩ else Real.exp 1 * c (Fin.last n) with hC
  have hCc : ∀ j : Fin (n + 1), C j = c j := fun j ↦ dite_eq_left j.isLt
  have hCend : C (n + 1) = Real.exp 1 * c (Fin.last n) := by simp [hC]
  have hCsucc : ∀ j : Fin (n + 1), c j ≤ C (j + 1) := fun j ↦ by
    by_cases h : (j : ℕ) + 1 < n + 1
    · simp only [hC, h, dite_true]
      exact hcm (Fin.mk_le_mk.2 (Nat.le_succ _))
    · simp only [hC, h, dite_false]
      exact (hcm (Fin.le_last j)).trans (le_mul_of_one_le_left (hc0 _) he1)
  have hp0 : ∀ j, c j = 0 → p j = 0 := fun j hj ↦ by
    ext k
    exact (sum_eq_zero_iff_of_nonneg fun k _ ↦ hp.1 j k).1 hj k (mem_univ k)
  have hE0 : ∀ i, 0 ≤ Real.exp 1 * c i := fun i ↦ mul_nonneg he.le (hc0 i)
  -- the weights
  set w : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j ↦
    Real.log (min (Real.exp 1 * c i) (C (j + 1))) - Real.log (min (Real.exp 1 * c i) (C j)) with hw
  have hw0 : ∀ i j, 0 ≤ w i j • p j := fun i j ↦ by
    rcases (hc0 j).eq_or_lt with h | h
    · simp [hp0 j h.symm]
    · refine smul_nonneg ?_ (hp.1 j)
      simp only [hw, hCc]
      exact log_min_sub_log_min_nonneg h (hCsucc j) (hE0 i)
  refine (iInf₂_le (⟨Real.exp 1, he.le⟩ : ℝ≥0) ⟨he1, fun i ↦ ∑ j, w i j • p j, ?_, ?_, ?_⟩).trans_eq
    (ENNReal.ofReal_eq_coe_nnreal he.le).symm
  · refine fun i i' hii ↦ sum_le_sum fun j _ ↦ ?_
    rcases (hc0 j).eq_or_lt with h | h
    · simp [hp0 j h.symm]
    · refine smul_le_smul_of_nonneg_right ?_ (hp.1 j)
      simp only [hw, hCc]
      exact log_min_sub_log_min_mono h (hCsucc j) (hE0 i)
        (mul_le_mul_of_nonneg_left (hcm hii) he.le)
  · intro i
    rcases (hc0 i).eq_or_lt with h | h
    · refine mem_purchaseSet_of_le (self_mem_purchaseSet p i) ?_
      rw [hp0 i h.symm]
      exact sum_nonneg fun j _ ↦ hw0 i j
    · -- the costs `y ≥ c_i` have the total weight `1`
      have h1 : ∑ j with i ≤ j, w i j = 1 := by
        rw [sum_filter]
        let G : ℕ → ℝ := fun j ↦ Real.log (min (Real.exp 1 * c i) (C (max i j)))
        have hG : ∀ j : Fin (n + 1), (if i ≤ j then w i j else 0) = G (j + 1) - G j := fun j ↦ by
          split_ifs with hij
          · have hij' : (i : ℕ) ≤ j := hij
            simp only [hw, G, max_eq_right hij', max_eq_right (hij'.trans (Nat.le_succ _))]
          · have hij' : (j : ℕ) < i := not_le.1 hij
            simp only [G, max_eq_left hij'.le, max_eq_left (Nat.succ_le_of_lt hij'), sub_self]
        rw [sum_congr rfl fun j _ ↦ hG j, Fin.sum_univ_eq_sum_range (fun j ↦ G (j + 1) - G j),
          sum_range_sub]
        simp only [G, max_eq_right i.isLt.le, Nat.max_zero, hCend, hCc]
        rw [min_eq_left (mul_le_mul_of_nonneg_left (hcm (Fin.le_last i)) he.le),
          min_eq_right (le_mul_of_one_le_left h.le he1), Real.log_mul he.ne' h.ne', Real.log_exp]
        ring
      refine mem_purchaseSet_of_le ((convex_purchaseSet p i).sum_mem (t := univ.filter (i ≤ ·))
        (w := w i) (z := p) (fun j hj ↦ ?_) h1
        fun j hj ↦ mem_purchaseSet_of_index_le (mem_filter.1 hj).2)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ ↦ hw0 i j)
      simp only [hw, hCc]
      exact log_min_sub_log_min_nonneg (h.trans_le (hcm (mem_filter.1 hj).2)) (hCsucc j) (hE0 i)
  · intro i
    have hcost : ∀ j, w i j * c j ≤
        min (Real.exp 1 * c i) (C (j + 1)) - min (Real.exp 1 * c i) (C j) := fun j ↦ by
      rcases (hc0 j).eq_or_lt with h | h
      · rw [← h, mul_zero, hCc, sub_nonneg]
        exact min_le_min_left _ (hCsucc j)
      · simp only [hw, hCc]
        rw [mul_comm]
        exact mul_log_min_sub_log_min_le h (hCsucc j)
    calc ∑ k, (∑ j, w i j • p j) k = ∑ j, w i j * c j := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc, mul_sum]
          exact sum_comm
      _ ≤ ∑ j : Fin (n + 1), (min (Real.exp 1 * c i) (C (j + 1)) - min (Real.exp 1 * c i) (C j)) :=
          sum_le_sum fun j _ ↦ hcost j
      _ = min (Real.exp 1 * c i) (C (n + 1)) - min (Real.exp 1 * c i) (C 0) := by
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ min (Real.exp 1 * c i) (C (j + 1)) -
            min (Real.exp 1 * c i) (C j)), sum_range_sub (fun j ↦ min (Real.exp 1 * c i) (C j))]
      _ ≤ Real.exp 1 * c i := by
          have h2 : 0 ≤ min (Real.exp 1 * c i) (C 0) :=
            le_min (hE0 i) ((hc0 0).trans_eq (hCc 0).symm)
          linarith [min_le_left (Real.exp 1 * c i) (C (n + 1))]

end Exp

end Incognita.P018
