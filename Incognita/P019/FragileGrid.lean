/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.StageGrid

/-! # P019, `thm:exact`(iii): the grid built against a learner

The grid of Steps 1 and 5 of the proof of [INC-P019, Theorem `thm:exact`(iii)]. It has the limit
`x`, and it satisfies `log t_{ℓ+1} ≈ x log t_ℓ`, except after the ranks of a set `S`, where the next
end is slightly larger, by an excess `1 / (1 + n)` of the exponent if `S` has `n` smaller elements.
So the excess is known before the rank is chosen, and it tends to `0`.

* `tendsto_ratio_of_exponents`: a grid of `P014.exists_powGrid` has the limit of its exponents;
* `exists_grid_frequently_of_excess`: the limit of the stages. -/

@[expose] public section

open Filter Topology Incognita.BatchedBandits

namespace Incognita.P019

/-- If `e_ℓ log t_ℓ ≤ log t_{ℓ+1} ≤ log 2 + e_ℓ log t_ℓ` and `e_ℓ → x`, the grid has the limit
`x`. -/
lemma tendsto_ratio_of_exponents {K : ℕ} {g : Grid K} {e : ℕ → ℝ} {x : ℝ}
    (he : Tendsto e atTop (𝓝 x)) (hlow : ∀ ℓ, 1 ≤ ℓ → e ℓ * g.logEnd ℓ ≤ g.logEnd (ℓ + 1))
    (hup : ∀ ℓ, 1 ≤ ℓ → g.logEnd (ℓ + 1) ≤ Real.log 2 + e ℓ * g.logEnd ℓ) :
    Tendsto g.ratio atTop (𝓝 x) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun ℓ ↦ Real.log 2 / g.logEnd ℓ + e ℓ) atTop (𝓝 x) := by
    simpa using (g.tendsto_logEnd_atTop.const_div_atTop (Real.log 2)).add he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he h1 ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ <;>
    have hL := g.logEnd_pos hℓ <;>
    rw [g.ratio_of_two_le (by omega), Nat.add_sub_cancel]
  · exact (le_div_iff₀ hL).2 (hlow ℓ hℓ)
  · rw [div_add' _ _ _ hL.ne']
    exact div_le_div_of_nonneg_right (hup ℓ hℓ) hL.le

/-- **The limit of the stages** [INC-P019, proof of Theorem `thm:exact`(iii), Steps 1 and 5]. Let
`x ≥ 1`. Suppose that, for every `δ > 0` and every grid `g` with limit `x` and long batches, there
are infinitely many `ℓ` such that `B` holds at the rank `ℓ + 2` of every grid `g'` with the ends of
`g` up to the rank `ℓ + 1` and `log t'_{ℓ+2} ≥ (x + δ) log t'_{ℓ+1}`. Then `B` holds at infinitely
many ranks of some grid with limit `x` and long batches. -/
lemma exists_grid_frequently_of_excess {K : ℕ} {x : ℝ} (hx : 1 ≤ x) {B : Grid K → ℕ → Prop}
    (h : ∀ δ : ℝ, 0 < δ → ∀ g : Grid K, Tendsto g.ratio atTop (𝓝 x) → g.HasLongBatches →
      ∃ᶠ ℓ in atTop, ∀ g' : Grid K, (∀ j ≤ ℓ + 1, g'.t j = g.t j) →
        (x + δ) * g'.logEnd (ℓ + 1) ≤ g'.logEnd (ℓ + 2) → B g' (ℓ + 2)) :
    ∃ g : Grid K, Tendsto g.ratio atTop (𝓝 x) ∧ g.HasLongBatches ∧ ∃ᶠ ℓ in atTop, B g ℓ := by
  classical
  obtain ⟨G, h1, -, h3, h4, h5⟩ := P014.exists_powGrid K
  -- the exponents of a set `S` of ranks
  let d : Set ℕ → ℕ → ℝ := fun S j ↦ 1 / ((Nat.count (· ∈ S) j : ℝ) + 1)
  let e : Set ℕ → ℕ → ℝ := fun S j ↦ if j ∈ S then x + d S j else x
  have hd (S : Set ℕ) (j : ℕ) : 0 < d S j := Nat.one_div_pos_of_nat
  have he1 (S : Set ℕ) (j : ℕ) : 1 ≤ e S j := by
    have := hd S j
    simp only [e]
    split_ifs <;> linarith
  have helim (S : Set ℕ) : Tendsto (e S) atTop (𝓝 x) := by
    by_cases hS : S.Finite
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨b, hb⟩ := hS.bddAbove
      filter_upwards [eventually_gt_atTop b] with j hj
      exact (ite_eq_right fun h ↦ absurd (hb h) (not_le.2 hj)).symm
    · have hcount : Tendsto (Nat.count (· ∈ S)) atTop atTop :=
        tendsto_atTop_atTop_of_monotone (Nat.count_monotone _) fun n ↦
          ⟨Nat.nth (· ∈ S) n, (Nat.count_nth_of_infinite hS n).ge⟩
      have h6 : Tendsto (fun j ↦ x + d S j) atTop (𝓝 x) := by
        simpa [d] using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hcount).const_add x
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun j ↦ ?_)
        fun j ↦ ?_ <;>
      · have := hd S j
        simp only [e]
        split_ifs <;> linarith
  have hlow (S : Set ℕ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
      e S ℓ * (G (e S)).logEnd ℓ ≤ (G (e S)).logEnd (ℓ + 1) := by
    have h7 := (G (e S)).t_pos hℓ
    rw [Grid.logEnd, Grid.logEnd, ← Real.log_rpow h7]
    exact Real.log_le_log (Real.rpow_pos_of_pos h7 _) (h3 _ ℓ hℓ).le
  have hratio (S : Set ℕ) : Tendsto (G (e S)).ratio atTop (𝓝 x) :=
    tendsto_ratio_of_exponents (helim S) (hlow S) fun ℓ hℓ ↦ h4 _ ℓ hℓ (he1 S ℓ)
  have hlong (S : Set ℕ) : (G (e S)).HasLongBatches := P014.hasLongBatches_of_doubling (h1 _)
  obtain ⟨S, hS⟩ := P014.exists_set_frequently le_rfl (P := fun A ℓ ↦ ∀ g' : Grid K,
    (∀ j ≤ ℓ + 1, g'.t j = (G (e A)).t j) →
      (x + 1 / ((A.card : ℝ) + 1)) * g'.logEnd (ℓ + 1) ≤ g'.logEnd (ℓ + 2) → B g' (ℓ + 2))
    fun A ↦ h _ Nat.one_div_pos_of_nat _ (hratio A) (hlong A)
  refine ⟨G (e S), hratio S, hlong S, ?_⟩
  refine (tendsto_add_atTop_nat 2).frequently (hS.mono ?_)
  rintro ℓ ⟨A, hPA, hA, hSA, hmem⟩
  have hcount (j : ℕ) (hj : j ≤ ℓ + 1) :
      Nat.count (· ∈ S) j = Nat.count (· ∈ (A : Set ℕ)) j := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    refine congrArg Finset.card (Finset.filter_congr fun i hi ↦ ?_)
    exact hSA i ((Finset.mem_range.1 hi).trans_le hj)
  refine hPA _ (h5 _ _ _ fun j hj ↦ ?_) ?_
  · have h9 : j ∈ S ↔ j ∈ (A : Set ℕ) := hSA j hj
    have h10 : d S j = d A j := by
      simp only [d, hcount j hj.le]
      congr
    simp only [e, h10]
    split_ifs with hj1 hj2 hj2
    · rfl
    · exact absurd (h9.1 hj1) hj2
    · exact absurd (h9.2 hj2) hj1
    · rfl
  · have hcard : Nat.count (· ∈ S) (ℓ + 1) = A.card := by
      rw [hcount _ le_rfl, Nat.count_eq_card_filter_range]
      refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hA i h).trans ℓ.lt_succ_self, h⟩⟩
    have h8 := hlow S (ℓ + 1) (by omega)
    simp only [e, d, hmem (ℓ + 1) le_rfl (by omega), ↓reduceIte, hcard] at h8
    exact h8

end Incognita.P019
