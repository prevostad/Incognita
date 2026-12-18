/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.EmbedGaussian
public import Incognita.P001.StepCells

/-! # P001, `lem:g-step`, Step 2: the cells of the copy

Deterministic part of Step 2 of the proof of [INC-P001, Lemma `lem:g-step`], for one path of the
clocks `C_k` of Step 1 (slopes at least `δ = 1/n`, `C(0) = 0`, `∑_k C_k(t) = (1 + Kδ) t` on
`[0, 1]`). The levels of the cells are `q_j = (jδ/K)_k` in the lead (`j < K`) and
`q_{K+i} = C(iδ') + δ` in the copy, the proportions are `p_j = (q_{j+1} - q_j)/δ` (the recursion
`q_{j+1} = q_j + δ p_j` of the paper is this definition), and the time at which the cell `j` is
decided is `S_j = (j + 1 - K)^+ δ'`.

* `cell_props`: Step 2 (i) and (iii): `p_j` is in the simplex with positive coordinates, and
  `C(S_j) ≤ q_j`.
* `allocFrom_time_eq_of_uniform`, `allocFrom_eq_of_mem_cell`: the allocation `τ^n` of the
  proportions `p_j` on the uniform grid takes the value `q_j` at `t_j = j/n` (Step 2 (i), the
  levels) and is affine with slope `p_j` on the cell `j`.
* `allocFrom_clock_delay`: Step 5, `(eq:g-delay)` for these cells: `τ^n` stays within
  `4(K + 1)/n` of the clocks (`abs_clock_sub_le`).
-/

@[expose] public section

open MeasureTheory

open scoped NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section Grid

variable {α : Type*} [Fintype α]

/-- On a grid with `t_j = j/N`, the allocation of the proportions `p_i = N (q_{i+1} - q_i)` takes
the value `q_j` at `t_j`, `j ≤ N`, when `q_0 = 0` (the paper's `τ^n(jδ) = q_j`, Step 2 (i)). -/
lemma allocFrom_time_eq_of_uniform (π : DiscretePolicy α) {N : ℕ} (hm : π.grid.m = N)
    (hg : ∀ j : Fin (π.grid.m + 1), (π.grid.t j : ℝ) = j / N) (q : ℕ → α → ℝ) (hq0 : q 0 = 0)
    {j : ℕ} (hj : j ≤ N) :
    π.allocFrom (fun i k ↦ (q (i + 1) k - q i k) / (N : ℝ)⁻¹) j (π.grid.time j) = q j := by
  induction j with
  | zero => simp [DiscretePolicy.allocFrom, hq0]
  | succ j ih =>
    have hN : (N : ℝ) ≠ 0 := by
      have : 0 < N := by omega
      positivity
    rw [allocFrom_time_succ_of_uniform π hm hg _ (by omega), ih (by omega)]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- The allocation of nonnegative proportions is nondecreasing in time. -/
lemma allocFrom_mono (π : DiscretePolicy α) {q : ℕ → α → ℝ} {n : ℕ} {k : α}
    (hq : ∀ j < n, 0 ≤ q j k) : Monotone fun s ↦ π.allocFrom q n s k := fun s s' hss' ↦ by
  simp only [DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_right (cellTime_mono _ j hss') (hq j (Finset.mem_range.1 hj))

/-- On the cell `[t_j, t_{j+1}]`, `j < n`, the allocation of the first `n` cells is affine with
slope `q_j`. -/
lemma allocFrom_eq_of_mem_cell (π : DiscretePolicy α) (q : ℕ → α → ℝ) {n j : ℕ} (hj : j < n)
    {s : ℝ} (h1 : π.grid.time j ≤ s) (h2 : s ≤ π.grid.time (j + 1)) :
    π.allocFrom q n s = π.allocFrom q j (π.grid.time j) + (s - π.grid.time j) • q j := by
  rw [allocFrom_of_le π q hj h2, allocFrom_succ, allocFrom_of_ge π q h1, cellTime_of_mem _ h1 h2]

end Grid

section Cells

variable {α : Type*} [Fintype α]

/-- [INC-P001, Lemma `lem:g-step`, Step 2 (i) and (iii)] For one path `c` of the clocks of Step 1
(`c(0) = 0`, slopes at least `δ = 1/N`, `∑_k c_k(t) = (1 + Kδ) t` on `[0, 1]`), the levels
`q_j = (jδ/K)_k` (`j < K`), `q_{K+i} = c(iδ') + δ`, and the proportions `p_j = (q_{j+1} - q_j)/δ`:
for `j < N`, `p_j` has positive coordinates summing to `1` (so at most `1`), and `c(S_j) ≤ q_j` at
`S_j = (j + 1 - K)^+ δ'`. -/
lemma cell_props {N : ℕ} (hKN : Fintype.card α < N) {δ δ' : ℝ} (hδ : δ = (N : ℝ)⁻¹)
    (hδ' : δ' = δ / (1 + Fintype.card α * δ)) {c : ℝ≥0 → α → ℝ} (hc0 : c 0 = 0)
    (hslope : ∀ k (u t : ℝ≥0), u ≤ t → δ * ((t : ℝ) - u) ≤ c t k - c u k)
    (hsum : ∀ t : ℝ≥0, (t : ℝ) ≤ 1 → ∑ k, c t k = (1 + Fintype.card α * δ) * t)
    {q : ℕ → α → ℝ}
    (hq : ∀ j k, q j k = if j < Fintype.card α then j * δ / Fintype.card α else
      c (Real.toNNReal (((j - Fintype.card α : ℕ) : ℝ) * δ')) k + δ)
    {j : ℕ} (hj : j < N) :
    (∀ k, 0 < (q (j + 1) k - q j k) / δ) ∧ ∑ k, (q (j + 1) k - q j k) / δ = 1 ∧
      (∀ k, (q (j + 1) k - q j k) / δ ≤ 1) ∧
      ∀ k, c (Real.toNNReal (((j + 1 - Fintype.card α : ℕ) : ℝ) * δ')) k ≤ q j k := by
  set K := Fintype.card α with hK
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt hKN
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  rcases lt_or_ge j K with hjK | hjK
  · -- the lead: `p_j = 1/K`, `S_j = 0`
    have hK0 : (0 : ℝ) < K := by exact_mod_cast (Nat.zero_le _).trans_lt hjK
    have hp : ∀ k, (q (j + 1) k - q j k) / δ = (K : ℝ)⁻¹ := by
      intro k
      rw [hq, hq, ite_eq_left hjK]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjK) with h | h
      · rw [ite_eq_left h]
        field_simp
        push_cast
        ring
      · rw [ite_eq_right (by omega), show j + 1 - K = 0 by omega, Nat.cast_zero, zero_mul,
          Real.toNNReal_zero, hc0, Pi.zero_apply, zero_add]
        have hj1 : (j : ℝ) + 1 = K := by exact_mod_cast h
        field_simp
        rw [← hj1]
        ring
    have hS : ((j + 1 - K : ℕ) : ℝ) = 0 := by rw [show j + 1 - K = 0 by omega]; simp
    refine ⟨fun k ↦ by rw [hp]; positivity, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hK]
      field_simp
    · rw [hp]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.zero_le _).trans_lt hjK)
    · rw [hS, zero_mul, Real.toNNReal_zero, hc0, hq, ite_eq_left hjK]
      simp only [Pi.zero_apply]
      positivity
  · -- the copy: the cell `j = K + i`
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjK
    have hi : K + i < N := hj
    set C : ℝ → α → ℝ := fun t ↦ c (Real.toNNReal t) with hC
    have h := copy_cell_props (C := C) hi hδ hδ'
      (fun t ht0 _ ↦ by
        simp only [hC]
        rw [hsum _ (by rwa [Real.coe_toNNReal _ ht0]), Real.coe_toNNReal _ ht0])
      (fun k s t hs hst ↦ by
        have := hslope k (Real.toNNReal s) (Real.toNNReal t) (Real.toNNReal_le_toNNReal hst)
        rwa [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst)] at this)
    have hqj : ∀ k, q (K + i) k = C (i * δ') k + δ := fun k ↦ by
      rw [hq, ite_eq_right (by omega), show K + i - K = i by omega]
    have hqj1 : ∀ k, q (K + i + 1) k = C ((i + 1) * δ') k + δ := fun k ↦ by
      rw [hq, ite_eq_right (by omega), show K + i + 1 - K = i + 1 by omega]
      push_cast
      rfl
    have hp : ∀ k, (q (K + i + 1) k - q (K + i) k) / δ = (C ((i + 1) * δ') k - C (i * δ') k) / δ :=
      fun k ↦ by rw [hqj, hqj1]; ring_nf
    have hδ'0 : 0 < δ' := by rw [hδ']; positivity
    refine ⟨fun k ↦ by rw [hp]; exact hδ'0.trans_le (h.1 k), by simp only [hp]; exact h.2.1,
      fun k ↦ by rw [hp]; exact h.2.2.1 k, fun k ↦ ?_⟩
    rw [hqj, show K + i + 1 - K = i + 1 by omega]
    push_cast
    exact h.2.2.2 k

/-- [INC-P001, Lemma `lem:g-step`, Step 5, `(eq:g-delay)`] In the setting of `cell_props`, with
slopes of `c` at most `1 + δ`, the allocation `τ^n` of the proportions `p_j` on the uniform grid
`(j/N)_{j ≤ N}` takes values in `[0, 1]` and stays within `4(K + 1)/N` of the clock `c` on
`[0, 1]`. -/
lemma allocFrom_clock_delay (π : DiscretePolicy α) {N : ℕ} (hm : π.grid.m = N)
    (hg : ∀ j : Fin (π.grid.m + 1), (π.grid.t j : ℝ) = j / N) (hKN : Fintype.card α < N)
    {δ δ' : ℝ} (hδ : δ = (N : ℝ)⁻¹) (hδ' : δ' = δ / (1 + Fintype.card α * δ))
    {c : ℝ≥0 → α → ℝ} (hc0 : c 0 = 0)
    (hslope : ∀ k (u t : ℝ≥0), u ≤ t →
      δ * ((t : ℝ) - u) ≤ c t k - c u k ∧ c t k - c u k ≤ (1 + δ) * ((t : ℝ) - u))
    (hsum : ∀ t : ℝ≥0, (t : ℝ) ≤ 1 → ∑ k, c t k = (1 + Fintype.card α * δ) * t)
    {q : ℕ → α → ℝ}
    (hq : ∀ j k, q j k = if j < Fintype.card α then j * δ / Fintype.card α else
      c (Real.toNNReal (((j - Fintype.card α : ℕ) : ℝ) * δ')) k + δ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : α) :
    0 ≤ π.allocFrom (fun j k ↦ (q (j + 1) k - q j k) / δ) N s k ∧
      π.allocFrom (fun j k ↦ (q (j + 1) k - q j k) / δ) N s k ≤ 1 ∧
      |π.allocFrom (fun j k ↦ (q (j + 1) k - q j k) / δ) N s k - c (Real.toNNReal s) k| ≤
        4 * (Fintype.card α + 1) / N := by
  set K := Fintype.card α with hK
  set p : ℕ → α → ℝ := fun j k ↦ (q (j + 1) k - q j k) / δ with hp
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt hKN
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hK0 : 0 < K := Fintype.card_pos_iff.2 ⟨k⟩
  have hq0 : q 0 = 0 := funext fun k ↦ by rw [hq, ite_eq_left hK0]; simp
  have hprops := fun j (hj : j < N) ↦ cell_props hKN hδ hδ' hc0 (fun k u t h ↦ (hslope k u t h).1)
    hsum hq hj
  have htime : ∀ j ≤ N, π.grid.time j = j * δ := fun j hj ↦ by
    rw [time_of_uniform _ hm hg hj, hδ, div_eq_mul_inv]
  have hlevel : ∀ j ≤ N, π.allocFrom p N (π.grid.time j) = q j := fun j hj ↦ by
    rw [allocFrom_of_le π p hj le_rfl]
    have := allocFrom_time_eq_of_uniform π hm hg q hq0 hj
    rw [← hδ] at this
    exact this
  have hnonneg : ∀ s k, 0 ≤ π.allocFrom p N s k := fun s k ↦ by
    simp only [DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun j hj ↦
      mul_nonneg (cellTime_nonneg _ _ _) ((hprops j (Finset.mem_range.1 hj)).1 k).le
  have hmono : Monotone fun s ↦ π.allocFrom p N s k :=
    allocFrom_mono π fun j hj ↦ ((hprops j hj).1 k).le
  have hsum1 : ∑ k, π.allocFrom p N s k = min s 1 := by
    simp only [DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [show ∑ k, p j k = 1 from (hprops j (Finset.mem_range.1 hj)).2.1, mul_one],
      sum_cellTime_eq _ hm.ge hs0, htime N le_rfl, hδ, mul_inv_cancel₀ hN.ne']
  have hle1 : π.allocFrom p N s k ≤ 1 :=
    (Finset.single_le_sum (f := fun k ↦ π.allocFrom p N s k) (fun k _ ↦ hnonneg s k)
      (Finset.mem_univ k)).trans (hsum1.trans_le (min_le_right _ _))
  refine ⟨hnonneg s k, hle1, ?_⟩
  -- `(eq:g-delay)`
  refine abs_clock_sub_le hKN hδ hδ' (c := fun s ↦ c (Real.toNNReal s) k)
    (u := fun s ↦ π.allocFrom p N s k) (by simp [hc0]) (fun s t hs hst ↦ ?_) (fun t ht0 htK ↦ ?_)
    (fun i hi t ht1 ht2 ↦ ?_) hs0 hs1
  · have := hslope k (Real.toNNReal s) (Real.toNNReal t) (Real.toNNReal_le_toNNReal hst)
    rw [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst)] at this
    exact ⟨by nlinarith [this.1], this.2⟩
  · refine ⟨hnonneg t k, ?_⟩
    have h := hmono (show t ≤ π.grid.time K by rw [htime K hKN.le]; exact htK)
    simp only at h
    rw [hlevel K hKN.le, hq, ite_eq_right (lt_irrefl K), Nat.sub_self] at h
    simpa [hc0] using h
  · have hj1 : π.grid.time (K + i) ≤ t := by rw [htime _ hi.le]; push_cast; exact ht1
    have hj2 : t ≤ π.grid.time (K + i + 1) := by rw [htime _ hi]; push_cast; exact ht2
    have hcell := congrFun (allocFrom_eq_of_mem_cell π p hi hj1 hj2) k
    rw [← allocFrom_of_le π p hi.le le_rfl, hlevel _ hi.le] at hcell
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcell
    rw [hcell, hq, ite_eq_right (by omega), show K + i - K = i by omega]
    have hp1 := (hprops _ hi).2.2.1 k
    have hp0 := ((hprops _ hi).1 k).le
    have hd0 : 0 ≤ t - π.grid.time (K + i) := sub_nonneg.2 hj1
    have hd1 : t - π.grid.time (K + i) ≤ δ := by
      rw [htime _ hi.le]; push_cast; nlinarith
    constructor
    · nlinarith
    · nlinarith [mul_le_mul hd1 hp1 hp0 hδ0.le]

end Cells

end Incognita.P001
