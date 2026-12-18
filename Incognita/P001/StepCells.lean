/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # P001, `lem:g-step`, Steps 2 and 5: the cells of the copy and the delay of the clocks

Deterministic steps of the paper's proof of `lem:g-step` (the frozen statement
`Incognita.Statements.P001.discrete_dense`, proved in `DiscreteDense.lean`).
Fix `n > K ≥ 1`, `δ = 1/n` and
`δ' = δ/(1 + Kδ)`. The clocks `C_k(t) = τ_k(t ∧ 1) + δ t` of Step 1 have slopes in `[δ, 1 + δ]`
and `∑_k C_k(t) = (1 + Kδ) t` for `t ≤ 1`. In the copy, the cell `j = K + i` (`0 ≤ i < n - K`)
has the level `q_{jk} = C_k(iδ') + δ` and the proportions
`p_{jk} = (C_k((i+1)δ') - C_k(iδ'))/δ`.

* Step 2 (i), (iii) (`copy_cell_props`): `p_j` is in the simplex with `p_{jk} ≥ δ'`, and
  `C_k(S_j) ≤ q_{jk}` at `S_j = (i+1)δ'` (what `Q` has seen before `S_j` is already observed). The
  recursion `q_{j+1} = q_j + δ p_j` is the definition of `p_j`.
* Step 5, `(eq:g-delay)` (`abs_clock_sub_le`): if the new clock `τ^n_k` is in `[0, δ]` during the
  lead (`t ≤ Kδ`) and within `[q_{jk}, q_{jk} + δ]` on the copy cell `j`, then
  `|τ^n_k(t) - C_k(t)| ≤ ρ_n = 4(K + 1)/n` on `[0, 1]`.
-/

@[expose] public section

open Finset

namespace Incognita.P001

/-- `(i + 1)δ' ≤ 1` for a copy cell `K + i < n`: `(i + 1)δ' ≤ (n - K)δ ≤ 1`. -/
lemma succ_mul_delay_le_one {K n i : ℕ} (hi : K + i < n) {δ δ' : ℝ} (hδ : δ = (n : ℝ)⁻¹)
    (hδ' : δ' = δ / (1 + K * δ)) : ((i : ℝ) + 1) * δ' ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hi
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have h1 : δ' ≤ δ := by
    rw [hδ']
    exact div_le_self hδ0.le (by nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  have h2 : ((i : ℝ) + 1) ≤ n := by exact_mod_cast (show i + 1 ≤ n by omega)
  calc ((i : ℝ) + 1) * δ' ≤ ((i : ℝ) + 1) * δ := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ n * δ := mul_le_mul_of_nonneg_right h2 hδ0.le
    _ = 1 := by rw [hδ, mul_inv_cancel₀ hn.ne']

/-- [INC-P001, Lemma `lem:g-step`, Step 2 (i) and (iii), on a copy cell] Let `n > K`, `δ = 1/n`,
`δ' = δ/(1 + Kδ)`, and let the clocks `C_k` have slopes at least `δ` and sum `(1 + Kδ) t` on
`[0, 1]`. On the copy cell `j = K + i < n`, the proportions
`p_{jk} = (C_k((i+1)δ') - C_k(iδ'))/δ` satisfy `p_{jk} ≥ δ'`, `∑_k p_{jk} = 1` and `p_{jk} ≤ 1`,
and `C_k((i+1)δ') ≤ C_k(iδ') + δ`, that is `C_k(S_j) ≤ q_{jk}` (Step 2 (iii)). -/
lemma copy_cell_props {α : Type*} [Fintype α] {K n i : ℕ} (hi : K + i < n) {δ δ' : ℝ}
    (hδ : δ = (n : ℝ)⁻¹) (hδ' : δ' = δ / (1 + K * δ)) {C : ℝ → α → ℝ}
    (hsum : ∀ t, 0 ≤ t → t ≤ 1 → ∑ k, C t k = (1 + K * δ) * t)
    (hslope : ∀ k s t, 0 ≤ s → s ≤ t → δ * (t - s) ≤ C t k - C s k) :
    (∀ k, δ' ≤ (C ((i + 1) * δ') k - C (i * δ') k) / δ) ∧
      ∑ k, (C ((i + 1) * δ') k - C (i * δ') k) / δ = 1 ∧
      (∀ k, (C ((i + 1) * δ') k - C (i * δ') k) / δ ≤ 1) ∧
      ∀ k, C ((i + 1) * δ') k ≤ C (i * δ') k + δ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hi
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hKδ : 0 < 1 + K * δ := by positivity
  have hδ'0 : 0 < δ' := by rw [hδ']; positivity
  have hle1 := succ_mul_delay_le_one hi hδ hδ'
  have hi0 : (0 : ℝ) ≤ i * δ' := by positivity
  have hii : (i : ℝ) * δ' ≤ (i + 1) * δ' := by nlinarith
  have hp : ∀ k, δ' ≤ (C ((i + 1) * δ') k - C (i * δ') k) / δ := by
    intro k
    rw [le_div_iff₀ hδ0]
    have := hslope k _ _ hi0 hii
    nlinarith
  have hs : ∑ k, (C ((i + 1) * δ') k - C (i * δ') k) / δ = 1 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum _ (by positivity) hle1,
      hsum _ hi0 (hii.trans hle1), div_eq_one_iff_eq hδ0.ne', hδ']
    field_simp
    ring
  have hp1 : ∀ k, (C ((i + 1) * δ') k - C (i * δ') k) / δ ≤ 1 := by
    intro k
    calc (C ((i + 1) * δ') k - C (i * δ') k) / δ
        ≤ ∑ k, (C ((i + 1) * δ') k - C (i * δ') k) / δ :=
          Finset.single_le_sum (f := fun k ↦ (C ((i + 1) * δ') k - C (i * δ') k) / δ)
            (fun k _ ↦ hδ'0.le.trans (hp k)) (Finset.mem_univ k)
      _ = 1 := hs
  refine ⟨hp, hs, hp1, fun k ↦ ?_⟩
  have := hp1 k
  rw [div_le_one hδ0] at this
  linarith

/-- [INC-P001, Lemma `lem:g-step`, Step 5, `(eq:g-delay)`] Let `n > K`, `δ = 1/n`,
`δ' = δ/(1 + Kδ)`, and let `c = C_k` be a clock with `c(0) = 0` and slopes in `[0, 1 + δ]`. If the
new clock `u = τ^n_k` is in `[0, δ]` during the lead (`t ≤ Kδ`) and in
`[c(iδ') + δ, c(iδ') + 2δ]` on the copy cell `[(K + i)δ, (K + i + 1)δ]` (its level there is
`q_{jk} = c(iδ') + δ`, and its slope is at most `1`), then `|u(t) - c(t)| ≤ 4(K + 1)/n` for
`t ∈ [0, 1]`. -/
lemma abs_clock_sub_le {K n : ℕ} (hn : K < n) {δ δ' : ℝ} (hδ : δ = (n : ℝ)⁻¹)
    (hδ' : δ' = δ / (1 + K * δ)) {c u : ℝ → ℝ} (hc0 : c 0 = 0)
    (hc : ∀ s t, 0 ≤ s → s ≤ t → 0 ≤ c t - c s ∧ c t - c s ≤ (1 + δ) * (t - s))
    (hlead : ∀ t, 0 ≤ t → t ≤ K * δ → 0 ≤ u t ∧ u t ≤ δ)
    (hcopy : ∀ i : ℕ, K + i < n → ∀ t, (K + i) * δ ≤ t → t ≤ (K + i + 1) * δ →
      c (i * δ') + δ ≤ u t ∧ u t ≤ c (i * δ') + 2 * δ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |u t - c t| ≤ 4 * (K + 1) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hn
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hnδ : (n : ℝ) * δ = 1 := by rw [hδ, mul_inv_cancel₀ hn0.ne']
  have hKn : (K : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hδ1 : δ ≤ 1 := by nlinarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hρ : 4 * ((K : ℝ) + 1) / n = 4 * (K + 1) * δ := by rw [hδ, div_eq_mul_inv]
  rw [hρ, abs_le]
  rcases le_or_gt t (K * δ) with htK | htK
  · -- the lead: `u t ∈ [0, δ]` and `c t ∈ [0, (1 + δ) K δ]`
    obtain ⟨hu0, hu1⟩ := hlead t ht0 htK
    obtain ⟨hc1, hc2⟩ := hc 0 t le_rfl ht0
    simp only [hc0, sub_zero] at hc1 hc2
    have : (1 + δ) * t ≤ 2 * (K * δ) := by nlinarith
    constructor <;> nlinarith
  · -- the copy: `t` is in a cell `K + i < n`
    obtain ⟨j, hKj, hjn, hj1, hj2⟩ : ∃ j : ℕ, K ≤ j ∧ j < n ∧ (j : ℝ) * δ ≤ t ∧
        t ≤ (j + 1) * δ := by
      have htn : (K : ℝ) ≤ t * n := by
        have := mul_lt_mul_of_pos_right htK hn0
        rw [mul_assoc, mul_comm δ, hnδ, mul_one] at this
        exact this.le
      refine ⟨min ⌊t * n⌋₊ (n - 1), le_min (Nat.le_floor htn) (by omega),
        (min_le_right _ _).trans_lt (by omega), ?_, ?_⟩
      · calc ((min ⌊t * n⌋₊ (n - 1) : ℕ) : ℝ) * δ ≤ (⌊t * n⌋₊ : ℝ) * δ := by
              gcongr
              exact_mod_cast min_le_left _ _
          _ ≤ t * n * δ := by gcongr; exact Nat.floor_le (by positivity)
          _ = t := by rw [mul_assoc, hnδ, mul_one]
      · rcases le_total ⌊t * n⌋₊ (n - 1) with h | h
        · rw [min_eq_left h]
          have := Nat.lt_floor_add_one (t * n)
          calc t = t * n * δ := by rw [mul_assoc, hnδ, mul_one]
            _ ≤ ((⌊t * n⌋₊ : ℝ) + 1) * δ := by gcongr
        · rw [min_eq_right h]
          have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
            rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
          rw [this, hnδ]
          exact ht1
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hKj
    push_cast at hj1 hj2
    obtain ⟨hu1, hu2⟩ := hcopy i hjn t hj1 hj2
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hiδ : (i : ℝ) * δ ≤ 1 := by
      have : (i : ℝ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
      nlinarith
    have hδ'δ : δ - δ' ≤ K * δ ^ 2 := by
      have hKδ : 0 < 1 + K * δ := by positivity
      have : δ - δ' = K * δ ^ 2 / (1 + K * δ) := by
        rw [hδ']
        field_simp
        ring
      rw [this]
      exact div_le_self (by positivity) (by nlinarith)
    have hδ'0 : 0 ≤ δ' := by rw [hδ']; positivity
    have hδ'le : δ' ≤ δ := by
      rw [hδ']
      exact div_le_self hδ0.le (by nlinarith)
    have hiδ' : (i : ℝ) * δ' ≤ t := by
      have := mul_le_mul_of_nonneg_left hδ'le hi0
      nlinarith
    have hgap : t - i * δ' ≤ (2 * K + 1) * δ := by
      have h1 : (i : ℝ) * (δ - δ') ≤ i * (K * δ ^ 2) := mul_le_mul_of_nonneg_left hδ'δ hi0
      have h2 : K * δ * (i * δ) ≤ K * δ * 1 := mul_le_mul_of_nonneg_left hiδ (by positivity)
      nlinarith
    obtain ⟨hc1, hc2⟩ := hc (i * δ') t (by positivity) hiδ'
    have : (1 + δ) * (t - i * δ') ≤ 2 * ((2 * K + 1) * δ) := by nlinarith
    constructor <;> nlinarith

end Incognita.P001
