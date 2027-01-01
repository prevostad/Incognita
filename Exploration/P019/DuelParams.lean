/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Duels

/-! # P019, `lem:params`: the parameters of the duels

The parameters `β_j, T_j, m_j, V_j` are non-decreasing in the level `j`, with the bounds of
[INC-P019, Lemma `lem:params`], and the comparisons of `β_j` and `m_j` with the powers of `j` used
in [INC-P019, Lemma `lem:errors`].

Draft (not reviewed, namespace `Incognita.Exploration.P019`), without `sorry`: no frozen
statement uses it yet. It moves to `Incognita/P019/` with the proof that uses it.
-/

@[expose] public section

open Filter Topology Incognita.BatchedBandits Incognita.BatchedBandits.Lift

namespace Incognita.Exploration.P019

variable {β₀ : ℝ}

lemma one_le_beta (hβ : 1 ≤ β₀) (j : ℕ) : 1 ≤ beta β₀ j := by
  have := Real.log_natCast_nonneg j
  unfold beta
  linarith

lemma beta_mono (β₀ : ℝ) : Monotone (beta β₀) := by
  intro i j hij
  unfold beta
  rcases i.eq_zero_or_pos with rfl | hi
  · have := Real.log_natCast_nonneg j
    simp only [Nat.cast_zero, Real.log_zero]
    linarith
  · have := Real.log_le_log (by exact_mod_cast hi) (show (i : ℝ) ≤ j by exact_mod_cast hij)
    linarith

lemma tendsto_beta (β₀ : ℝ) : Tendsto (beta β₀) atTop atTop :=
  tendsto_atTop_add_const_left _ _
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))

lemma eta_eq (hβ : 1 ≤ β₀) (j : ℕ) : eta β₀ j = (√(beta β₀ j))⁻¹ := by
  rw [eta, Real.rpow_neg (by linarith [one_le_beta hβ j]), Real.sqrt_eq_rpow]

lemma eta_mem (hβ : 1 ≤ β₀) (j : ℕ) : 0 < eta β₀ j ∧ eta β₀ j ≤ 1 := by
  have h := Real.one_le_sqrt.2 (one_le_beta hβ j)
  rw [eta_eq hβ]
  exact ⟨by positivity, inv_le_one_of_one_le₀ h⟩

/-- [INC-P019, Lemma `lem:params`] `T_j` is non-decreasing. -/
lemma duelLength_mono (β₀ : ℝ) : Monotone (duelLength β₀) :=
  fun _ _ h ↦ Nat.ceil_mono (Real.exp_le_exp.2 (beta_mono β₀ h))

lemma exp_beta_le_duelLength (β₀ : ℝ) (j : ℕ) : Real.exp (beta β₀ j) ≤ duelLength β₀ j :=
  Nat.le_ceil _

lemma duelLength_le_two_mul_exp (hβ : 1 ≤ β₀) (j : ℕ) :
    (duelLength β₀ j : ℝ) ≤ 2 * Real.exp (beta β₀ j) := by
  have h1 := (Nat.ceil_lt_add_one (Real.exp_pos (beta β₀ j)).le).le
  have h2 : 1 ≤ Real.exp (beta β₀ j) := Real.one_le_exp (by linarith [one_le_beta hβ j])
  unfold duelLength
  linarith

/-- [INC-P019, Lemma `lem:params`] `T_j ≤ 2 e^{β₀} j^{1/16}`. -/
lemma duelLength_le (hβ : 1 ≤ β₀) {j : ℕ} (hj : 1 ≤ j) :
    (duelLength β₀ j : ℝ) ≤ 2 * Real.exp β₀ * (j : ℝ) ^ (1 / 16 : ℝ) := by
  refine (duelLength_le_two_mul_exp hβ j).trans_eq ?_
  rw [Real.rpow_def_of_pos (by exact_mod_cast hj), mul_assoc, ← Real.exp_add, beta]
  ring_nf

/-- [INC-P019, Lemma `lem:params`] `m_j` is non-decreasing. -/
lemma numDuels_mono (hβ : 1 ≤ β₀) : Monotone (numDuels β₀) := by
  intro i j hij
  rcases i.eq_zero_or_pos with rfl | hi
  · simp [numDuels]
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hj' : (0 : ℝ) < j := hi'.trans_le hij'
  have hbi := one_le_beta hβ i
  have hbj := one_le_beta hβ j
  have hlog : 0 ≤ Real.log (j / i) := Real.log_nonneg ((one_le_div hi').2 hij')
  let θ := Real.exp (Real.log (j / i) / 16)
  have hθ : 1 ≤ θ := Real.one_le_exp (by positivity)
  have hθ2 : θ * θ * i ≤ j := by
    rw [← le_div_iff₀ hi', ← Real.exp_add]
    calc Real.exp (Real.log (j / i) / 16 + Real.log (j / i) / 16)
      _ ≤ Real.exp (Real.log (j / i)) := Real.exp_le_exp.2 (by linarith)
      _ = j / i := Real.exp_log (by positivity)
  have hb : beta β₀ j ≤ θ * beta β₀ i := by
    have h1 : Real.log (j / i) / 16 + 1 ≤ θ := Real.add_one_le_exp _
    have h2 : beta β₀ j = beta β₀ i + Real.log (j / i) / 16 := by
      rw [Real.log_div hj'.ne' hi'.ne']
      unfold beta
      ring
    nlinarith
  have he : eta β₀ i ≤ θ * eta β₀ j := by
    rw [eta_eq hβ, eta_eq hβ, inv_le_iff_one_le_mul₀ (by positivity), mul_right_comm,
      ← div_eq_mul_inv, one_le_div (by positivity), Real.sqrt_le_left (by positivity), mul_pow,
      Real.sq_sqrt (by linarith)]
    nlinarith
  refine Nat.ceil_mono ?_
  have hηi := eta_mem hβ i
  have hηj := eta_mem hβ j
  have h0 : 0 ≤ 1 + 2 * eta β₀ j := by linarith
  have h1 : 0 ≤ θ * (1 + 2 * eta β₀ j) * i := by have := zero_le_one.trans hθ; positivity
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  calc (1 + 2 * eta β₀ i) * i * beta β₀ j
    _ ≤ (θ * (1 + 2 * eta β₀ j)) * i * (θ * beta β₀ i) := by gcongr; linarith
    _ = (1 + 2 * eta β₀ j) * (θ * θ * i) * beta β₀ i := by ring
    _ ≤ (1 + 2 * eta β₀ j) * j * beta β₀ i := by gcongr

/-- [INC-P019, Lemma `lem:params`] `m_j β_j ≥ (1 + 2 η_j) j`, so `m_j ≥ j / β_j`. -/
lemma le_numDuels_mul_beta (hβ : 1 ≤ β₀) (j : ℕ) :
    (1 + 2 * eta β₀ j) * j ≤ numDuels β₀ j * beta β₀ j := by
  have hb := one_le_beta hβ j
  rw [← div_le_iff₀ (by linarith), mul_div_assoc]
  exact Nat.le_ceil _

/-- [INC-P019, Lemma `lem:params`] `m_j ≤ 4 j`. -/
lemma numDuels_le (hβ : 1 ≤ β₀) (j : ℕ) : numDuels β₀ j ≤ 4 * j := by
  rcases j.eq_zero_or_pos with rfl | hj
  · simp [numDuels]
  refine Nat.ceil_le.2 ?_
  have h1 : (j : ℝ) / beta β₀ j ≤ j := div_le_self (by positivity) (one_le_beta hβ j)
  have h2 := eta_mem hβ j
  have h3 : 0 ≤ (j : ℝ) / beta β₀ j := by have := one_le_beta hβ j; positivity
  push_cast
  nlinarith

/-- [INC-P019, Lemma `lem:params`] `V_j` is non-decreasing. -/
lemma maxSamples_mono (hβ : 1 ≤ β₀) : Monotone (maxSamples β₀) := fun _ _ h ↦
  Nat.mul_le_mul (Nat.mul_le_mul_left 4 (numDuels_mono hβ h)) (duelLength_mono β₀ h)

/-- [INC-P019, Lemma `lem:params`] `V_j ≤ 32 e^{β₀} j^{17/16}`. -/
lemma maxSamples_le (hβ : 1 ≤ β₀) {j : ℕ} (hj : 1 ≤ j) :
    (maxSamples β₀ j : ℝ) ≤ 32 * Real.exp β₀ * (j : ℝ) ^ (17 / 16 : ℝ) := by
  have h1 : (numDuels β₀ j : ℝ) ≤ 4 * j := by exact_mod_cast numDuels_le hβ j
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h3 : (j : ℝ) ^ (17 / 16 : ℝ) = j * (j : ℝ) ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_one_add' hj'.le (by norm_num)]
    norm_num
  rw [maxSamples, h3]
  push_cast
  calc (4 * numDuels β₀ j * duelLength β₀ j : ℝ)
    _ ≤ 4 * (4 * j) * (2 * Real.exp β₀ * (j : ℝ) ^ (1 / 16 : ℝ)) := by
        gcongr
        exact duelLength_le hβ hj
    _ = 32 * Real.exp β₀ * (j * (j : ℝ) ^ (1 / 16 : ℝ)) := by ring

/-- `β_j` is negligible with respect to every power of `j`. -/
lemma eventually_beta_le_mul_rpow (β₀ : ℝ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ j : ℕ in atTop, beta β₀ j ≤ c * (j : ℝ) ^ r := by
  have h1 := ((isLittleO_log_rpow_atTop hr).comp_tendsto tendsto_natCast_atTop_atTop).def hc
  have h2 := ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 * β₀ / c)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with j h1 h2 hj
  have h3 : 0 ≤ (j : ℝ) ^ r := by positivity
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg h3,
    abs_of_nonneg (Real.log_natCast_nonneg j)] at h1 h2
  rw [div_le_iff₀ hc] at h2
  unfold beta
  nlinarith

/-- `m_j ≥ √j` for `j` large. -/
lemma eventually_rpow_le_numDuels (hβ : 1 ≤ β₀) :
    ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ (1 / 2 : ℝ) ≤ numDuels β₀ j ∧
      (j : ℝ) ^ (1 / 2 : ℝ) ≤ eta β₀ j * j := by
  filter_upwards [eventually_beta_le_mul_rpow β₀ one_pos (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_ge_atTop 1] with j h1 hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hb := one_le_beta hβ j
  have h2 := le_numDuels_mul_beta hβ j
  have h3 := eta_mem hβ j
  have h4 : (j : ℝ) ^ (1 / 2 : ℝ) * (j : ℝ) ^ (1 / 2 : ℝ) = j := by
    rw [← Real.rpow_add hj']
    norm_num
  have h5 : 0 < (j : ℝ) ^ (1 / 2 : ℝ) := by positivity
  rw [one_mul] at h1
  constructor
  · by_contra! h
    nlinarith
  · rw [eta_eq hβ, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have : √(beta β₀ j) ≤ beta β₀ j := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    nlinarith

end Incognita.Exploration.P019
