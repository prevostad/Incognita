/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.DuelParams

/-! # P019: comparisons of the parameters of the duels with powers of the level

The comparisons of `β_j` and `m_j` with the powers of `j` used in [INC-P019, Lemma `lem:errors`].
The bounds of Lemma `lem:params` are in `Incognita/P019/DuelParams.lean`.

Draft (not reviewed, namespace `Incognita.Exploration.P019`), without `sorry`: no frozen
statement uses it yet. It moves to `Incognita/P019/` with the proof that uses it.
-/

@[expose] public section

open Filter Topology Incognita.BatchedBandits Incognita.BatchedBandits.Lift Incognita.P019

namespace Incognita.Exploration.P019

variable {β₀ : ℝ}

lemma tendsto_beta (β₀ : ℝ) : Tendsto (beta β₀) atTop atTop :=
  tendsto_atTop_add_const_left _ _
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))

lemma exp_beta_le_duelLength (β₀ : ℝ) (j : ℕ) : Real.exp (beta β₀ j) ≤ duelLength β₀ j :=
  Nat.le_ceil _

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
