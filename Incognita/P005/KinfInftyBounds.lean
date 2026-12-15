/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # P005, `prop:kinfty`(iv): the size of the value at infinity

Proof of the frozen statement `Incognita.Statements.P005.kinfInfty_bounds` ([INC-P005, Proposition
`prop:kinfty`(iv)], which is [INC-P005, Lemma `lem:expansion`]), following the paper's proof: with
`p = 1 - q_κ ∈ (0, 1/2)`, `p (1 - p) = 1/(κ + 3)` and `𝒦_∞(κ) = -log (1 - p)`;
`p < -log (1 - p) < p / (1 - p)` gives `κ < 1/𝒦_∞(κ) < κ + 2` (`kurtKinfInfty_bounds_aux`), and
`-log (1 - p) = p + p²/2 + O(p³)` (Mathlib's `Real.abs_log_sub_add_sum_range_le`) gives
`|1/𝒦_∞(κ) - κ - 3/2| ≤ 5 p ≤ 10/κ` (`abs_inv_kurtKinfInfty_sub_le`).
-/

@[expose] public section

open Real

namespace Incognita.P005

open Incognita.StochasticBandits

/-- `p = 1 - q_κ` satisfies `0 < p < 1/2`, `p (1 - p) (κ + 3) = 1` and `𝒦_∞(κ) = -log (1 - p)`. -/
lemma kurtLargestAtom_facts {κ : ℝ} (hκ : 1 < κ) :
    0 < 1 - kurtLargestAtom κ ∧ 1 - kurtLargestAtom κ < 1 / 2 ∧
      (1 - kurtLargestAtom κ) * (1 - (1 - kurtLargestAtom κ)) * (κ + 3) = 1 ∧
      kurtKinfInfty κ = -log (1 - (1 - kurtLargestAtom κ)) := by
  obtain ⟨hk1, hk2⟩ := kurtLargestAtom_mem_Ioo hκ
  have hkq := kurtLargestAtom_mul_one_sub hκ
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [sub_sub_cancel, mul_comm (1 - kurtLargestAtom κ), hkq]
    field_simp
  · rw [sub_sub_cancel, kurtKinfInfty, one_div, log_inv]

/-- [INC-P005, Lemma `lem:expansion`, the bounds] For `κ > 1`, `κ < 1/𝒦_∞(κ) < κ + 2`: with
`p = 1 - q_κ`, `p < 𝒦_∞(κ) < p / (1 - p)`, and `(1 - p)/p > κ`, `1/p < κ + 2`. -/
lemma kurtKinfInfty_bounds_aux {κ : ℝ} (hκ : 1 < κ) :
    κ < 1 / kurtKinfInfty κ ∧ 1 / kurtKinfInfty κ < κ + 2 := by
  obtain ⟨hp0, hp, hpk, hK⟩ := kurtLargestAtom_facts hκ
  set p := 1 - kurtLargestAtom κ
  have h1p : 0 < 1 - p := by linarith
  -- `p < K`
  have hlow : p < kurtKinfInfty κ := by
    rw [hK]
    have := log_lt_sub_one_of_pos h1p (by linarith)
    linarith
  -- `K < p / (1 - p)`
  have hup : kurtKinfInfty κ < p / (1 - p) := by
    rw [hK, ← log_inv]
    have := log_lt_sub_one_of_pos (inv_pos.mpr h1p) (by
      rw [Ne, inv_eq_one]
      linarith)
    have e : (1 - p)⁻¹ - 1 = p / (1 - p) := by field_simp; ring
    linarith
  have hKpos : 0 < kurtKinfInfty κ := hp0.trans hlow
  constructor
  · -- `κ < (1 - p)/p < 1/K`
    rw [lt_div_iff₀ hKpos]
    have h1 : κ * (p / (1 - p)) < 1 := by
      rw [mul_div_assoc', div_lt_one h1p]
      nlinarith
    nlinarith [mul_lt_mul_of_pos_left hup (by linarith : (0 : ℝ) < κ)]
  · -- `1/K < 1/p ≤ κ + 2`
    rw [div_lt_iff₀ hKpos]
    have h1 : 1 ≤ (κ + 2) * p := by nlinarith
    nlinarith

/-- [INC-P005, Lemma `lem:expansion`, the expansion] For `κ > 1`,
`|1/𝒦_∞(κ) - κ - 3/2| ≤ 10/κ`: with `p = 1 - q_κ` and `K = 𝒦_∞(κ) = p + p²/2 + e`, `|e| ≤ 2 p³`,
`|1/K - 1/p + 1/2| = |2 p - 2 K + K p| / (2 K p) ≤ 3 p`, `1/p - κ - 2 = -p/(1 - p)` and
`p κ ≤ 2`. -/
lemma abs_inv_kurtKinfInfty_sub_le {κ : ℝ} (hκ : 1 < κ) :
    |1 / kurtKinfInfty κ - κ - 3 / 2| ≤ 10 * (1 / κ) := by
  obtain ⟨hp0, hp, hpk, hK⟩ := kurtLargestAtom_facts hκ
  set p := 1 - kurtLargestAtom κ
  set K := kurtKinfInfty κ
  have h1p : 0 < 1 - p := by linarith
  have hκ0 : 0 < κ := by linarith
  -- the Taylor expansion of `-log (1 - p)`
  have he : |K - p - p ^ 2 / 2| ≤ 2 * p ^ 3 := by
    have h := abs_log_sub_add_sum_range_le (x := p) (by rw [abs_of_pos hp0]; linarith) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, abs_of_pos hp0] at h
    norm_num at h
    have e : K - p - p ^ 2 / 2 = -(p + p ^ 2 / 2 + log (1 - p)) := by rw [hK]; ring
    rw [e, abs_neg]
    refine h.trans ?_
    rw [div_le_iff₀ h1p]
    nlinarith [pow_pos hp0 3]
  have hKp : p < K := by
    rw [hK]
    have := log_lt_sub_one_of_pos h1p (by linarith)
    linarith
  have hK0 : 0 < K := hp0.trans hKp
  -- `|1/K - 1/p + 1/2| ≤ 3 p`
  have hD : |1 / K - 1 / p + 1 / 2| ≤ 3 * p := by
    have e : (1 / K - 1 / p + 1 / 2) * (2 * K * p) = 2 * p - 2 * K + K * p := by
      field_simp
    have hnum : |2 * p - 2 * K + K * p| ≤ 6 * p ^ 3 := by
      have e2 : 2 * p - 2 * K + K * p = -2 * (K - p - p ^ 2 / 2) + p * (K - p - p ^ 2 / 2) +
          p ^ 3 / 2 := by ring
      rw [e2]
      have h1 := abs_le.mp he
      rw [abs_le]
      constructor <;> nlinarith [pow_pos hp0 3, pow_pos hp0 4]
    have hpos : 0 < 2 * K * p := by positivity
    have : |1 / K - 1 / p + 1 / 2| * (2 * K * p) ≤ 3 * p * (2 * K * p) := by
      rw [← abs_of_pos hpos, ← abs_mul, e, abs_of_pos hpos]
      nlinarith [pow_pos hp0 2]
    exact le_of_mul_le_mul_right this hpos
  -- `1/p - κ - 2 = -p/(1 - p)`
  have hκp : κ = 1 / (p * (1 - p)) - 3 := by
    have : p * (1 - p) ≠ 0 := by positivity
    field_simp
    linarith
  have hE : 1 / p - κ - 2 = -(p / (1 - p)) := by
    rw [hκp]
    field_simp
    ring
  have hE' : |1 / p - κ - 2| ≤ 2 * p := by
    rw [hE, abs_neg, abs_of_pos (by positivity), div_le_iff₀ h1p]
    nlinarith
  -- `5 p ≤ 10/κ`
  have hpκ : p * κ ≤ 2 := by
    rw [hκp]
    have : p * (1 / (p * (1 - p)) - 3) = 1 / (1 - p) - 3 * p := by field_simp
    rw [this, div_sub' h1p.ne', div_le_iff₀ h1p]
    nlinarith
  have e : 1 / K - κ - 3 / 2 = (1 / K - 1 / p + 1 / 2) + (1 / p - κ - 2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : 5 * p ≤ 10 * (1 / κ) := by
    rw [mul_one_div, le_div_iff₀ hκ0]
    linarith
  linarith

/-- [INC-P005, Proposition `prop:kinfty`(iv)] For every `κ > 1`, `κ < 1/𝒦_∞(κ) < κ + 2`; and
`1/𝒦_∞(κ) = κ + 3/2 + O(1/κ)` as `κ → ∞`. -/
theorem kinfInfty_bounds :
    (∀ κ : ℝ, 1 < κ →
      κ < 1 / Incognita.StochasticBandits.kurtKinfInfty κ ∧
        1 / Incognita.StochasticBandits.kurtKinfInfty κ < κ + 2) ∧
      (fun κ : ℝ ↦ 1 / Incognita.StochasticBandits.kurtKinfInfty κ - κ - 3 / 2) =O[Filter.atTop]
        (fun κ : ℝ ↦ 1 / κ) := by
  refine ⟨fun κ hκ ↦ kurtKinfInfty_bounds_aux hκ, Asymptotics.IsBigO.of_bound 10 ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 1] with κ hκ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / κ)]
  exact abs_inv_kurtKinfInfty_sub_le hκ

/-- [INC-P005, Lemma `lem:expansion`] For every `κ > 1`, `κ < 1/𝒦_∞(κ) < κ + 2`, and
`1/𝒦_∞(κ) = κ + 3/2 + O(1/κ)` as `κ → ∞`: the same claims as `prop:kinfty`(iv)
(`kinfInfty_bounds`). -/
theorem kinfInfty_expansion :
    (∀ κ : ℝ, 1 < κ →
      κ < 1 / Incognita.StochasticBandits.kurtKinfInfty κ ∧
        1 / Incognita.StochasticBandits.kurtKinfInfty κ < κ + 2) ∧
      (fun κ : ℝ ↦ 1 / Incognita.StochasticBandits.kurtKinfInfty κ - κ - 3 / 2) =O[Filter.atTop]
        (fun κ : ℝ ↦ 1 / κ) :=
  kinfInfty_bounds

end Incognita.P005
