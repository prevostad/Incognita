/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # P009, `lem:mixture`, last sentence: the constants of the Gaussian family

The numerical bounds `c_E(1) ≥ 2.5 · 10⁻⁵` and `c'_E(1) ≥ 4.0 · 10⁻⁹` of [INC-P009, Lemma
`lem:mixture`], from Mathlib's bounds on `e` (`Real.exp_one_lt_d9`) and `π` (`Real.pi_lt_d4`) and
the Taylor bound `Real.exp_bound'` for `e^{0.18}`:

* `exp_eight_point_five_le`: `e^{8.5} ≤ 4915`, so `c_E(1) = 3 e^{-8.5} / (9.6 √(2π))` is at least
  `3 / (4915 · 9.6 · 2.5067)`;
* `exp_fifteen_point_one_eight_le`: `e^{15.18} ≤ 3914000`, and `rpow_one_point_one_le`:
  `3^{1.1} ≤ 3.3486`, so `c'_E(1) = 0.0526 e^{-15.18} / 3^{1.1}` is at least
  `0.0526 / (3914000 · 3.3486)`.
-/

@[expose] public section

open Real

namespace Incognita.P009

/-- `e^{8.5} ≤ 4915`, from `e^{17} = e^{8.5 · 2}` and `e < 2.7182818286`. -/
lemma exp_eight_point_five_le : exp 8.5 ≤ 4915 := by
  have h : exp 8.5 ^ 2 = exp 1 ^ 17 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
  have h1 : exp 1 ^ 17 ≤ 2.7182818286 ^ 17 :=
    pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 17
  refine (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (two_ne_zero)).1 ?_
  rw [h]
  exact h1.trans (by norm_num)

/-- `e^{0.18} ≤ 1.1973`, by the Taylor bound `Real.exp_bound'` with four terms. -/
lemma exp_zero_point_one_eight_le : exp 0.18 ≤ 1.1973 := by
  refine (exp_bound' (x := 0.18) (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- `e^{15.18} ≤ 3914000`: `e^{15.18} = e^{15} e^{0.18}`, `e < 2.7182818286` and
`e^{0.18} ≤ 1.1973`. -/
lemma exp_fifteen_point_one_eight_le : exp 15.18 ≤ 3914000 := by
  have h : exp 15.18 = exp 1 ^ 15 * exp 0.18 := by
    rw [← exp_natCast_mul, ← exp_add]; norm_num
  have h1 : exp 1 ^ 15 ≤ 2.7182818286 ^ 15 :=
    pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 15
  rw [h]
  calc exp 1 ^ 15 * exp 0.18 ≤ 2.7182818286 ^ 15 * 1.1973 :=
        mul_le_mul h1 exp_zero_point_one_eight_le (exp_pos _).le (by positivity)
    _ ≤ 3914000 := by norm_num

/-- `3^{1.1} ≤ 3.3486`, from `(3^{1.1})^{10} = 3^{11} ≤ 3.3486^{10}`. -/
lemma rpow_one_point_one_le : (3 : ℝ) ^ (1.1 : ℝ) ≤ 3.3486 := by
  have h : ((3 : ℝ) ^ (1.1 : ℝ)) ^ 10 = 3 ^ 11 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (10 : ℕ) ≠ 0)).1 ?_
  rw [h]
  norm_num

/-- **[INC-P009, Lemma `lem:mixture`, last sentence]**: `c_E(1) ≥ 2.5 · 10⁻⁵` and
`c'_E(1) ≥ 4.0 · 10⁻⁹`, where `c_E(r) = κ₀ e^{-5r} / √r`, `κ₀ = 3 e^{-3.5} / (4 · 2.4 · √(2π))` and
`c'_E(r) = 0.0526 e^{-10.98 - 4.2r} / (r (1 + 2r)^{1.1})`. -/
theorem mixture_constants_gaussian :
    let r : ℝ := 1
    let κ₀ := 3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi))
    let cE := κ₀ * Real.exp (-(5 * r)) / √r
    let cE' := 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ))
    2.5e-5 ≤ cE ∧ 4.0e-9 ≤ cE' := by
  intro r κ₀ cE cE'
  constructor
  · have hsqrt : √(2 * π) ≤ 2.5067 := by
      rw [sqrt_le_left (by norm_num)]
      nlinarith [pi_lt_d4]
    have hs : 0 < √(2 * π) := sqrt_pos.2 (by positivity)
    have he : cE = 3 / (4 * 2.4 * √(2 * π) * exp 8.5) := by
      simp only [cE, κ₀, r, sqrt_one, div_one, mul_one]
      rw [show (8.5 : ℝ) = 3.5 + 5 by norm_num, exp_add, exp_neg, exp_neg]
      field_simp
    rw [he, le_div_iff₀ (by positivity)]
    calc 2.5e-5 * (4 * 2.4 * √(2 * π) * exp 8.5) ≤ 2.5e-5 * (4 * 2.4 * 2.5067 * 4915) := by
          gcongr
          exact exp_eight_point_five_le
      _ ≤ 3 := by norm_num
  · have he : cE' = 0.0526 / (exp 15.18 * 3 ^ (1.1 : ℝ)) := by
      simp only [cE', r, one_mul, mul_one]
      rw [show (-10.98 - 4.2 : ℝ) = -15.18 by norm_num, exp_neg]
      norm_num
      field_simp
    rw [he, le_div_iff₀ (by positivity)]
    calc 4.0e-9 * (exp 15.18 * 3 ^ (1.1 : ℝ)) ≤ 4.0e-9 * (3914000 * 3.3486) := by
          gcongr
          · exact exp_fifteen_point_one_eight_le
          · exact rpow_one_point_one_le
      _ ≤ 0.0526 := by norm_num

end Incognita.P009
