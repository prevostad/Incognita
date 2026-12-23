/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.MixtureConstants

/-! # P009, `thm:lower`(i): the constant of the Gaussian family

Proof of the frozen statement `lower_constant_gaussian` [INC-P009, Theorem `thm:lower`(i), last
sentence], with exactly its type: `C_LB ≤ 31` for the Gaussian family with `w₀ = 1`. It follows from
`c'_E(1) ≥ 4.0 · 10⁻⁹` (`mixture_constants_gaussian`) and `e > 2.718`: `8 / c₁ ≤ e^{31}` reduces to
`512 √2 ≤ 4.0 · 10⁻⁹ e^{26}`.
-/

@[expose] public section

/-- [INC-P009, Theorem `thm:lower`(i), last sentence] Proof of the frozen statement
`Incognita.Statements.P009.lower_constant_gaussian`: `C_LB = log (8 / c₁) ≤ 31` at
`v₋ = v₊ = w₀ = 1`. -/
theorem Incognita.P009.lower_constant_gaussian :
    let vm : ℝ := 1
    let vp : ℝ := 1
    let w₀ : ℝ := 1
    let r := vp / vm
    let ι₀ := vp * w₀ ^ 2 / 2
    let cE' := 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ))
    let c₁ := cE' * vm * w₀ ^ 2 * Real.exp (-ι₀) / (64 * √2 * Real.exp 4)
    Real.log (8 / c₁) ≤ 31 := by
  intro vm vp w₀ r ι₀ cE' c₁
  have hr : r = 1 := div_one _
  have hcE : 4.0e-9 ≤ cE' := by
    simp only [cE', hr]
    exact mixture_constants_gaussian.2
  have hcE0 : 0 < cE' := lt_of_lt_of_le (by norm_num) hcE
  have hsqrt : √2 ≤ 1.4143 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h26 : (1.95e11 : ℝ) ≤ Real.exp 26 := by
    calc (1.95e11 : ℝ) ≤ 2.718 ^ 26 := by norm_num
      _ ≤ Real.exp 1 ^ 26 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = Real.exp 26 := by rw [← Real.exp_natCast_mul]; norm_num
  have hc₁ : 8 / c₁ = 512 * √2 * Real.exp 4.5 / cE' := by
    simp only [c₁, ι₀, vm, vp, w₀]
    rw [show (4.5 : ℝ) = 4 + 1 / 2 by norm_num, Real.exp_add, Real.exp_neg]
    norm_num
    field_simp
    norm_num
  have h31 : Real.exp 31 = Real.exp 4.5 * (Real.exp 26 * Real.exp 0.5) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h05 : 1 ≤ Real.exp 0.5 := Real.one_le_exp (by norm_num)
  rw [Real.log_le_iff_le_exp (by rw [hc₁]; positivity), hc₁, div_le_iff₀ hcE0, h31]
  have h1 : 512 * √2 ≤ Real.exp 26 * Real.exp 0.5 * cE' := by
    calc 512 * √2 ≤ 1.95e11 * 1 * 4.0e-9 := by linarith
      _ ≤ Real.exp 26 * Real.exp 0.5 * cE' := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos 4.5).le]
