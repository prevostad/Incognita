/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Grid
public import Incognita.BatchedBandits.HY.Ranks
public import Incognita.BatchedBandits.LogInequalities
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Dyadic margins and net bounds for HY when `x > 1`

Deterministic ingredients of Steps 0 and 4–6 of the proof of [INC-P000, Proposition `prop:dyA`]:
properties of the default dyadic margins `ω^dy_ℓ = 2^(-k_ℓ)`, the explicit exponential envelope of
`P(𝒜^c) + P(ℒ) + P(𝒰)` as a function of `y = L_ℓ`, the uniform bounds on the interior and
block-start sums, and block telescoping for the `𝒱, Π` part.

* `Grid.rpow_neg_quarter_le_hyOmega`, `Grid.pow_sixteen_le_logEnd_of_le_floor_logb`: Step 0,
  properties of `ω^dy`.
* `exp_neg_div_one_sub_le_rpow_mul_exp`, `ceil_add_one_le_mul_rpow_half`,
  `exp_neg_div_one_sub_le_rpow_quarter_exp`, `exists_const_mul_exp_neg_rpow_quarter`:
  Step 6, bounding the three deviation terms by `C e^(-c y^(1/4))`;
  `exp_neg_div_one_sub_le_rpow_quarter_exp_of_le`, the bound on `ℒ` and `𝒰` with the constant
  `C_R` of [INC-P000, Lemma `lem:tailA`].
* `Grid.sum_netSize_sub_mul_exp_neg_le`, `Grid.sum_block_starts_le`: Step 6, uniform bounds on
  the interior sum (via Lemma `lem:sums`(iii)–(iv)) and on the block-start sum.
* `sum_block_telescoping`: Step 5, telescoping on one constant-margin block for the `𝒱, Π` part.
-/

@[expose] public section

open Real Finset Filter

open scoped Topology

namespace Incognita.BatchedBandits

/-! ### Step 0: properties of `Grid.hyOmega` -/

namespace Grid

variable {K : ℕ} (g : Grid K)

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 0] For every `ℓ`,
`max(L_ℓ, 1)^(-1/4) ≤ ω^dy_ℓ`. -/
lemma rpow_neg_quarter_le_hyOmega (ℓ : ℕ) :
    max (g.logEnd ℓ) 1 ^ (-(1 / 4 : ℝ)) ≤ g.hyOmega ℓ := by
  set M := max (g.logEnd ℓ) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  have hkle : (⌊(1 / 4 : ℝ) * Real.logb 2 M⌋₊ : ℝ) ≤ (1 / 4 : ℝ) * Real.logb 2 M :=
    Nat.floor_le (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hM1))
  unfold hyOmega
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  calc M ^ (-(1 / 4 : ℝ)) = ((2 : ℝ) ^ Real.logb 2 M) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hMpos]
    _ = (2 : ℝ) ^ (-((1 / 4 : ℝ) * Real.logb 2 M)) := by
        rw [← Real.rpow_mul (by norm_num)]; ring_nf
    _ ≤ (2 : ℝ) ^ (-(⌊(1 / 4 : ℝ) * Real.logb 2 M⌋₊ : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hkle)

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 0] If `m ≥ 1` and
`m ≤ ⌊(1/4) log₂ max(L_ℓ, 1)⌋`, then `16^m ≤ L_ℓ`. -/
lemma pow_sixteen_le_logEnd_of_le_floor_logb {ℓ m : ℕ} (hm : 1 ≤ m)
    (h : m ≤ ⌊(1 / 4 : ℝ) * Real.logb 2 (max (g.logEnd ℓ) 1)⌋₊) :
    (16 : ℝ) ^ m ≤ g.logEnd ℓ := by
  set M := max (g.logEnd ℓ) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hmle : (m : ℝ) ≤ (1 / 4 : ℝ) * Real.logb 2 M := (Nat.cast_le.mpr h).trans
    (Nat.floor_le (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hM1)))
  have hpow : (16 : ℝ) ^ m ≤ M := by
    calc (16 : ℝ) ^ m = (2 : ℝ) ^ ((4 * m : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ Real.logb 2 M := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          push_cast; linarith)
      _ = M := Real.rpow_logb (by norm_num) (by norm_num) (lt_of_lt_of_le one_pos hM1)
  have hlt : 1 < M := (one_lt_pow₀ (by norm_num) (by omega)).trans_le hpow
  rcases le_total (g.logEnd ℓ) 1 with h1 | h1
  · rw [hM, max_eq_right h1] at hlt; exact absurd hlt (lt_irrefl 1)
  · rwa [hM, max_eq_left h1] at hpow

end Grid

/-! ### Step 6: pointwise bounds and exponential envelope -/

private lemma sq_mul_rpow_neg_half_le {y c₂ ε : ℝ} (hy0 : 0 < y) (hc₂ : 0 < c₂)
    (hε : c₂ * y ^ (-(1 / 4 : ℝ)) ≤ ε) : c₂ ^ 2 * y ^ (-(1 / 2 : ℝ)) ≤ ε ^ 2 := by
  calc c₂ ^ 2 * y ^ (-(1 / 2 : ℝ)) = (c₂ * y ^ (-(1 / 4 : ℝ))) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (y ^ _), ← Real.rpow_mul hy0.le]; norm_num
    _ ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hε 2

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 6, `𝒜^c`] For `y ≥ 1`, `c₂ > 0`, `xp > 0`,
`ε ≥ c₂ y^(-1/4)` and `U ≥ (y / xp³)²`:
`2 e^(-ε² U) / (1 - e^(-2ε²)) ≤ 2 (1 + 1/(2c₂²)) y^(1/2) e^(-(c₂²/xp⁶) y^(3/2))`. -/
lemma exp_neg_div_one_sub_le_rpow_mul_exp {y c₂ xp ε U : ℝ} (hy : 1 ≤ y) (hc₂ : 0 < c₂)
    (hxp : 0 < xp) (hε : c₂ * y ^ (-(1 / 4 : ℝ)) ≤ ε) (hU : (y / xp ^ 3) ^ 2 ≤ U) :
    2 * Real.exp (-(ε ^ 2 * U)) / (1 - Real.exp (-(2 * ε ^ 2))) ≤
      2 * (1 + 1 / (2 * c₂ ^ 2)) * y ^ (1 / 2 : ℝ) *
        Real.exp (-(c₂ ^ 2 / xp ^ 6 * y ^ (3 / 2 : ℝ))) := by
  have hy0 : 0 < y := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (mul_pos hc₂ (Real.rpow_pos_of_pos hy0 _)) hε
  have hε2 := sq_mul_rpow_neg_half_le hy0 hc₂ hε
  have h1y : 1 ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow hy (by norm_num)
  have hden0 : 0 < 1 - Real.exp (-(2 * ε ^ 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hε0]))
  have hden : 1 / (1 - Real.exp (-(2 * ε ^ 2))) ≤ (1 + 1 / (2 * c₂ ^ 2)) * y ^ (1 / 2 : ℝ) := by
    have h2 : 1 / (2 * ε ^ 2) ≤ 1 / (2 * c₂ ^ 2) * y ^ (1 / 2 : ℝ) := by
      refine (one_div_le_one_div_of_le (a := 2 * (c₂ ^ 2 * y ^ (-(1 / 2 : ℝ))))
        (by positivity) (by linarith)).trans_eq ?_
      rw [Real.rpow_neg hy0.le]; field_simp
    nlinarith [one_div_one_sub_exp_neg_le (show 0 < 2 * ε ^ 2 by positivity)]
  have hexp : c₂ ^ 2 / xp ^ 6 * y ^ (3 / 2 : ℝ) ≤ ε ^ 2 * U := by
    have hU' : (y / xp ^ 3) ^ 2 = y ^ (2 : ℝ) / xp ^ 6 := by
      rw [div_pow, ← pow_mul, Real.rpow_two]
    calc c₂ ^ 2 / xp ^ 6 * y ^ (3 / 2 : ℝ)
        = (c₂ ^ 2 * y ^ (-(1 / 2 : ℝ))) * (y ^ (2 : ℝ) / xp ^ 6) := by
          have : y ^ (-(1 / 2 : ℝ)) * y ^ (2 : ℝ) = y ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add hy0]; norm_num
          rw [← this]; ring
      _ ≤ ε ^ 2 * U := mul_le_mul hε2 (by rw [← hU']; exact hU) (by positivity) (by positivity)
  rw [div_eq_mul_inv, mul_assoc, ← one_div]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hexp)) hden
    (by positivity) (Real.exp_pos _).le) zero_le_two).trans_eq (by ring)

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 6, `n_g`] For `y ≥ 1`, `c₂ > 0`, `w > 0`,
`w ≤ 1 - μ`, `c₂ y^(-1/4) ≤ ε ≤ 4`:
`(⌈8 / (ε (1 - e^(-ε/4)) (1 - μ))⌉ + 1 : ℝ) ≤ (2 + 64 / (c₂² w)) y^(1/2)`. -/
lemma ceil_add_one_le_mul_rpow_half {y c₂ w μ ε : ℝ} (hy : 1 ≤ y) (hc₂ : 0 < c₂) (hw : 0 < w)
    (hμ : w ≤ 1 - μ) (hε : c₂ * y ^ (-(1 / 4 : ℝ)) ≤ ε) (hε4 : ε ≤ 4) :
    ((⌈8 / (ε * (1 - Real.exp (-(ε / 4))) * (1 - μ))⌉₊ + 1 : ℕ) : ℝ) ≤
      (2 + 64 / (c₂ ^ 2 * w)) * y ^ (1 / 2 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (mul_pos hc₂ (Real.rpow_pos_of_pos hy0 _)) hε
  have h1e : ε / 8 ≤ 1 - Real.exp (-(ε / 4)) := by
    have := min_div_two_le_one_sub_exp_neg (v := ε / 4) (by positivity)
    rw [min_eq_left (by linarith)] at this; linarith
  have hfrac : 8 / (ε * (1 - Real.exp (-(ε / 4))) * (1 - μ)) ≤
      64 / (c₂ ^ 2 * w) * y ^ (1 / 2 : ℝ) := by
    have hlow : ε ^ 2 * w / 8 ≤ ε * (1 - Real.exp (-(ε / 4))) * (1 - μ) := by
      calc ε ^ 2 * w / 8 = ε * (ε / 8) * w := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h1e hε0.le) hμ hw.le
            (mul_nonneg hε0.le (by linarith))
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (by positivity) hlow
    have h2 : 8 / (ε ^ 2 * w / 8) ≤ 64 / (c₂ ^ 2 * y ^ (-(1 / 2 : ℝ)) * w) := by
      rw [show 8 / (ε ^ 2 * w / 8) = 64 / (ε ^ 2 * w) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (sq_mul_rpow_neg_half_le hy0 hc₂ hε) hw.le)
    refine (h1.trans h2).trans_eq ?_
    rw [Real.rpow_neg hy0.le]; field_simp
  have h1y : 1 ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow hy (by norm_num)
  have hden : 0 < ε * (1 - Real.exp (-(ε / 4))) * (1 - μ) :=
    mul_pos (mul_pos hε0 (by linarith)) (by linarith)
  push_cast
  have hceil := (Nat.ceil_lt_add_one (by positivity :
    0 ≤ 8 / (ε * (1 - Real.exp (-(ε / 4))) * (1 - μ)))).le
  nlinarith

/-- [INC-P000, proof of Lemma `lem:tailA`, Step 3, `ℒ` and `𝒰`] For `y ≥ 1`, `c₂ > 0`, `κ₀ > 0`,
`xp > 0`, `μ ∈ [0, 1)` with `κ(μ) ≤ κ₀`, `c₂ y^(-1/4) ≤ ε ≤ 4`, `u ≥ y / (xp² κ₀)` and every
`C₆ ≥ κ₀ + |log (8 / c₂)| + 1`: with `C₁₀ = 1 + 2 C₆² / c₂²`, `b₁ = c₂² / (2 C₆² κ₀ xp²)` and
`ρ = ε² / (2 (κ(μ) - log (1 - e^(-ε/4)))²)`:
`e^(-ρ u) / (1 - e^(-ρ)) ≤ C₁₀ y^(3/4) e^(-b₁ y^(1/4))`. The paper's `C_R` is the least `C₆`
(by `(1/4) log y ≤ y^(1/8)`). -/
lemma exp_neg_div_one_sub_le_rpow_quarter_exp_of_le {y c₂ κ₀ xp μ ε u C₆ : ℝ} (hy : 1 ≤ y)
    (hc₂ : 0 < c₂) (hκ₀ : 0 < κ₀) (hxp : 0 < xp) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hκ : Real.log (1 / (1 - μ)) ≤ κ₀) (hε : c₂ * y ^ (-(1 / 4 : ℝ)) ≤ ε) (hε4 : ε ≤ 4)
    (hu : y / (xp ^ 2 * κ₀) ≤ u) (hC₆ : κ₀ + |Real.log (8 / c₂)| + 1 ≤ C₆) :
    Real.exp (-(ε ^ 2 / (2 * (Real.log (1 / (1 - μ)) -
        Real.log (1 - Real.exp (-(ε / 4)))) ^ 2) * u)) /
      (1 - Real.exp (-(ε ^ 2 / (2 * (Real.log (1 / (1 - μ)) -
        Real.log (1 - Real.exp (-(ε / 4)))) ^ 2)))) ≤
      (1 + 2 * C₆ ^ 2 / c₂ ^ 2) * y ^ (3 / 4 : ℝ) *
        Real.exp (-(c₂ ^ 2 / (2 * C₆ ^ 2 * κ₀ * xp ^ 2) * y ^ (1 / 4 : ℝ))) := by
  have hy0 : 0 < y := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (mul_pos hc₂ (Real.rpow_pos_of_pos hy0 _)) hε
  have hC₆pos : 0 < C₆ := by linarith [abs_nonneg (Real.log (8 / c₂))]
  set R := Real.log (1 / (1 - μ)) - Real.log (1 - Real.exp (-(ε / 4)))
  set ρ := ε ^ 2 / (2 * R ^ 2)
  have h1e : ε / 8 ≤ 1 - Real.exp (-(ε / 4)) := by
    have := min_div_two_le_one_sub_exp_neg (v := ε / 4) (by positivity)
    rw [min_eq_left (by linarith)] at this; linarith
  have hRpos : 0 < R := by
    have hκ0 : 0 ≤ Real.log (1 / (1 - μ)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    have hlogneg : Real.log (1 - Real.exp (-(ε / 4))) < 0 :=
      Real.log_neg (by linarith) (by linarith [Real.exp_pos (-(ε / 4))])
    linarith
  have hRle : R ≤ C₆ * y ^ (1 / 8 : ℝ) := by
    have h2 : 8 / ε ≤ 8 / c₂ * y ^ (1 / 4 : ℝ) := by
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hε).trans_eq ?_
      rw [Real.rpow_neg hy0.le]; field_simp
    have h4 : -Real.log (1 - Real.exp (-(ε / 4))) ≤
        Real.log (8 / c₂) + (1 / 4 : ℝ) * Real.log y := by
      calc -Real.log (1 - Real.exp (-(ε / 4))) ≤ -Real.log (ε / 8) :=
            neg_le_neg (Real.log_le_log (by positivity) h1e)
        _ = Real.log (8 / ε) := by rw [← Real.log_inv, inv_div]
        _ ≤ Real.log (8 / c₂ * y ^ (1 / 4 : ℝ)) := Real.log_le_log (by positivity) h2
        _ = Real.log (8 / c₂) + (1 / 4 : ℝ) * Real.log y := by
            rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hy0 _).ne', Real.log_rpow hy0]
    -- `(1/4) log y ≤ 4 (y^(1/16) - 1) ≤ y^(1/8)`
    have h5 : (1 / 4 : ℝ) * Real.log y ≤ y ^ (1 / 8 : ℝ) := by
      have h6 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 (1 / 16 : ℝ))
      rw [Real.log_rpow hy0] at h6
      have h8 : y ^ (1 / 8 : ℝ) = (y ^ (1 / 16 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
      rw [h8]; nlinarith [sq_nonneg (y ^ (1 / 16 : ℝ) - 2)]
    have h1y : 1 ≤ y ^ (1 / 8 : ℝ) := Real.one_le_rpow hy (by norm_num)
    nlinarith [le_abs_self (Real.log (8 / c₂)), abs_nonneg (Real.log (8 / c₂))]
  have hρpos : 0 < ρ := by positivity
  have hρlo : c₂ ^ 2 / (2 * C₆ ^ 2) * y ^ (-(3 / 4 : ℝ)) ≤ ρ := by
    have hR2 : R ^ 2 ≤ C₆ ^ 2 * y ^ (1 / 4 : ℝ) :=
      (pow_le_pow_left₀ hRpos.le hRle 2).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast (y ^ _), ← Real.rpow_mul hy0.le]; norm_num)
    calc c₂ ^ 2 / (2 * C₆ ^ 2) * y ^ (-(3 / 4 : ℝ))
        = c₂ ^ 2 * y ^ (-(1 / 2 : ℝ)) / (2 * (C₆ ^ 2 * y ^ (1 / 4 : ℝ))) := by
          have : y ^ (-(1 / 2 : ℝ)) / y ^ (1 / 4 : ℝ) = y ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_sub hy0]; norm_num
          rw [← this]; field_simp
      _ ≤ ε ^ 2 / (2 * R ^ 2) :=
          div_le_div₀ (by positivity) (sq_mul_rpow_neg_half_le hy0 hc₂ hε)
            (by positivity) (by linarith)
  have h1y : 1 ≤ y ^ (3 / 4 : ℝ) := Real.one_le_rpow hy (by norm_num)
  have hden0 : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden : 1 / (1 - Real.exp (-ρ)) ≤ (1 + 2 * C₆ ^ 2 / c₂ ^ 2) * y ^ (3 / 4 : ℝ) := by
    have h2 : 1 / ρ ≤ 2 * C₆ ^ 2 / c₂ ^ 2 * y ^ (3 / 4 : ℝ) := by
      refine (one_div_le_one_div_of_le (by positivity) hρlo).trans_eq ?_
      rw [Real.rpow_neg hy0.le]; field_simp
    nlinarith [one_div_one_sub_exp_neg_le hρpos]
  have hexp : c₂ ^ 2 / (2 * C₆ ^ 2 * κ₀ * xp ^ 2) * y ^ (1 / 4 : ℝ) ≤ ρ * u := by
    calc c₂ ^ 2 / (2 * C₆ ^ 2 * κ₀ * xp ^ 2) * y ^ (1 / 4 : ℝ)
        = (c₂ ^ 2 / (2 * C₆ ^ 2) * y ^ (-(3 / 4 : ℝ))) * (y / (xp ^ 2 * κ₀)) := by
          have : y ^ (-(3 / 4 : ℝ)) * y = y ^ (1 / 4 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one y]
            rw [← Real.rpow_add hy0]; norm_num
          rw [← this]; field_simp
      _ ≤ ρ * u := mul_le_mul hρlo hu (by positivity) hρpos.le
  rw [div_eq_mul_inv, ← one_div]
  exact (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hexp)) hden (by positivity)
    (Real.exp_pos _).le).trans_eq (by ring)

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 6, `ℒ` and `𝒰`] For `y ≥ 1`, `c₂ > 0`,
`κ₀ > 0`, `xp > 0`, `μ ∈ [0, 1)` with `κ(μ) ≤ κ₀`, `c₂ y^(-1/4) ≤ ε ≤ 4` and `u ≥ y / (xp² κ₀)`:
with `C₆ = κ₀ + |log (8 / c₂)| + 2`, `C₁₀ = 1 + 2 C₆² / c₂²`, `b₁ = c₂² / (2 C₆² κ₀ xp²)` and
`ρ = ε² / (2 (κ(μ) - log (1 - e^(-ε/4)))²)`:
`e^(-ρ u) / (1 - e^(-ρ)) ≤ C₁₀ y^(3/4) e^(-b₁ y^(1/4))`
(`exp_neg_div_one_sub_le_rpow_quarter_exp_of_le`). -/
lemma exp_neg_div_one_sub_le_rpow_quarter_exp {y c₂ κ₀ xp μ ε u : ℝ} (hy : 1 ≤ y) (hc₂ : 0 < c₂)
    (hκ₀ : 0 < κ₀) (hxp : 0 < xp) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hκ : Real.log (1 / (1 - μ)) ≤ κ₀) (hε : c₂ * y ^ (-(1 / 4 : ℝ)) ≤ ε) (hε4 : ε ≤ 4)
    (hu : y / (xp ^ 2 * κ₀) ≤ u) :
    Real.exp (-(ε ^ 2 / (2 * (Real.log (1 / (1 - μ)) -
        Real.log (1 - Real.exp (-(ε / 4)))) ^ 2) * u)) /
      (1 - Real.exp (-(ε ^ 2 / (2 * (Real.log (1 / (1 - μ)) -
        Real.log (1 - Real.exp (-(ε / 4)))) ^ 2)))) ≤
      (1 + 2 * (κ₀ + |Real.log (8 / c₂)| + 2) ^ 2 / c₂ ^ 2) * y ^ (3 / 4 : ℝ) *
        Real.exp (-(c₂ ^ 2 / (2 * (κ₀ + |Real.log (8 / c₂)| + 2) ^ 2 * κ₀ * xp ^ 2) *
          y ^ (1 / 4 : ℝ))) :=
  exp_neg_div_one_sub_le_rpow_quarter_exp_of_le hy hc₂ hκ₀ hxp hμ0 hμ1 hκ hε hε4 hu
    (by linarith)

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 6, envelope `Ψ`] For `A₁, A₂ ≥ 0` and
`a₁, b₁ > 0`, there exist `C ≥ 0` and `c > 0` such that every `y ≥ 1` has
`A₁ y^(1/2) e^(-a₁ y^(3/2)) + A₂ y^(5/4) e^(-b₁ y^(1/4)) ≤ C e^(-c y^(1/4))`. -/
lemma exists_const_mul_exp_neg_rpow_quarter {A₁ A₂ a₁ b₁ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ y : ℝ, 1 ≤ y →
      A₁ * y ^ (1 / 2 : ℝ) * Real.exp (-(a₁ * y ^ (3 / 2 : ℝ))) +
        A₂ * y ^ (5 / 4 : ℝ) * Real.exp (-(b₁ * y ^ (1 / 4 : ℝ))) ≤
          C * Real.exp (-(c * y ^ (1 / 4 : ℝ))) := by
  set c := min (a₁ / 2) (b₁ / 2)
  have hc0 : 0 < c := lt_min (by linarith) (by linarith)
  have hca : 2 * c ≤ a₁ := by linarith [min_le_left (a₁ / 2) (b₁ / 2)]
  have hcb : 2 * c ≤ b₁ := by linarith [min_le_right (a₁ / 2) (b₁ / 2)]
  refine ⟨A₁ * (2 / (c * Real.exp 1)) ^ (2 : ℝ) + A₂ * (5 / (c * Real.exp 1)) ^ (5 : ℝ),
    c, by positivity, hc0, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := by linarith
  set s := y ^ (1 / 4 : ℝ)
  have hs0 : 0 ≤ s := Real.rpow_nonneg hy0.le _
  have hstep : ∀ {p d : ℝ}, 0 < p → 2 * c * s ≤ d →
      s ^ p * Real.exp (-d) ≤ (p / (c * Real.exp 1)) ^ p * Real.exp (-(c * s)) := by
    intro p d hp hd
    have hexp : Real.exp (-d) ≤ Real.exp (-(c * s)) * Real.exp (-(c * s)) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith
    calc s ^ p * Real.exp (-d)
        ≤ (s ^ p * Real.exp (-(c * s))) * Real.exp (-(c * s)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ (p / (c * Real.exp 1)) ^ p * Real.exp (-(c * s)) :=
          mul_le_mul_of_nonneg_right (rpow_mul_exp_neg_mul_le hs0 hc0 hp) (Real.exp_pos _).le
  have h1 : y ^ (1 / 2 : ℝ) * Real.exp (-(a₁ * y ^ (3 / 2 : ℝ))) ≤
      (2 / (c * Real.exp 1)) ^ (2 : ℝ) * Real.exp (-(c * s)) := by
    rw [show y ^ (1 / 2 : ℝ) = s ^ (2 : ℝ) by rw [← Real.rpow_mul hy0.le]; norm_num]
    have h32 := Real.rpow_le_rpow_of_exponent_le hy (show (1 / 4 : ℝ) ≤ 3 / 2 by norm_num)
    exact hstep (by norm_num) (by nlinarith)
  have h2 : y ^ (5 / 4 : ℝ) * Real.exp (-(b₁ * s)) ≤
      (5 / (c * Real.exp 1)) ^ (5 : ℝ) * Real.exp (-(c * s)) := by
    rw [show y ^ (5 / 4 : ℝ) = s ^ (5 : ℝ) by rw [← Real.rpow_mul hy0.le]; norm_num]
    exact hstep (by norm_num) (by nlinarith)
  nlinarith

/-! ### Step 6: interior and block-start sums -/

namespace Grid

variable {K : ℕ} (g : Grid K)

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 6, interior sum] For `β > 0`, `C ≥ 0`,
`c > 0` and any `i₀, j`:
`∑_(i₀ < i ≤ j) (U_(i+4) - U_(i+3)) C e^(-c L_(i+3)^(1/4)) ≤ C (1 + Γ(4β + 1) c^(-4β))`,
by Lemma `lem:sums`(iv) and (iii). -/
lemma sum_netSize_sub_mul_exp_neg_le {β C c : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (hc : 0 < c)
    (i₀ j : ℕ) :
    ∑ i ∈ Finset.Ioc i₀ j, ((g.netSize β (i + 4) : ℝ) - g.netSize β (i + 3)) *
        (C * Real.exp (-(c * g.logEnd (i + 3) ^ (1 / 4 : ℝ)))) ≤
      C * (1 + Real.Gamma (4 * β + 1) * c ^ (-(4 * β))) := by
  rcases le_or_gt j i₀ with hji | hij
  · rw [Finset.Ioc_eq_empty_of_le hji, Finset.sum_empty]
    exact mul_nonneg hC (add_nonneg zero_le_one
      (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.rpow_nonneg hc.le _)))
  set ψ : ℝ → ℝ := fun y ↦ Real.exp (-(c * y ^ (1 / 4 : ℝ)))
  set lam : ℕ → ℝ := fun i ↦ if i ≤ i₀ then 0 else g.logEnd (i + 3) ^ β
  have hlam0 : lam (i₀ + 1 - 1) = 0 := by simp [lam]
  have hlam_mono : MonotoneOn lam (Set.Icc (i₀ + 1 - 1) j) := fun a _ b _ hab ↦ by
    simp only [lam]; split_ifs with ha hb hb
    · exact le_rfl
    · exact Real.rpow_nonneg (g.logEnd_nonneg _) _
    · omega
    · exact Real.rpow_le_rpow (g.logEnd_nonneg _) (g.logEnd_monotone (by omega)) hβ.le
  have hψ_anti : AntitoneOn ψ (Set.Ici 0) := fun x hx y _ hxy ↦
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx hxy (by norm_num)) hc.le))
  have hsub : ∑ i ∈ Finset.Ioc i₀ j, ((g.netSize β (i + 4) : ℝ) - g.netSize β (i + 3)) *
        (C * ψ (g.logEnd (i + 3))) ≤
      C * ∑ i ∈ Finset.Icc (i₀ + 1) j,
        (((⌈lam i⌉₊ : ℕ) : ℝ) - ⌈lam (i - 1)⌉₊) * ψ (lam i ^ (1 / β)) := by
    rw [Finset.mul_sum, show Finset.Ioc i₀ j = Finset.Icc (i₀ + 1) j by
      ext i; simp [Finset.mem_Ioc, Finset.mem_Icc]]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have hli : lam i = g.logEnd (i + 3) ^ β := by simp [lam, show ¬ i ≤ i₀ by omega]
    have hU1 : g.netSize β (i + 4) = ⌈lam i⌉₊ := by
      rw [hli, show i + 4 = i + 3 + 1 by omega, g.netSize_succ β (by omega)]
    have hU0 : (⌈lam (i - 1)⌉₊ : ℝ) ≤ g.netSize β (i + 3) := by
      simp only [lam]; split_ifs
      · simp
      · rw [show i + 3 = i - 1 + 3 + 1 by omega, g.netSize_succ β (by omega)]
    have hpow : lam i ^ (1 / β) = g.logEnd (i + 3) := by
      rw [hli, ← Real.rpow_mul (g.logEnd_nonneg _), mul_one_div_cancel hβ.ne', Real.rpow_one]
    rw [hU1, hpow]
    have h1 : ((⌈lam i⌉₊ : ℝ) - g.netSize β (i + 3)) ≤ (⌈lam i⌉₊ : ℝ) - ⌈lam (i - 1)⌉₊ := by
      linarith
    have h2 : 0 ≤ C * ψ (g.logEnd (i + 3)) := mul_nonneg hC (Real.exp_pos _).le
    nlinarith
  refine hsub.trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine (sum_ceil_sub_mul_le (show i₀ + 1 ≤ j by omega) hlam0 hlam_mono hβ hψ_anti).trans ?_
  set f : ℝ → ℝ := fun s ↦ Real.exp (-c * s ^ (1 / (4 * β)))
  have hfeq : ∀ n : ℕ, ψ ((n : ℝ) ^ (1 / β)) = f n := fun n ↦ by
    simp only [ψ, f, ← Real.rpow_mul (Nat.cast_nonneg n), neg_mul]; congr 3; field_simp
  simp_rw [hfeq]
  have hf_anti : AntitoneOn f (Set.Ici 0) := fun x hx y _ hxy ↦ by
    simp only [f, neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx hxy (by positivity)) hc.le))
  have hfi : MeasureTheory.IntegrableOn f (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / (4 * β)) (s := 0) (by norm_num)
      (by positivity) hc).congr_fun (fun s _ ↦ by simp [f]) measurableSet_Ioi
  refine (sum_range_le_add_integral (fun _ _ ↦ (Real.exp_pos _).le) hf_anti hfi _).trans_eq ?_
  rw [integral_exp_neg_mul_rpow_inv hc (by positivity),
    Real.zero_rpow (show (1 / (4 * β) : ℝ) ≠ 0 by positivity), mul_zero, Real.exp_zero]

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 6, block starts] For `β > 0`, `C ≥ 0`, `c > 0`,
a finite set `S` of block indices and start indices `α : ℕ → ℕ` such that every `m ∈ S` with
`1 ≤ m` has `16^m ≤ L_(α m + 3)`:
`∑ m ∈ S, U_(α m + 4) C e^(-c L_(α m + 3)^(1/4)) ≤ C (1 + (8β / (c e))^(4β)) / (1 - e^(-c/2))`. -/
lemma sum_block_starts_le {β C c : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (hc : 0 < c)
    (S : Finset ℕ) (α : ℕ → ℕ) (hα : ∀ m ∈ S, 1 ≤ m → (16 : ℝ) ^ m ≤ g.logEnd (α m + 3)) :
    ∑ m ∈ S, (g.netSize β (α m + 4) : ℝ) *
        (C * Real.exp (-(c * g.logEnd (α m + 3) ^ (1 / 4 : ℝ)))) ≤
      C * (1 + (4 * β / (c / 2 * Real.exp 1)) ^ (4 * β)) / (1 - Real.exp (-(c / 2))) := by
  set Cχ := C * (1 + (4 * β / (c / 2 * Real.exp 1)) ^ (4 * β))
  have hCχ0 : 0 ≤ Cχ := by positivity
  set q := Real.exp (-(c / 2))
  have hq0 : 0 < q := Real.exp_pos _
  have hterm : ∀ m ∈ S, (g.netSize β (α m + 4) : ℝ) *
      (C * Real.exp (-(c * g.logEnd (α m + 3) ^ (1 / 4 : ℝ)))) ≤ Cχ * q ^ m := by
    intro m hm
    set y := g.logEnd (α m + 3)
    have hy0 : 0 ≤ y := g.logEnd_nonneg _
    set s := y ^ (1 / 4 : ℝ)
    have hs0 : 0 ≤ s := Real.rpow_nonneg hy0 _
    have hU : (g.netSize β (α m + 4) : ℝ) ≤ 1 + s ^ (4 * β) := by
      rw [show α m + 4 = α m + 3 + 1 by omega, g.netSize_succ β (by omega),
        show s ^ (4 * β) = y ^ β by rw [← Real.rpow_mul hy0]; congr 1; ring]
      linarith [(Nat.ceil_lt_add_one (Real.rpow_nonneg hy0 β)).le]
    have hbd : (1 + s ^ (4 * β)) * Real.exp (-(c / 2 * s)) ≤
        1 + (4 * β / (c / 2 * Real.exp 1)) ^ (4 * β) := by
      rw [add_mul, one_mul]
      linarith [Real.exp_le_one_iff.mpr (show -(c / 2 * s) ≤ 0 by nlinarith),
        rpow_mul_exp_neg_mul_le hs0 (show 0 < c / 2 by linarith) (show 0 < 4 * β by positivity)]
    have hms : (m : ℝ) ≤ s := by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · simpa using hs0
      · have h2m : (2 : ℝ) ^ m ≤ s := by
          calc (2 : ℝ) ^ m = ((16 : ℝ) ^ m) ^ (1 / 4 : ℝ) := by
                rw [show (16 : ℝ) ^ m = (2 : ℝ) ^ ((4 * m : ℕ) : ℝ) by
                  rw [Real.rpow_natCast, pow_mul]; norm_num,
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
                congr 1; push_cast; ring
            _ ≤ s := Real.rpow_le_rpow (by positivity) (hα m hm hm1) (by norm_num)
        exact (show (m : ℝ) ≤ (2 : ℝ) ^ m by
          exact_mod_cast (Nat.lt_two_pow_self (n := m)).le).trans h2m
    have hqm : Real.exp (-(c / 2 * s)) ≤ q ^ m := by
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]; nlinarith
    have hsplit : Real.exp (-(c * s)) = Real.exp (-(c / 2 * s)) * Real.exp (-(c / 2 * s)) := by
      rw [← Real.exp_add]; ring_nf
    calc (g.netSize β (α m + 4) : ℝ) * (C * Real.exp (-(c * s)))
        ≤ (1 + s ^ (4 * β)) * (C * Real.exp (-(c * s))) :=
          mul_le_mul_of_nonneg_right hU (by positivity)
      _ = C * ((1 + s ^ (4 * β)) * Real.exp (-(c / 2 * s))) * Real.exp (-(c / 2 * s)) := by
          rw [hsplit]; ring
      _ ≤ Cχ * q ^ m :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbd hC) hqm (Real.exp_pos _).le hCχ0
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun _ _ ↦ pow_nonneg hq0.le _)
    (hasSum_geometric_of_lt_one hq0.le (Real.exp_lt_one_iff.mpr (by linarith)))) hCχ0

end Grid

/-! ### Step 5: block telescoping -/

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 5, telescoping on one block] For real sequences
`v`, `p` and `α, α' : ℕ`:
`v α (∑_(α ≤ i' ≤ α') p i') + ∑_(α < l ≤ α') (v l - v (l - 1)) (∑_(l ≤ i' ≤ α') p i')
  = ∑_(α ≤ i' ≤ α') v i' p i'`. -/
lemma sum_block_telescoping {v p : ℕ → ℝ} (α α' : ℕ) :
    v α * (∑ i' ∈ Finset.Icc α α', p i') +
      ∑ l ∈ Finset.Ioc α α', (v l - v (l - 1)) * (∑ i' ∈ Finset.Icc l α', p i') =
      ∑ i' ∈ Finset.Icc α α', v i' * p i' := by
  rcases le_or_gt α α' with hα | hα
  · induction α', hα using Nat.le_induction with
    | base => simp
    | succ α' hα ih =>
      have hsplit : ∀ l, l ≤ α' →
          ∑ i' ∈ Finset.Icc l (α' + 1), p i' =
            (∑ i' ∈ Finset.Icc l α', p i') + p (α' + 1) := fun l hl2 ↦ by
        rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp),
          add_comm]
      rw [hsplit α hα, Finset.sum_Ioc_succ_top hα, Nat.add_sub_cancel, Finset.Icc_self,
        Finset.sum_singleton]
      have hsum : ∑ l ∈ Finset.Ioc α α', (v l - v (l - 1)) * ∑ i' ∈ Finset.Icc l (α' + 1), p i' =
          (∑ l ∈ Finset.Ioc α α', (v l - v (l - 1)) * ∑ i' ∈ Finset.Icc l α', p i') +
            (v α' - v α) * p (α' + 1) := by
        rw [Finset.sum_congr rfl fun l hl ↦ by rw [hsplit l (Finset.mem_Ioc.mp hl).2, mul_add],
          Finset.sum_add_distrib, ← Finset.sum_mul, sum_Ioc_sub_pred hα]
      rw [hsum, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp)]
      linarith
  · simp [Finset.Icc_eq_empty_of_lt hα, Finset.Ioc_eq_empty_of_le hα.le]

end Incognita.BatchedBandits
