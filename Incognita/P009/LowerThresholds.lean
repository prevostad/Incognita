/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Ranks

/-! # P009, `thm:lower`: the conditions on `T` and the arithmetic of the budget

The real analysis of the proofs of [INC-P009, Theorem `thm:lower`], in the variable `L = log T`.

* `eventually_dyadic_pow_le`: the number of dyadic blocks up to `a L^m` is `O(log L)`.
* `eventually_stage_conditions`, `eventually_explosion_gt`: the conditions (C0), (C1), (E2) and (E3)
  of the paper hold for `L` large.
* `eventually_budget_conditions`: so does its condition (E1).
* `exp_neg_budget_ge`, `stage_one_arith`: the arithmetic of the cost of stage 1.
-/

@[expose] public section

open Set Filter

namespace Incognita.P009

/-- The number of dyadic blocks up to `a L^m` is `O(log L)`: its fourth power is at most `L` for `L`
large. -/
lemma eventually_dyadic_pow_le {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ((⌊Real.logb 2 (a * L ^ m)⌋₊ : ℝ) + 1) ^ 4 ≤ L := by
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ho : (fun L : ℝ ↦ (|Real.log a| / Real.log 2 + 1) + m / Real.log 2 * Real.log L)
      =o[atTop] fun L ↦ L ^ (1 / 4 : ℝ) :=
    (Asymptotics.isLittleO_const_left.2 (Or.inr
      (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop h14)))).add
      ((isLittleO_log_rpow_atTop h14).const_mul_left _)
  filter_upwards [ho.bound one_pos, eventually_ge_atTop 1] with L hL hL1
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hL
  have h1 : (⌊Real.logb 2 (a * L ^ m)⌋₊ : ℝ) ≤ (|Real.log a| + m * Real.log L) / Real.log 2 := by
    refine (Nat.cast_le.2 (Nat.floor_le_floor ?_)).trans (Nat.floor_le (by positivity))
    rw [Real.logb, Real.log_mul ha.ne' (by positivity), Real.log_pow]
    gcongr
    exact le_abs_self _
  calc ((⌊Real.logb 2 (a * L ^ m)⌋₊ : ℝ) + 1) ^ 4 ≤ (L ^ (1 / 4 : ℝ)) ^ 4 := by
        gcongr
        refine le_trans ?_ hL
        rw [add_div] at h1
        linarith [mul_div_right_comm (m : ℝ) (Real.log L) (Real.log 2)]
    _ = L := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num

/-- A polynomial is eventually below an exponential, with a natural exponent. -/
lemma eventually_mul_pow_add_one_le_exp {b : ℝ} (hb : 0 < b) (C : ℝ) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, C * (L ^ n + 1) ≤ Real.exp (b * L) := by
  filter_upwards [BatchedBandits.eventually_mul_rpow_add_one_le_exp C n hb] with L hL
  rwa [Real.rpow_natCast] at hL

/-- The conditions (C0), (C1) and (E2) on `L = log T` of the two stages [INC-P009, proof of Theorem
`thm:lower`] hold for `L` large; (E2) is stated with `√T`, as in part (ii). `ℓ` is the paper's
`ℓ_r` and `k` its `K̄`. -/
lemma eventually_stage_conditions {r v w : ℝ} (hr : 0 < r) (hv : 0 < v) (hw : 0 < w) {k : ℝ}
    (hk : 0 ≤ k) (ℓ : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      (96 * r ≤ L ∧ ℓ ≤ L / 4 ∧ 16 * Real.exp 2 ≤ 4 * Real.exp 4 * L ^ 2 / (v * w ^ 2)) ∧
      (2 * ((⌊Real.logb 2 (4 * Real.exp 4 * L ^ 2 / (v * w ^ 2))⌋₊ : ℝ) + 1) ≤
          Real.exp (L / (256 * r)) ∧
        1.1 * (8 * r * (L / (16 * r) + 2) * Real.exp (-(L / (256 * r)))) +
          Real.exp (-(L / (256 * r))) * Real.log L ≤ Real.log 2) ∧
      2 * (16 * Real.exp 4 * L ^ 4 / (v * w ^ 2) + 1) * (L + k) ≤ Real.exp (L / 2) := by
  have hs : 0 < 1 / (256 * r) := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e1 : ∀ L : ℝ, 4 * Real.exp 4 * L ^ 2 / (v * w ^ 2) =
      4 * Real.exp 4 / (v * w ^ 2) * L ^ 2 := fun L ↦ by ring
  have e2 : ∀ L : ℝ, 16 * Real.exp 4 * L ^ 4 / (v * w ^ 2) =
      16 * Real.exp 4 / (v * w ^ 2) * L ^ 4 := fun L ↦ by ring
  simp only [e1, e2]
  have ha₁0 : 0 < 4 * Real.exp 4 / (v * w ^ 2) := by positivity
  have ha₂0 : 0 < 16 * Real.exp 4 / (v * w ^ 2) := by positivity
  generalize 4 * Real.exp 4 / (v * w ^ 2) = a₁ at ha₁0
  generalize 16 * Real.exp 4 / (v * w ^ 2) = a₂ at ha₂0
  filter_upwards [eventually_ge_atTop (96 * r), eventually_ge_atTop (4 * ℓ), eventually_ge_atTop 1,
    eventually_ge_atTop (16 * Real.exp 2 / a₁), eventually_dyadic_pow_le ha₁0 2,
    eventually_mul_pow_add_one_le_exp hs 2 1,
    eventually_mul_pow_add_one_le_exp hs ((18.6 + 17.6 * r) / Real.log 2) 1,
    eventually_mul_pow_add_one_le_exp one_half_pos (2 * (a₂ + 1) * (1 + k)) 5]
    with L h1 h2 h3 h4 h5 h7 h8 h9
  have hL0 : 0 < L := by linarith
  rw [pow_one, one_div_mul_eq_div] at h7 h8
  refine ⟨⟨h1, by linarith, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [div_le_iff₀ ha₁0] at h4
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ L * a₁)]
  · have hJ₁1 : (1 : ℝ) ≤ (⌊Real.logb 2 (a₁ * L ^ 2)⌋₊ : ℝ) + 1 :=
      le_add_of_nonneg_left (Nat.cast_nonneg _)
    have := (le_self_pow₀ hJ₁1 four_ne_zero).trans h5
    linarith
  · set x := Real.exp (L / (256 * r)) with hx
    have hx0 : 0 < x := Real.exp_pos _
    rw [Real.exp_neg, ← hx]
    have h12 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
    have h13 : 1.1 * (8 * r * (L / (16 * r) + 2)) + Real.log L ≤ (18.6 + 17.6 * r) * (L + 1) := by
      have : 8 * r * (L / (16 * r) + 2) = L / 2 + 16 * r := by field_simp; ring
      rw [this]
      nlinarith [mul_pos hr hL0]
    have h14 : (18.6 + 17.6 * r) * (L + 1) ≤ Real.log 2 * x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hl2] at h8
      linarith
    calc 1.1 * (8 * r * (L / (16 * r) + 2) * x⁻¹) + x⁻¹ * Real.log L
        = (1.1 * (8 * r * (L / (16 * r) + 2)) + Real.log L) * x⁻¹ := by ring
      _ ≤ Real.log 2 * x * x⁻¹ := by gcongr; exact h13.trans h14
      _ = Real.log 2 := by field_simp
  · have h12 : a₂ * L ^ 4 + 1 ≤ (a₂ + 1) * L ^ 4 := by linarith [one_le_pow₀ h3 (n := 4)]
    have h13 : L + k ≤ (1 + k) * L := by nlinarith
    calc 2 * (a₂ * L ^ 4 + 1) * (L + k) ≤ 2 * ((a₂ + 1) * L ^ 4) * ((1 + k) * L) := by gcongr
      _ = 2 * (a₂ + 1) * (1 + k) * L ^ 5 := by ring
      _ ≤ 2 * (a₂ + 1) * (1 + k) * (L ^ 5 + 1) := by gcongr; linarith
      _ ≤ _ := by rw [show L / 2 = 1 / 2 * L by ring]; exact h9

/-- The condition (E3) [INC-P009, proof of Theorem `thm:lower`]: for `L = log T` large, the cost of
the arm `1` given by `lem:explosion` exceeds `L + K̄ / L³` when its minimum is at least
`min {q L⁹, √T}`. `c` is the paper's `c_X`. -/
lemma eventually_explosion_gt {v w c q : ℝ} (hv : 0 < v) (hw : 0 < w) (hc : 0 < c) (hq : 0 < q)
    {k : ℝ} (hk : 0 ≤ k) :
    ∀ᶠ L : ℝ in atTop, L + k / L ^ 3 < c / (16 * Real.exp 4 *
      ((⌊Real.logb 2 (16 * Real.exp 4 * L ^ 4 / (v * w ^ 2))⌋₊ : ℝ) + 1) ^ 4) *
        L ^ (-7 / 2 : ℝ) * min (q * L ^ 9) √(Real.exp L) := by
  have e2 : ∀ L : ℝ, 16 * Real.exp 4 * L ^ 4 / (v * w ^ 2) =
      16 * Real.exp 4 / (v * w ^ 2) * L ^ 4 := fun L ↦ by ring
  have e3 : ∀ x : ℝ, c / (16 * Real.exp 4 * x) = c / (16 * Real.exp 4) / x := fun x ↦ by
    rw [div_div]
  simp only [e2, e3]
  have ha₂0 : 0 < 16 * Real.exp 4 / (v * w ^ 2) := by positivity
  have hc'0 : 0 < c / (16 * Real.exp 4) := by positivity
  generalize 16 * Real.exp 4 / (v * w ^ 2) = a₂ at ha₂0
  generalize c / (16 * Real.exp 4) = c' at hc'0
  filter_upwards [eventually_ge_atTop 1, eventually_dyadic_pow_le ha₂0 4,
    eventually_gt_atTop ((1 + k) / (c' * q)),
    eventually_mul_pow_add_one_le_exp one_half_pos ((1 + k) / c') 6] with L h3 h6 h10 h11
  have hL0 : 0 < L := by linarith
  have hJ0 : 0 < ((⌊Real.logb 2 (a₂ * L ^ 4)⌋₊ : ℝ) + 1) ^ 4 := by positivity
  generalize ((⌊Real.logb 2 (a₂ * L ^ 4)⌋₊ : ℝ) + 1) ^ 4 = J at h6 hJ0
  have h12 : L + k / L ^ 3 ≤ (1 + k) * L := by
    have : k / L ^ 3 ≤ k := div_le_self hk (one_le_pow₀ h3)
    nlinarith
  have h13 : c' / L ≤ c' / J := by gcongr
  have h14 : (L ^ 4)⁻¹ ≤ L ^ (-7 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le h3 (by norm_num)
  refine h12.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul h13 h14 (by positivity) (by positivity)) (by positivity)))
  rw [← Real.exp_half, show L / 2 = 1 / 2 * L by ring]
  rcases min_choice (q * L ^ 9) (Real.exp (1 / 2 * L)) with h | h <;> rw [h]
  · rw [div_lt_iff₀ (by positivity)] at h10
    calc (1 + k) * L < L * (c' * q) * L := by gcongr
      _ ≤ L * (c' * q) * L * L ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h3)
      _ = c' / L * (L ^ 4)⁻¹ * (q * L ^ 9) := by field_simp
  · rw [div_mul_eq_mul_div, div_le_iff₀ hc'0] at h11
    have h15 : (1 + k) * L ^ 6 < Real.exp (1 / 2 * L) * c' := by linarith
    calc (1 + k) * L = (1 + k) * L ^ 6 / L ^ 5 := by field_simp
      _ < Real.exp (1 / 2 * L) * c' / L ^ 5 := by gcongr
      _ = c' / L * (L ^ 4)⁻¹ * Real.exp (1 / 2 * L) := by field_simp

/-- The condition (E1) [INC-P009, proof of Theorem `thm:lower`(i)], and the size of `log log T`
needed in (E3): for `L = log T` large, the budget `L - (3/2) log L - log log L - d - η + ι` is in
`[L / 2, L - 1]` for every `η ∈ [0, 1]`. -/
lemma eventually_budget_conditions (d ι k : ℝ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ Real.log L ∧ k ≤ Real.log L ∧
      3 / 2 * Real.log L + Real.log (Real.log L) + d + 1 ≤ L / 2 + ι ∧
      ι + 1 ≤ 3 / 2 * Real.log L + Real.log (Real.log L) + d := by
  have h1 : Real.log =o[atTop] (id : ℝ → ℝ) := Real.isLittleO_log_id_atTop
  have h2 := ((h1.const_mul_left (3 / 2)).add
    ((h1.comp_tendsto Real.tendsto_log_atTop).trans h1)).add
      (Asymptotics.isLittleO_const_id_atTop (d + 1 - ι))
  filter_upwards [h2.bound one_half_pos, eventually_ge_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop k,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (ι + 1 - d)]
    with L h hL h3 h4 h5
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by exact hL)] at h
  have := (le_abs_self _).trans h
  simp only [Function.comp_apply, id_eq] at this h5
  exact ⟨h3, h4, by linarith, by linarith⟩

/-- [INC-P009, proof of Theorem `thm:lower`(i), "Three facts on the constants"] The budget
`B = log T - (3/2) log log T - log log log T - log D - η + ι` satisfies
`e^{-B} ≥ D e^{-ι} (log T)^{3/2} log log T / T`. -/
lemma exp_neg_budget_ge {T L D η ι B : ℝ} (hT : 0 < T) (hLT : L = Real.log T) (hL : 1 < L)
    (hD : 0 < D) (hη : 0 ≤ η)
    (hB : B = L - 3 / 2 * Real.log L - Real.log (Real.log L) - Real.log D - η + ι) :
    D * Real.exp (-ι) * (L * √L) * Real.log L / T ≤ Real.exp (-B) := by
  have hL0 : 0 < L := by linarith
  have hl : 0 < Real.log L := Real.log_pos hL
  have h32 : L * √L = Real.exp (3 / 2 * Real.log L) := by
    rw [show 3 / 2 * Real.log L = Real.log L + Real.log L / 2 by ring, Real.exp_add,
      Real.exp_log hL0, Real.exp_half, Real.exp_log hL0]
  have h1 : D * Real.exp (-ι) * (L * √L) * Real.log L / T =
      Real.exp (Real.log D + -ι + 3 / 2 * Real.log L + Real.log (Real.log L) - L) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hD, Real.exp_log hl,
      ← h32, hLT, Real.exp_log hT]
  rw [h1, Real.exp_le_exp, hB]
  linarith

/-- [INC-P009, proof of Theorem `thm:lower`(i), Step 1c] The arithmetic of the cost of stage 1:
`I (T / 2) P(E_x) ≥ 16 log log T`, with `C = c'_E(r)`. -/
lemma stage_one_arith {T L C v w ι B I p : ℝ} (hT : 0 < T) (hL : 1 < L) (hC : 0 < C)
    (hv : 0 < v) (hw : 0 < w) (hBL : L / 2 ≤ B)
    (hB : 8 / (C * v * w ^ 2 * Real.exp (-ι) / (64 * √2 * Real.exp 4)) * Real.exp (-ι) *
      (L * √L) * Real.log L / T ≤ Real.exp (-B))
    (hI : v * (w / (2 * Real.exp 2 * L)) ^ 2 / 2 ≤ I) (hp : C / 2 * √B * Real.exp (-B) ≤ p) :
    16 * Real.log L ≤ I * (T / 2 * p) := by
  have hL0 : 0 < L := by linarith
  have hl : 0 < Real.log L := Real.log_pos hL
  have h4 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have hsq : √L / √2 ≤ √B := by
    rw [← Real.sqrt_div hL0.le]
    exact Real.sqrt_le_sqrt hBL
  calc 16 * Real.log L = v * (w / (2 * Real.exp 2 * L)) ^ 2 / 2 * (T / 2 * (C / 2 * (√L / √2) *
        (8 / (C * v * w ^ 2 * Real.exp (-ι) / (64 * √2 * Real.exp 4)) * Real.exp (-ι) *
          (L * √L) * Real.log L / T))) := by
        rw [h4]
        field_simp
        rw [Real.sq_sqrt hL0.le]
        ring
    _ ≤ v * (w / (2 * Real.exp 2 * L)) ^ 2 / 2 * (T / 2 * (C / 2 * √B * Real.exp (-B))) := by
        gcongr
    _ ≤ I * (T / 2 * p) := by
        have : 0 ≤ I := le_trans (by positivity) hI
        gcongr

/-- [INC-P009, proof of Theorem `thm:lower`(i), Step 2] The first term of the minimum of
`lem:explosion` for the budget `B - 8 log log T`. -/
lemma mul_pow_le_mul_exp {T L D ι B : ℝ} (hT : 0 < T) (hL : 1 ≤ L) (hl : 1 ≤ Real.log L)
    (hD : 0 < D)
    (hB : D * Real.exp (-ι) * (L * √L) * Real.log L / T ≤ Real.exp (-B)) :
    D * Real.exp (-ι) * Real.exp (-1) * L ^ 9 ≤ T * Real.exp (-(B - 8 * Real.log L) - 1) := by
  have hL0 : 0 < L := by linarith
  have h3 : Real.exp (-(B - 8 * Real.log L) - 1) = Real.exp (-B) * L ^ 8 * Real.exp (-1) := by
    rw [show -(B - 8 * Real.log L) - 1 = -B + (8 : ℕ) * Real.log L + -1 by push_cast; ring,
      Real.exp_add, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hL0]
  have hs1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  rw [h3]
  calc D * Real.exp (-ι) * Real.exp (-1) * L ^ 9
      = D * Real.exp (-ι) * (L * 1) * 1 * L ^ 8 * Real.exp (-1) := by ring
    _ ≤ D * Real.exp (-ι) * (L * √L) * Real.log L * L ^ 8 * Real.exp (-1) := by gcongr
    _ = T * (D * Real.exp (-ι) * (L * √L) * Real.log L / T * L ^ 8 * Real.exp (-1)) := by
      field_simp
    _ ≤ T * (Real.exp (-B) * L ^ 8 * Real.exp (-1)) := by gcongr

end Incognita.P009
