/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # P009, `lem:mills`(b): a majorant of the truncated exponential by Fejér kernels

The proof of [INC-P009, Lemma `lem:mills`(b)] in Lean does not use the Berry–Esseen inequality: the
Laplace transform of the undershoot is bounded directly by the characteristic function, through a
sum of translates of the Fejér kernel `sinc²` that is above `y ↦ e^{g y} 1{y ≤ 0}`. This file
contains the inequalities of one real variable:

* `cos_le_one_sub_add_cube`: `cos x ≤ 1 - x² / 2 + |x|³ / 10`;
* `rpow_le_sinc_sq_add`: `q^x ≤ 1.2 (sinc² (0.91 π x) + q sinc² (0.91 π (1 - x)))` for `x ∈ [0, 1]`
  and `q > 0`;
* `exp_mul_le_tsum_sinc_sq`: the majorant, for the kernels `y ↦ sinc² (τ (y + m h) / 2)`, `m ∈ ℕ`,
  of spacing `h = 1.82 π / τ`.

The spacing `0.91` (in units of the zeros of the kernel) and the factor `1.2` are chosen so that the
final constant is below that of the paper (`Incognita.P009.integral_exp_undershoot_le`).
-/

@[expose] public section

open Real

namespace Incognita.P009

section Taylor

/-- A function that is non-negative at `0` and has a non-negative derivative on `[0, ∞)` is
non-negative on `[0, ∞)`. -/
lemma nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    exact hf' y (le_of_lt hy)
  exact h0.trans (hmono Set.self_mem_Ici hx hx)

private lemma cos_le_taylor_four {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := nonneg_of_hasDerivAt (f := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x)
    (f' := fun x ↦ sin x - (x - x ^ 3 / 6)) (by simp) (fun y ↦ by
      convert! ((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y) using 1
      norm_num; ring) (fun y hy ↦ sub_nonneg.mpr (sin_ge_sub_cube hy)) hx
  simpa using this

private lemma sin_le_taylor_five {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := nonneg_of_hasDerivAt (f := fun x ↦ x - x ^ 3 / 6 + x ^ 5 / 120 - sin x)
    (f' := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x) (by simp) (fun y ↦ by
      convert! (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y) using 1
      norm_num; ring) (fun y hy ↦ sub_nonneg.mpr (cos_le_taylor_four hy)) hx
  simpa using this

private lemma taylor_six_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have := nonneg_of_hasDerivAt (f := fun x ↦ cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (f' := fun x ↦ x - x ^ 3 / 6 + x ^ 5 / 120 - sin x) (by simp) (fun y ↦ by
      convert! (hasDerivAt_cos y).sub ((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 y).div_const 24) |>.sub ((hasDerivAt_pow 6 y).div_const 720)) using 1
      norm_num; ring) (fun y hy ↦ sub_nonneg.mpr (sin_le_taylor_five hy)) hx
  simpa using this

private lemma taylor_seven_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have := nonneg_of_hasDerivAt (f := fun x ↦ sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (f' := fun x ↦ cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) (by simp) (fun y ↦ by
      convert! (hasDerivAt_sin y).sub (((hasDerivAt_id y).sub
        ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120) |>.sub ((hasDerivAt_pow 7 y).div_const 5040)) using 1
      norm_num; ring) (fun y hy ↦ sub_nonneg.mpr (taylor_six_le_cos hy)) hx
  simpa using this

/-- `cos x ≤ 1 - x² / 2 + |x|³ / 10`: by the Taylor bound `1 - x² / 2 + x⁴ / 24` for `|x| ≤ 2.4`,
and by `cos x ≤ -1 + (|x| - π)² / 2` beyond. -/
lemma cos_le_one_sub_add_cube (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + |x| ^ 3 / 10 := by
  rw [← cos_abs, ← sq_abs]
  have hx := abs_nonneg x
  generalize |x| = y at hx ⊢
  rcases le_total y (12 / 5) with h | h
  · refine (cos_le_taylor_four hx).trans ?_
    nlinarith [mul_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr h)]
  · have h1 := one_sub_sq_div_two_le_cos (x := y - π)
    rw [cos_sub_pi] at h1
    have h2 := pi_gt_d4
    have h3 := pi_lt_d4
    -- `y³ / 10 - y² + π y + 2 - π² / 2 ≥ 0`
    have h4 : 0 ≤ (y - 4.13) ^ 2 * (y + 8.26 - 10) := by
      apply mul_nonneg (sq_nonneg _)
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h2.le) (sub_nonneg.mpr h)]

/-- `sinc y ≥ 1 - U² / 6 + U⁴ / 120 - U⁶ / 5040` for `0 ≤ y ≤ U ≤ 2.86` (the Taylor polynomial of
`sinc` is decreasing there). -/
private lemma taylor_le_sinc {y U : ℝ} (hy : 0 ≤ y) (hyU : y ≤ U) (hU : U ≤ 2.86) :
    1 - U ^ 2 / 6 + U ^ 4 / 120 - U ^ 6 / 5040 ≤ sinc y := by
  have hu : y ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hy hyU 2
  have hu0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hU2 : U ^ 2 ≤ 8.2 := by nlinarith [hy.trans hyU]
  have h1 : 1 - U ^ 2 / 6 + U ^ 4 / 120 - U ^ 6 / 5040 ≤
      1 - y ^ 2 / 6 + y ^ 4 / 120 - y ^ 6 / 5040 := by
    have h2 : 0 ≤ (U ^ 2 - y ^ 2) * (1 / 6 - (y ^ 2 + U ^ 2) / 120 +
        ((y ^ 2) ^ 2 + y ^ 2 * U ^ 2 + (U ^ 2) ^ 2) / 5040) :=
      mul_nonneg (sub_nonneg.mpr hu) (by nlinarith [mul_nonneg hu0 (hu0.trans hu)])
    linarith
  refine h1.trans ?_
  rcases hy.eq_or_lt with rfl | hy'
  · simp
  · rw [sinc_of_ne_zero hy'.ne', le_div_iff₀ hy']
    linarith [taylor_seven_le_sin hy]

end Taylor

section TwoTerms

/-- `(1 - x) · 57/50 ≤ 1.2 sinc² (0.91 π x)` on `[0, 1/2]`. -/
private lemma sinc_sq_first {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    (1 - x) * (57 / 50) ≤ 1.2 * sinc (0.91 * π * x) ^ 2 := by
  have h3 := pi_lt_d4
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / 2 - x := ⟨_, rfl⟩
  have hs : 0 ≤ y := by linarith
  have h := taylor_le_sinc (y := 0.91 * π * x) (U := 2.86 * x) (by positivity)
    (by nlinarith) (by linarith)
  have hL : 998 / 1000 - 126 / 1000 * x - 98 / 100 * x ^ 2 ≤ sinc (0.91 * π * x) := by
    refine le_trans (sub_nonneg.mp ?_) h
    have : 1 - (2.86 * x) ^ 2 / 6 + (2.86 * x) ^ 4 / 120 - (2.86 * x) ^ 6 / 5040 -
        (998 / 1000 - 126 / 1000 * x - 98 / 100 * x ^ 2) =
        16 / 125 * y ^ 6 + 24 / 5 * x * y ^ 5 + 29902 / 1875 * x ^ 2 * y ^ 4 +
        34408 / 1875 * x ^ 3 * y ^ 3 + 1439361601 / 187500000 * x ^ 4 * y ^ 2 +
        26853867 / 31250000 * x ^ 5 * y + 11760885841151 / 78750000000000 * x ^ 6 := by
      rw [hy]; ring
    rw [this]
    positivity
  have hq : (1 - x) * (19 / 20) ≤ (998 / 1000 - 126 / 1000 * x - 98 / 100 * x ^ 2) ^ 2 := by
    refine sub_nonneg.mp ?_
    have : (998 / 1000 - 126 / 1000 * x - 98 / 100 * x ^ 2) ^ 2 - (1 - x) * (19 / 20) =
        11501 / 15625 * y ^ 4 + 133317 / 15625 * x * y ^ 3 + 838729 / 62500 * x ^ 2 * y ^ 2 +
        14627 / 3125 * x ^ 3 * y + 11 / 625 * x ^ 4 := by rw [hy]; ring
    rw [this]
    positivity
  have h0 : 0 ≤ 998 / 1000 - 126 / 1000 * x - 98 / 100 * x ^ 2 := by nlinarith
  linarith [pow_le_pow_left₀ h0 hL 2]

/-- `x (50/57)^{(1 - x) / x} ≤ 1.2 sinc² (0.91 π (1 - x))` on `(0, 1/2]`. -/
private lemma sinc_sq_second {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 2) :
    x * (50 / 57 : ℝ) ^ ((1 - x) / x) ≤ 1.2 * sinc (0.91 * π * (1 - x)) ^ 2 := by
  have h3 := pi_lt_d4
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / 2 - x := ⟨_, rfl⟩
  have hs : 0 ≤ y := by linarith
  have hs1 : 0 < 1 - x := by linarith
  have h := taylor_le_sinc (y := 0.91 * π * (1 - x)) (U := 2.86 * (1 - x)) (by positivity)
    (by nlinarith) (by linarith)
  have hL : 24 / 1000 + 1694 / 1000 * x - 1038 / 1000 * x ^ 2 ≤ sinc (0.91 * π * (1 - x)) := by
    refine le_trans (sub_nonneg.mp ?_) h
    have : 1 - (2.86 * (1 - x)) ^ 2 / 6 + (2.86 * (1 - x)) ^ 4 / 120 -
        (2.86 * (1 - x)) ^ 6 / 5040 -
        (24 / 1000 + 1694 / 1000 * x - 1038 / 1000 * x ^ 2) =
        38869852209208 / 76904296875 * y ^ 13 + 66653653386416 / 15380859375 * x * y ^ 12 +
        395498416920422 / 25634765625 * x ^ 2 * y ^ 11 +
        240879081316346 / 8544921875 * x ^ 3 * y ^ 10 +
        254236534238203 / 10253906250 * x ^ 4 * y ^ 9 +
        149062881768944 / 25634765625 * x ^ 5 * y ^ 8 +
        251632683027143 / 24609375000 * x ^ 6 * y ^ 7 +
        38498634818122457 / 615234375000 * x ^ 7 * y ^ 6 +
        24601436700642241 / 205078125000 * x ^ 8 * y ^ 5 +
        1015628712636791 / 8203125000 * x ^ 9 * y ^ 4 +
        5340827948504213 / 68359375000 * x ^ 10 * y ^ 3 +
        1247977224928661 / 41015625000 * x ^ 11 * y ^ 2 +
        4165105086141869 / 615234375000 * x ^ 12 * y + 407400885841151 / 615234375000 * x ^ 13 := by
      rw [hy]; ring
    rw [this]
    positivity
  have h0 : 0 ≤ 24 / 1000 + 1694 / 1000 * x - 1038 / 1000 * x ^ 2 := by nlinarith
  -- the exponential
  have hlog : 0.131 ≤ log (57 / 50) := by
    rw [le_log_iff_exp_le (by norm_num)]
    refine (exp_bound' (x := 0.131) (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  set u := 0.131 * ((1 - x) / x) with hu
  have hu0 : 0 ≤ u := by positivity
  have hE : (50 / 57 : ℝ) ^ ((1 - x) / x) ≤ (1 + u + u ^ 2 / 2 + u ^ 3 / 6)⁻¹ := by
    have h4 := sum_le_exp_of_nonneg hu0 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    rw [show (50 / 57 : ℝ) = (57 / 50)⁻¹ by norm_num, inv_rpow (by norm_num),
      rpow_def_of_pos (by norm_num)]
    refine inv_anti₀ (by positivity) (h4.trans (exp_le_exp.mpr ?_))
    rw [hu]
    exact mul_le_mul_of_nonneg_right hlog (by positivity)
  set D := x ^ 3 + 0.131 * x ^ 2 * (1 - x) + 0.131 ^ 2 * x * (1 - x) ^ 2 / 2 +
    0.131 ^ 3 * (1 - x) ^ 3 / 6 with hD
  have hD0 : 0 < D := by positivity
  have hq : x ^ 4 ≤ 1.2 * (24 / 1000 + 1694 / 1000 * x - 1038 / 1000 * x ^ 2) ^ 2 * D := by
    refine sub_nonneg.mp ?_
    have : 1.2 * (24 / 1000 + 1694 / 1000 * x - 1038 / 1000 * x ^ 2) ^ 2 * D - x ^ 4 =
        80931276 / 152587890625 * y ^ 11 + 7407940353 / 152587890625 * x * y ^ 10 +
        3707626342091 / 2441406250000 * x ^ 2 * y ^ 9 +
        100839085427943 / 4882812500000 * x ^ 3 * y ^ 8 +
        219617537333927 / 4882812500000 * x ^ 4 * y ^ 7 +
        134219800438167 / 9765625000000 * x ^ 5 * y ^ 6 +
        53630567346423 / 39062500000000 * x ^ 6 * y ^ 5 +
        10060006879859611 / 78125000000000 * x ^ 7 * y ^ 4 +
        1155674440787859 / 4882812500000 * x ^ 8 * y ^ 3 +
        6398467535288433 / 39062500000000 * x ^ 9 * y ^ 2 +
        354768446685833 / 7812500000000 * x ^ 10 * y +
        230384145010339 / 78125000000000 * x ^ 11 := by
      rw [hD, hy]; ring
    rw [this]
    positivity
  have hxD : x * (1 + u + u ^ 2 / 2 + u ^ 3 / 6)⁻¹ = x ^ 4 / D := by
    have : D = x ^ 3 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by
      rw [hD, hu]; field_simp
    rw [this]
    have h5 : 0 < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by positivity
    field_simp
  calc x * (50 / 57 : ℝ) ^ ((1 - x) / x) ≤ x ^ 4 / D := by
        rw [← hxD]; exact mul_le_mul_of_nonneg_left hE hx.le
    _ ≤ 1.2 * (24 / 1000 + 1694 / 1000 * x - 1038 / 1000 * x ^ 2) ^ 2 := by
        rwa [div_le_iff₀ hD0]
    _ ≤ _ := by gcongr

/-- `q^x ≤ 1.2 (sinc² (0.91 π x) + q sinc² (0.91 π (1 - x)))` for `x ∈ [0, 1/2]` and `q > 0`: the
weighted inequality of the means at `57/50` and `(50/57)^{(1 - x) / x} q`. -/
private lemma rpow_le_sinc_sq_add_of_le_half {x q : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hq : 0 < q) :
    q ^ x ≤ 1.2 * (sinc (0.91 * π * x) ^ 2 + q * sinc (0.91 * π * (1 - x)) ^ 2) := by
  rcases hx.eq_or_lt with rfl | hx0
  · have : 0 ≤ q * sinc (0.91 * π * (1 - 0)) ^ 2 := by positivity
    simp only [rpow_zero, mul_zero, sinc_zero]
    linarith
  have h1 := sinc_sq_first hx hx'
  have h2 := sinc_sq_second hx0 hx'
  have hb : (0 : ℝ) < (50 / 57 : ℝ) ^ ((1 - x) / x) := by positivity
  have h := geom_mean_le_arith_mean2_weighted (w₁ := 1 - x) (w₂ := x) (p₁ := 57 / 50)
    (p₂ := (50 / 57 : ℝ) ^ ((1 - x) / x) * q) (by linarith) hx (by norm_num) (by positivity)
    (by ring)
  have h3 : (57 / 50 : ℝ) ^ (1 - x) * ((50 / 57 : ℝ) ^ ((1 - x) / x) * q) ^ x = q ^ x := by
    rw [mul_rpow hb.le hq.le, ← rpow_mul (by norm_num), div_mul_cancel₀ _ hx0.ne', ← mul_assoc,
      ← mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [h3] at h
  have h4 := mul_le_mul_of_nonneg_left h2 hq.le
  linarith

/-- `q^x ≤ 1.2 (sinc² (0.91 π x) + q sinc² (0.91 π (1 - x)))` for `x ∈ [0, 1]` and `q > 0`. -/
lemma rpow_le_sinc_sq_add {x q : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hq : 0 < q) :
    q ^ x ≤ 1.2 * (sinc (0.91 * π * x) ^ 2 + q * sinc (0.91 * π * (1 - x)) ^ 2) := by
  rcases le_total x (1 / 2) with h | h
  · exact rpow_le_sinc_sq_add_of_le_half hx h hq
  · have h1 := rpow_le_sinc_sq_add_of_le_half (x := 1 - x) (q := q⁻¹) (by linarith) (by linarith)
      (by positivity)
    rw [sub_sub_cancel] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hq.le
    have h3 : q * q⁻¹ ^ (1 - x) = q ^ x := by
      rw [inv_rpow hq.le, ← rpow_neg hq.le]
      nth_rewrite 1 [← rpow_one q]
      rw [← rpow_add hq]
      congr 1
      ring
    have h4 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
    rw [h3] at h2
    linear_combination h2 + 1.2 * sinc (0.91 * π * x) ^ 2 * h4

end TwoTerms

/-- **Majorant of the truncated exponential** by translates of the Fejér kernel
`y ↦ sinc² (τ y / 2)`, with the spacing `h = 1.82 π / τ`: for `y ≤ 0`,
`e^{g y} ≤ 1.2 ∑_{m ≥ 0} e^{-g h m} sinc² (τ (y + m h) / 2)`. The two translates whose centres
`-m h`, `-(m + 1) h` surround `y` are enough (`rpow_le_sinc_sq_add`). -/
lemma exp_mul_le_tsum_sinc_sq {τ g h y : ℝ} (hτ : 0 < τ) (hg : 0 < g) (hh : h = 1.82 * π / τ)
    (hy : y ≤ 0) :
    exp (g * y) ≤ 1.2 * ∑' m : ℕ, exp (-(g * h)) ^ m * sinc (τ * (y + m * h) / 2) ^ 2 := by
  have hh0 : 0 < h := by rw [hh]; positivity
  have hτh : τ * h = 1.82 * π := by rw [hh]; field_simp
  set r := exp (-(g * h)) with hr
  have hr0 : 0 < r := exp_pos _
  have hr1 : r < 1 := by rw [hr, exp_lt_one_iff]; nlinarith
  set f : ℕ → ℝ := fun m ↦ r ^ m * sinc (τ * (y + m * h) / 2) ^ 2 with hf
  have hf0 : ∀ m, 0 ≤ f m := fun m ↦ by positivity
  have hfs : Summable f := by
    refine Summable.of_nonneg_of_le hf0 (fun m ↦ ?_)
      (summable_geometric_of_lt_one hr0.le hr1)
    have := (sq_le_one_iff_abs_le_one _).mpr (abs_sinc_le_one (τ * (y + m * h) / 2))
    exact mul_le_of_le_one_right (by positivity) this
  set m := ⌊-y / h⌋₊ with hm
  have hyh : 0 ≤ -y / h := by apply div_nonneg <;> linarith
  set x := -y / h - m with hx
  have hx0 : 0 ≤ x := sub_nonneg.mpr (Nat.floor_le hyh)
  have hx1 : x ≤ 1 := by linarith [Nat.lt_floor_add_one (-y / h)]
  have hyx : y = -((m + x) * h) := by rw [hx]; field_simp; ring
  have h2 : f m + f (m + 1) ≤ ∑' m, f m := by
    have := hfs.sum_le_tsum {m, m + 1} (fun i _ ↦ hf0 i)
    rwa [Finset.sum_pair (by omega)] at this
  have e1 : τ * (y + m * h) / 2 = -(0.91 * π * x) := by
    rw [hyx]; linear_combination (-x / 2) * hτh
  have e2 : τ * (y + (m + 1 : ℕ) * h) / 2 = 0.91 * π * (1 - x) := by
    rw [hyx]; push_cast; linear_combination ((1 - x) / 2) * hτh
  have h3 := mul_le_mul_of_nonneg_left (rpow_le_sinc_sq_add hx0 hx1 hr0) (pow_nonneg hr0.le m)
  have h4 : exp (g * y) = r ^ m * r ^ x := by
    rw [← rpow_natCast, ← rpow_add hr0, hr, ← exp_mul, hyx]
    congr 1
    ring
  calc exp (g * y) ≤ 1.2 * (f m + f (m + 1)) := by
        simp only [hf]
        rw [h4, e1, e2, sinc_neg]
        refine h3.trans (le_of_eq ?_)
        ring
    _ ≤ _ := by gcongr

end Incognita.P009
