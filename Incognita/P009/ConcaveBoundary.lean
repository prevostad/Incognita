/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForLML.Probability.SubGaussianMaximal
public import LMLExplore.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # P009, `lem:blocks`: crossings of a concave boundary, uniform in the gap

[INC-P009, Lemma `lem:blocks`]: for a walk `S'` with `𝒩(0, 1)` steps,
`T x² P(∃ s > s_p : S'_s ≤ -B(s) - x s) ≤ 62 κ_M K e^{-c_M}`, where `B(s) = √(2 s Λ̃(s))` and
`Λ̃(s) = min {ℓ, c_M + log (1 + T / (κ_M K s))}`.

The proof is not the paper's (a Brownian motion, its crossing of the chords of `B` on geometric
blocks, and a sum over the blocks): it is one application of Ville's inequality, to a discrete
mixture of exponential martingales. With `b_k = √(2 Λ̃(k))` and `A = e^{c_M} T / (κ_M K)`, the
slope `λ_k = x + b_k / √k`, `k ≥ 1`, has the weight
`w_k = (21.5 / A) (1 + b_k / 2) e^{-x² k / 2 - x b_k √k}`.

* `exp_mul_sub_ge`: at a count `n` where the walk is below the boundary, the martingale of slope
  `λ_k` is at least `e^{x² n / 2 + x b_n √n + b_n² / 2 - (b_k √(n / k) - b_n)² / 2}`;
* `one_le_sum_window`: the counts `k ≤ n` with `k ≥ n (1 + b_n) / (2 + b_n)`, at least
  `n / (2 + b_n)` of them, have `|b_k √(n / k) - b_n| ≤ 2 √(log 2) + 1/2`
  (`sq_window_le`), so together they make the mixture at least `1`, as `e^{b_n² / 2} ≥ A / n` on
  the branch;
* `sum_weight_le`: `x² ∑_k (1 + b_k / 2) e^{-x² k / 2 - x b_k √k} ≤ 2 + √2 π / (2 e)`, whatever
  the `b_k`, by `t e^{-t} ≤ 1 / e` and two telescoping sums (`weight_le_sub`);
* `measure_exists_walk_le_boundary_le`: the crossing bound for any `b` with these properties;
* `concave_boundary_crossing`: the frozen statement.
-/

@[expose] public section

open MeasureTheory Real Finset

open scoped ENNReal NNReal

namespace Incognita.P009

/-- `(b - a) / (1 + b²) ≤ arctan b - arctan a` for `0 ≤ a ≤ b`. -/
lemma sub_div_le_arctan_sub_arctan {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) / (1 + b ^ 2) ≤ arctan b - arctan a := by
  have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (f := arctan)
    (C := 1 / (1 + b ^ 2)) continuous_arctan.continuousOn
    differentiable_arctan.differentiableOn (fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [Real.deriv_arctan]
      have : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (ha.trans ht.1.le) ht.2.le 2
      exact one_div_le_one_div_of_le (by positivity) (by linarith))
    a (Set.left_mem_Icc.2 hab) b (Set.right_mem_Icc.2 hab) hab
  rwa [one_div_mul_eq_div] at h

/-- One weight of the mixture: for `x > 0` and every `b`,
`x² (1 + b / 2) e^{-x² (k + 1) / 2 - x b √(k + 1)}` is at most the increment, between `k` and
`k + 1`, of `-2 e^{-x² k / 2} + (√2 / e) arctan (x √k / √2)`. -/
lemma weight_le_sub {x : ℝ} (hx : 0 < x) {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    x ^ 2 * ((1 + b / 2) * exp (-(x ^ 2 * (k + 1 : ℕ) / 2) - x * (b * √((k + 1 : ℕ) : ℝ)))) ≤
      (-2 * exp (-(x ^ 2 * (k + 1 : ℕ) / 2)) +
          √2 * exp (-1) * arctan (x * √((k + 1 : ℕ) : ℝ) / √2)) -
        (-2 * exp (-(x ^ 2 * (k : ℕ) / 2)) + √2 * exp (-1) * arctan (x * √(k : ℝ) / √2)) := by
  set s := √((k + 1 : ℕ) : ℝ) with hs
  set r := √(k : ℝ) with hr
  set E := exp (-(x ^ 2 * (k + 1 : ℕ) / 2)) with hE
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hs2 : s ^ 2 = k + 1 := by rw [hs, sq_sqrt (by positivity)]; push_cast; ring
  have hr2 : r ^ 2 = k := sq_sqrt (Nat.cast_nonneg k)
  have hrs : r ≤ s := sqrt_le_sqrt (by push_cast; linarith)
  have hE0 : 0 < E := exp_pos _
  have h2 : 0 < √2 := sqrt_pos.2 two_pos
  have h22 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  rw [sub_eq_add_neg, exp_add, ← hE]
  set G := exp (-(x * (b * s))) with hG
  have hG1 : G ≤ 1 := exp_le_one_iff.2 (by have : 0 ≤ x * (b * s) := by positivity
                                           linarith)
  -- the first telescoping sum
  have h1 : x ^ 2 * E ≤ 2 * exp (-(x ^ 2 * (k : ℕ) / 2)) - 2 * E := by
    have h : exp (-(x ^ 2 * (k : ℕ) / 2)) = E * exp (x ^ 2 / 2) := by
      rw [hE, ← exp_add]; congr 1; push_cast; ring
    rw [h]
    nlinarith [add_one_le_exp (x ^ 2 / 2)]
  -- the second one
  have h3 : x ^ 2 * (b * G) ≤ exp (-1) * (x / s) := by
    have h := mul_exp_neg_le_exp_neg_one (x * (b * s))
    rw [← hG] at h
    calc x ^ 2 * (b * G) = x * (b * s) * G * (x / s) := by field_simp
      _ ≤ _ := by gcongr
  have h4 : x / (2 * s) * E ≤ √2 * (arctan (x * s / √2) - arctan (x * r / √2)) := by
    have h5 := sub_div_le_arctan_sub_arctan (a := x * r / √2) (b := x * s / √2)
      (by positivity) (by gcongr)
    have h6 : (x * s / √2) ^ 2 = x ^ 2 * (k + 1 : ℕ) / 2 := by
      rw [div_pow, mul_pow, hs2, h22]; push_cast; ring
    have h7 : E ≤ 1 / (1 + (x * s / √2) ^ 2) := by
      rw [h6, hE, exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith [add_one_le_exp (x ^ 2 * (k + 1 : ℕ) / 2)])
    have h8 : x / (2 * s) ≤ x * (s - r) := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ (s - r) * (2 * s) := by nlinarith
      nlinarith
    calc x / (2 * s) * E ≤ x * (s - r) * (1 / (1 + (x * s / √2) ^ 2)) := by
          gcongr
      _ = √2 * ((x * s / √2 - x * r / √2) / (1 + (x * s / √2) ^ 2)) := by
          field_simp
      _ ≤ _ := by gcongr
  have h9 : x ^ 2 * (b / 2 * (E * G)) ≤ exp (-1) * (x / (2 * s) * E) := by
    have h := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ E / 2)
    calc x ^ 2 * (b / 2 * (E * G)) = x ^ 2 * (b * G) * (E / 2) := by ring
      _ ≤ _ := h
      _ = _ := by field_simp
  have h10 := mul_le_mul_of_nonneg_left h4 (exp_pos (-1)).le
  have h11 : x ^ 2 * (E * G) ≤ x ^ 2 * E := by
    gcongr
    exact mul_le_of_le_one_right hE0.le hG1
  linarith

/-- The total weight: for `x > 0` and `b ≥ 0`,
`x² ∑_{k ≥ 1} (1 + b_k / 2) e^{-x² k / 2 - x b_k √k} ≤ 2 + √2 π / (2 e) ≤ 2.8175`. -/
lemma sum_weight_le {x : ℝ} (hx : 0 < x) {b : ℕ → ℝ} (hb : ∀ k, 1 ≤ k → 0 ≤ b k) (N : ℕ) :
    ∑ k ∈ range N, x ^ 2 * ((1 + b (k + 1) / 2) *
      exp (-(x ^ 2 * (k + 1 : ℕ) / 2) - x * (b (k + 1) * √((k + 1 : ℕ) : ℝ)))) ≤ 2.8175 := by
  set F : ℕ → ℝ := fun k ↦
    -2 * exp (-(x ^ 2 * (k : ℕ) / 2)) + √2 * exp (-1) * arctan (x * √(k : ℝ) / √2)
  refine (sum_le_sum fun k _ ↦ weight_le_sub hx (hb (k + 1) (by omega)) k).trans ?_
  change ∑ k ∈ range N, (F (k + 1) - F k) ≤ _
  rw [sum_range_sub]
  have h0 : F 0 = -2 := by simp [F]
  have h1 : F N ≤ √2 * exp (-1) * (π / 2) := by
    have h2 := (arctan_lt_pi_div_two (x * √(N : ℝ) / √2)).le
    have h3 : √2 * exp (-1) * arctan (x * √(N : ℝ) / √2) ≤ √2 * exp (-1) * (π / 2) := by gcongr
    have := exp_pos (-(x ^ 2 * (N : ℕ) / 2))
    simp only [F]
    linarith
  have h2 : √2 ≤ 1.41422 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h3 : exp (-1) ≤ 0.36789 := by
    have := exp_neg_one_lt_d9
    linarith
  have h4 : √2 * exp (-1) * (π / 2) ≤ 1.41422 * 0.36789 * (3.1416 / 2) := by
    gcongr
    exact pi_lt_d4.le
  rw [h0]
  norm_num at h4 ⊢
  linarith

/-- The martingale of slope `x + μ` at a count `n` where the walk is below the boundary: if
`S ≤ -b √n - x n`, `x, μ ≥ 0`, then
`-(x + μ) S - (x + μ)² n / 2 ≥ x² n / 2 + x b √n + b² / 2 - (μ √n - b)² / 2`. -/
lemma exp_mul_sub_ge {x μ b S : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ) {n : ℕ}
    (hS : S ≤ -(b * √(n : ℝ)) - x * n) :
    x ^ 2 * n / 2 + x * (b * √(n : ℝ)) + b ^ 2 / 2 - (μ * √(n : ℝ) - b) ^ 2 / 2 ≤
      -(x + μ) * S - (-(x + μ)) ^ 2 * n / 2 := by
  have hn2 : √(n : ℝ) ^ 2 = n := sq_sqrt (Nat.cast_nonneg n)
  have h := mul_le_mul_of_nonneg_left hS (add_nonneg hx hμ)
  have e : (μ * √(n : ℝ) - b) ^ 2 = μ ^ 2 * n - 2 * μ * b * √(n : ℝ) + b ^ 2 := by
    rw [sub_sq, mul_pow, hn2]; ring
  rw [e]
  linarith

/-- On the window `n (1 + β) ≤ k (2 + β)`, `k ≤ n`: if `β ≤ b` and `b² ≤ β² + 2 log 2`, then
`(b √(n / k) - β)² / 2 ≤ (2 √(log 2) + 1/2)² / 2 ≤ 2.345`. -/
lemma sq_window_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {β b : ℝ} (hβ : 0 ≤ β)
    (hw : n * (1 + β) ≤ k * (2 + β)) (hβb : β ≤ b) (hb : b ^ 2 ≤ β ^ 2 + 2 * log 2) :
    (b / √(k : ℝ) * √(n : ℝ) - β) ^ 2 / 2 ≤ 2.345 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn0 : (0 : ℝ) < n := hk0.trans_le hkn'
  set q := √(n : ℝ) / √(k : ℝ) with hq
  have hsk : 0 < √(k : ℝ) := sqrt_pos.2 hk0
  have hq1 : 1 ≤ q := (one_le_div hsk).2 (sqrt_le_sqrt hkn')
  have hq2 : q ^ 2 = n / k := by rw [hq, div_pow, sq_sqrt hn0.le, sq_sqrt hk0.le]
  -- `q² - 1 ≤ 1 / (1 + β)`
  have hq3 : (q ^ 2 - 1) * (1 + β) ≤ 1 := by
    rw [hq2, sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hk0]
    linarith
  have hq4 : q ^ 2 ≤ 2 := by nlinarith
  have hlog := log_two_lt_d9
  have hlog0 : 0 < log 2 := log_pos one_lt_two
  set s := √(2 * log 2) with hs
  have hs2 : s ^ 2 = 2 * log 2 := sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hbs : b ≤ β + s := abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg hβ hs0])
    (by positivity) |>.2
  have h1 : s * q ≤ 1.6652 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [mul_pow, hs2]
    nlinarith
  have h2 : (q - 1) * β ≤ 1 / 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hq1) hβ]
  have e : b / √(k : ℝ) * √(n : ℝ) = b * q := by rw [hq]; ring
  rw [e]
  have h3 : 0 ≤ b * q - β := by nlinarith
  have h4 : b * q - β ≤ 2.1652 := by
    have := mul_le_mul_of_nonneg_right hbs (by linarith : 0 ≤ q)
    linarith
  nlinarith

/-- `e^{2.345} ≤ 10.75`. -/
lemma exp_window_le : exp 2.345 ≤ 10.75 := by
  have h1 : exp 2 ≤ 7.3891 := by
    have h := exp_one_lt_d9
    have : exp 2 = exp 1 ^ 2 := by rw [← exp_natCast_mul]; norm_num
    rw [this]
    nlinarith [exp_pos 1]
  have h2 : exp 0.08625 ≤ 1 / 0.91375 := by
    have h := one_sub_le_exp_neg (0.08625 : ℝ)
    rw [exp_neg, ← one_div] at h
    rw [le_div_iff₀ (by norm_num)]
    rw [le_div_iff₀ (exp_pos _)] at h
    linarith
  have h3 : exp 2.345 = exp 2 * exp 0.08625 ^ 4 := by
    rw [← exp_natCast_mul, ← exp_add]; norm_num
  rw [h3]
  calc exp 2 * exp 0.08625 ^ 4 ≤ 7.3891 * (1 / 0.91375) ^ 4 := by gcongr
    _ ≤ 10.75 := by norm_num

/-- The mixture is at least `1` where the walk is below the boundary: `b` is non-increasing with
`b_k² ≤ b_n² + 2 log 2` for `n ≤ 2 k`, `k ↦ b_k √k` is non-decreasing, `A / n ≤ e^{b_n² / 2}` and
`S ≤ -b_n √n - x n`. The counts `k + 1 ∈ [n (1 + b_n) / (2 + b_n), n]` suffice. -/
lemma one_le_sum_window {A x S : ℝ} (hA : 0 < A) (hx : 0 < x) {b : ℕ → ℝ}
    (hb : ∀ k, 1 ≤ k → 0 ≤ b k) (hanti : ∀ k n, 1 ≤ k → k ≤ n → b n ≤ b k)
    (hdouble : ∀ k n, 1 ≤ k → k ≤ n → n ≤ 2 * k → b k ^ 2 ≤ b n ^ 2 + 2 * log 2)
    (hmono : ∀ k n, 1 ≤ k → k ≤ n → b k * √(k : ℝ) ≤ b n * √(n : ℝ)) {n : ℕ} (hn : 1 ≤ n)
    (hAn : A / n ≤ exp (b n ^ 2 / 2)) (hS : S ≤ -(b n * √(n : ℝ)) - x * n) :
    ∃ s : Finset ℕ, 1 ≤ ∑ k ∈ s, 21.5 / A * ((1 + b (k + 1) / 2) *
        exp (-(x ^ 2 * (k + 1 : ℕ) / 2) - x * (b (k + 1) * √((k + 1 : ℕ) : ℝ)))) *
      exp (-(x + b (k + 1) / √((k + 1 : ℕ) : ℝ)) * S -
        (-(x + b (k + 1) / √((k + 1 : ℕ) : ℝ))) ^ 2 * n / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set β := b n with hβdef
  have hβ : 0 ≤ β := hb n hn
  set R := n * (1 + β) / (2 + β) with hR
  have hR0 : 0 ≤ R := by positivity
  have hRn : R ≤ n := by rw [hR, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨Ico ⌊R⌋₊ n, ?_⟩
  have hterm : ∀ k ∈ Ico ⌊R⌋₊ n, (2 + β) / n ≤ 21.5 / A * ((1 + b (k + 1) / 2) *
        exp (-(x ^ 2 * (k + 1 : ℕ) / 2) - x * (b (k + 1) * √((k + 1 : ℕ) : ℝ)))) *
      exp (-(x + b (k + 1) / √((k + 1 : ℕ) : ℝ)) * S -
        (-(x + b (k + 1) / √((k + 1 : ℕ) : ℝ))) ^ 2 * n / 2) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
    have hw : (n : ℝ) * (1 + β) ≤ (k + 1 : ℕ) * (2 + β) := by
      have h := (Nat.lt_floor_add_one R).le.trans
        (by exact_mod_cast Nat.succ_le_succ hk1 : (⌊R⌋₊ : ℝ) + 1 ≤ (k + 1 : ℕ))
      rwa [hR, div_le_iff₀ (by positivity)] at h
    set j := k + 1
    have hj : 1 ≤ j := by omega
    have hjn : j ≤ n := hk2
    have hj2 : n ≤ 2 * j := by
      have h : (n : ℝ) ≤ 2 * j := by
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith
      exact_mod_cast h
    have hbj := hanti j n hj hjn
    have hd := sq_window_le hj hjn hβ hw hbj (hdouble j n hj hjn hj2)
    have he := exp_mul_sub_ge (μ := b j / √(j : ℝ)) hx.le (div_nonneg (hb j hj) (sqrt_nonneg _)) hS
    have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have hm := hmono j n hj hjn
    -- the exponents
    have h1 : exp (-(x ^ 2 * n / 2) - x * (β * √(n : ℝ))) ≤
        exp (-(x ^ 2 * j / 2) - x * (b j * √(j : ℝ))) := by
      have := mul_le_mul_of_nonneg_left hjn' (sq_nonneg x)
      have := mul_le_mul_of_nonneg_left hm hx.le
      exact exp_le_exp.2 (by linarith)
    have h2 : exp (x ^ 2 * n / 2 + x * (β * √(n : ℝ))) * (A / n) * exp (-2.345) ≤
        exp (-(x + b j / √(j : ℝ)) * S - (-(x + b j / √(j : ℝ))) ^ 2 * n / 2) := by
      calc _ ≤ exp (x ^ 2 * n / 2 + x * (β * √(n : ℝ))) * exp (β ^ 2 / 2) * exp (-2.345) := by
            gcongr
        _ = exp (x ^ 2 * n / 2 + x * (β * √(n : ℝ)) + β ^ 2 / 2 + -2.345) := by
            rw [← exp_add, ← exp_add]
        _ ≤ _ := exp_le_exp.2 (by linarith)
    have h3 : 1 / 10.75 ≤ exp (-2.345) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (exp_pos _) exp_window_le
    calc (2 + β) / n = 21.5 / A * ((1 + β / 2) * 1) * ((A / n) * (1 / 10.75)) := by
          field_simp
          ring
      _ = 21.5 / A * ((1 + β / 2) * exp (-(x ^ 2 * n / 2) - x * (β * √(n : ℝ)))) *
            (exp (x ^ 2 * n / 2 + x * (β * √(n : ℝ))) * (A / n) * (1 / 10.75)) := by
          have : exp (-(x ^ 2 * n / 2) - x * (β * √(n : ℝ))) *
              exp (x ^ 2 * n / 2 + x * (β * √(n : ℝ))) = 1 := by
            rw [← exp_add, ← exp_zero]; congr 1; ring
          linear_combination (-(21.5 / A * (1 + β / 2) * ((A / n) * (1 / 10.75)))) * this
      _ ≤ 21.5 / A * ((1 + b j / 2) * exp (-(x ^ 2 * j / 2) - x * (b j * √(j : ℝ)))) *
            (exp (x ^ 2 * n / 2 + x * (β * √(n : ℝ))) * (A / n) * exp (-2.345)) := by
          have := hb j hj
          gcongr
      _ ≤ _ := by
          have := hb j hj
          gcongr
  refine le_trans ?_ (sum_le_sum hterm)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (Nat.floor_le_of_le hRn)]
  have h1 : (n : ℝ) / (2 + β) ≤ n - ⌊R⌋₊ := by
    have h := Nat.floor_le hR0
    have : (n : ℝ) / (2 + β) = n - R := by rw [hR]; field_simp; ring
    linarith
  calc (1 : ℝ) = n / (2 + β) * ((2 + β) / n) := by field_simp
    _ ≤ _ := by gcongr

open ProbabilityTheory (gaussianReal HasLaw iIndepFun)

section Walk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-- **Crossing of a boundary `b_n √n + x n` by a Gaussian walk, uniformly in the slope `x`**: let
`b ≥ 0` be non-increasing with `b_k² ≤ b_n² + 2 log 2` for `k ≤ n ≤ 2 k`, and `k ↦ b_k √k`
non-decreasing. Then the walk goes below `-b_n √n - x n` at some count `n ≥ 1` with
`e^{b_n² / 2} ≥ A / n` with probability at most `62 / (A x²)`. -/
lemma measure_exists_walk_le_boundary_le (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (hξind : iIndepFun ξ P) {A x : ℝ} (hA : 0 < A) (hx : 0 < x) {b : ℕ → ℝ}
    (hb : ∀ k, 1 ≤ k → 0 ≤ b k) (hanti : ∀ k n, 1 ≤ k → k ≤ n → b n ≤ b k)
    (hdouble : ∀ k n, 1 ≤ k → k ≤ n → n ≤ 2 * k → b k ^ 2 ≤ b n ^ 2 + 2 * log 2)
    (hmono : ∀ k n, 1 ≤ k → k ≤ n → b k * √(k : ℝ) ≤ b n * √(n : ℝ)) :
    P {ω | ∃ n : ℕ, 1 ≤ n ∧ A / n ≤ exp (b n ^ 2 / 2) ∧
      ∑ i ∈ range n, ξ i ω ≤ -(b n * √(n : ℝ)) - x * n} ≤ ENNReal.ofReal (62 / (A * x ^ 2)) := by
  set v : ℕ → ℝ := fun k ↦ (1 + b (k + 1) / 2) *
    exp (-(x ^ 2 * (k + 1 : ℕ) / 2) - x * (b (k + 1) * √((k + 1 : ℕ) : ℝ)))
  set lam : ℕ → ℝ := fun k ↦ x + b (k + 1) / √((k + 1 : ℕ) : ℝ)
  have hv : ∀ k, 0 ≤ v k := fun k ↦ by
    have := hb (k + 1) (by omega)
    positivity
  have hw : ∀ k, 0 ≤ 21.5 / A * v k := fun k ↦ mul_nonneg (by positivity) (hv k)
  set ρ : Measure ℝ := Measure.sum fun k ↦
    ENNReal.ofReal (21.5 / A * v k) • Measure.dirac (-lam k)
  -- the total mass of the weights
  have hmass : ρ Set.univ ≤ ENNReal.ofReal (62 / (A * x ^ 2)) := by
    have hpart : ∀ N, ∑ k ∈ range N, 21.5 / A * v k ≤ 62 / (A * x ^ 2) := by
      intro N
      have h := sum_weight_le hx hb N
      rw [← mul_sum] at h ⊢
      rw [le_div_iff₀ (by positivity)]
      calc 21.5 / A * (∑ k ∈ range N, v k) * (A * x ^ 2)
          = 21.5 * (x ^ 2 * ∑ k ∈ range N, v k) := by field_simp
        _ ≤ 21.5 * 2.8175 := by gcongr
        _ ≤ 62 := by norm_num
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw (summable_of_sum_range_le hw hpart)]
    exact ENNReal.ofReal_le_ofReal (Real.tsum_le_of_sum_range_le hw hpart)
  have hsub : ∀ k, ProbabilityTheory.HasSubgaussianMGF (ξ k) 1 P := fun k ↦ by
    simpa using LMLExplore.hasSubgaussianMGF_sub_of_hasLaw_gaussianReal (hξ k)
  refine le_trans (measure_mono fun ω hω ↦ ?_)
    ((Incognita.measure_exists_one_le_lintegral_exp_le_of_iIndepFun hξind hsub ρ).trans hmass)
  -- on the event, the mixture reaches `1`
  obtain ⟨n, hn, hAn, hS⟩ := hω
  obtain ⟨s, hs⟩ := one_le_sum_window hA hx hb hanti hdouble hmono hn hAn hS
  refine ⟨n, ?_⟩
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, NNReal.coe_one, one_mul]
  refine le_trans ?_ (sum_le_tsum s)
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_le_ofReal hs).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hw k) (exp_pos _).le]
  exact sum_congr rfl fun k _ ↦ ENNReal.ofReal_mul (hw k)

end Walk

/-- `s ↦ s log (1 + y / s)` is non-decreasing on `s > 0`, for `y ≥ 0` (Bernoulli's inequality). -/
lemma mul_log_one_add_div_le {y s t : ℝ} (hy : 0 ≤ y) (hs : 0 < s) (hst : s ≤ t) :
    s * log (1 + y / s) ≤ t * log (1 + y / t) := by
  have ht : 0 < t := hs.trans_le hst
  have h := rpow_one_add_le_one_add_mul_self (s := y / s) (p := s / t)
    (by have : 0 ≤ y / s := by positivity
        linarith) (by positivity) ((div_le_one ht).2 hst)
  have h2 := log_le_log (by positivity) h
  rw [log_rpow (by positivity), show s / t * (y / s) = y / t by field_simp] at h2
  calc s * log (1 + y / s) = t * (s / t * log (1 + y / s)) := by field_simp
    _ ≤ _ := by gcongr

/-- **[INC-P009, Lemma `lem:blocks`]**: for `κ > 0`, `K ≥ 2`, `c ≥ 0`, `T ≥ 3`, `ℓ > c`,
`Λ̃(s) = min {ℓ, c + log (1 + T / (κ K s))}`, `B(s) = √(2 s Λ̃(s))`,
`s_p = T / (κ K (e^{ℓ - c} - 1))` and a walk `S'` with `𝒩(0, 1)` steps,
`T x² P(∃ s > s_p : S'_s ≤ -B(s) - x s) ≤ 62 κ K e^{-c}` for every `x > 0`. Only `K ≥ 1` and
`T ≥ 1` are used, and the instance `IsProbabilityMeasure ℙ` follows from the independence. -/
@[nolint unusedArguments]
theorem concave_boundary_crossing {κ c ℓ : ℝ} {K T : ℕ} (hκ : 0 < κ)
    (hK : 2 ≤ K) (hc : 0 ≤ c) (hT : 3 ≤ T) (hℓ : c < ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {x : ℝ} (hx : 0 < x) :
    let Λt : ℝ → ℝ := fun s ↦ min ℓ (c + Real.log (1 + T / (κ * K * s)))
    let B : ℝ → ℝ := fun s ↦ √(2 * s * Λt s)
    let sp : ℝ := T / (κ * K * (Real.exp (ℓ - c) - 1))
    ENNReal.ofReal (T * x ^ 2) *
        ℙ {ω | ∃ s : ℕ, sp < s ∧ ∑ i ∈ Finset.range s, ξ i ω ≤ -B s - x * s} ≤
      ENNReal.ofReal (62 * κ * K * Real.exp (-c)) := by
  intro Λt B sp
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set y : ℝ := T / (κ * K) with hy
  have hy0 : 0 < y := by positivity
  have hys : ∀ s : ℝ, (T : ℝ) / (κ * K * s) = y / s := fun s ↦ by rw [hy, div_div]
  have hΛt : ∀ s, Λt s = min ℓ (c + log (1 + y / s)) := fun s ↦ by simp only [Λt, hys]
  have hΛ0 : ∀ s : ℝ, 0 < s → 0 ≤ Λt s := fun s hs ↦ by
    rw [hΛt]
    exact le_min (hc.trans hℓ.le) (add_nonneg hc (log_nonneg (by
      have : 0 ≤ y / s := by positivity
      linarith)))
  have hpos : ∀ k : ℕ, 1 ≤ k → (0 : ℝ) < k := fun k hk ↦ by exact_mod_cast hk
  set b : ℕ → ℝ := fun k ↦ √(2 * Λt k) with hbdef
  have hb2 : ∀ k, 1 ≤ k → b k ^ 2 = 2 * Λt k := fun k hk ↦
    sq_sqrt (by linarith [hΛ0 k (hpos k hk)])
  have hBb : ∀ k : ℕ, B k = b k * √(k : ℝ) := fun k ↦ by
    simp only [B, hbdef]
    rw [show 2 * (k : ℝ) * Λt k = 2 * Λt k * k by ring, sqrt_mul' _ (Nat.cast_nonneg k)]
  have hanti : ∀ k n, 1 ≤ k → k ≤ n → b n ≤ b k := by
    intro k n hk hkn
    have hk0 := hpos k hk
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [hΛt, hΛt]
    gcongr
  have hdouble : ∀ k n, 1 ≤ k → k ≤ n → n ≤ 2 * k → b k ^ 2 ≤ b n ^ 2 + 2 * log 2 := by
    intro k n hk hkn hn2
    have hk0 := hpos k hk
    have hn0 := hpos n (hk.trans hkn)
    have hn2' : (n : ℝ) ≤ 2 * k := by exact_mod_cast hn2
    rw [hb2 k hk, hb2 n (hk.trans hkn), hΛt, hΛt]
    have h : log (1 + y / k) ≤ log (1 + y / n) + log 2 := by
      rw [← log_mul (by positivity) two_ne_zero]
      refine log_le_log (by positivity) ?_
      have : y / k ≤ y / n * 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hk0 hn0]
        nlinarith
      linarith
    have hl : 0 < log 2 := log_pos one_lt_two
    rcases min_cases ℓ (c + log (1 + y / n)) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · linarith [min_le_left ℓ (c + log (1 + y / k))]
    · linarith [min_le_right ℓ (c + log (1 + y / k))]
  have hmono : ∀ k n, 1 ≤ k → k ≤ n → b k * √(k : ℝ) ≤ b n * √(n : ℝ) := by
    intro k n hk hkn
    have hk0 := hpos k hk
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hn0 := hk0.trans_le hkn'
    rw [← hBb, ← hBb]
    refine sqrt_le_sqrt ?_
    have h := mul_log_one_add_div_le hy0.le hk0 hkn'
    have h1 : (k : ℝ) * Λt k ≤ n * Λt n := by
      rw [hΛt, hΛt, mul_min_of_nonneg _ _ hk0.le, mul_min_of_nonneg _ _ hn0.le]
      refine min_le_min (mul_le_mul_of_nonneg_right hkn' (hc.trans hℓ.le)) ?_
      rw [mul_add, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hkn' hc) h
    linarith
  have hA : 0 < exp c * y := by positivity
  have key := measure_exists_walk_le_boundary_le hξ hξind hA hx (fun k _ ↦ sqrt_nonneg _) hanti
    hdouble hmono
  have hsp : 0 < exp (ℓ - c) - 1 := by
    have := add_one_le_exp (ℓ - c)
    linarith
  have hsub : {ω | ∃ s : ℕ, sp < s ∧ ∑ i ∈ Finset.range s, ξ i ω ≤ -B s - x * s} ⊆
      {ω | ∃ n : ℕ, 1 ≤ n ∧ exp c * y / n ≤ exp (b n ^ 2 / 2) ∧
        ∑ i ∈ range n, ξ i ω ≤ -(b n * √(n : ℝ)) - x * n} := by
    rintro ω ⟨n, hn, hS⟩
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have hn1 : 1 ≤ n := by exact_mod_cast hn0
    refine ⟨n, hn1, ?_, by rwa [← hBb]⟩
    rw [hb2 n hn1, mul_div_cancel_left₀ _ two_ne_zero, hΛt, mul_div_assoc]
    have hyn : y / n ≤ exp (ℓ - c) - 1 := by
      simp only [sp, hys] at hn
      rw [div_le_iff₀ hn0, mul_comm]
      exact ((div_lt_iff₀ hsp).1 hn).le
    rcases min_cases ℓ (c + log (1 + y / n)) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · calc exp c * (y / n) ≤ exp c * exp (ℓ - c) := by gcongr; linarith
        _ = exp ℓ := by rw [← exp_add]; congr 1; ring
    · rw [exp_add, exp_log (by positivity)]
      gcongr
      linarith
  calc ENNReal.ofReal (T * x ^ 2) * _
      ≤ ENNReal.ofReal (T * x ^ 2) * ENNReal.ofReal (62 / (exp c * y * x ^ 2)) := by
        gcongr
        exact (measure_mono hsub).trans key
    _ = ENNReal.ofReal (62 * κ * K * exp (-c)) := by
        rw [← ENNReal.ofReal_mul (by positivity), hy, exp_neg]
        congr 1
        field_simp

end Incognita.P009
