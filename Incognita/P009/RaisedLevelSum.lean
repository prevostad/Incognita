/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.RaisedSum

/-! # P009, `thm:anytime-upper`(ii), Step 4: the sum over the blocks of time

The real analysis of the proof of [INC-P009, Theorem `thm:anytime-upper`(ii)] (`KL-UCB-R_𝒜`), with
`ℓ_j = ℓ(2^j)` the level at the start of the block `[2^j, 2^{j+1})` and
`W(x) = x^ϑ / (1 + x^ϑ)²`:

* `eventually_dyadicLevel`: the properties (`eq:2a-kl-j1`) of `ℓ_j` for `j` large, with the spacing
  `ℓ_{j+1} - ℓ_j ≥ log 2 / 2` of Step 4d;
* `two_pow_mul_exp_neg_le`: the prefactor of Step 4a, `2^{j+1} e^{-ℓ_j} ℓ_j^{-3/2} ≤ 2√2 e^κ / ℓ_j`;
* `raised_kl_bracket_le`: the bracket of `lem:raised-crossing-kl` is at most a constant times
  `ℓ^{-ϑ} + ℓ^{-1/2} + W(x)`;
* `first_probability_le`: the first probability of a block, at most a constant times `ℓ^{-3/2}`;
* `exists_sum_level_bracket_le`: for a sequence of levels with a spacing at least `h`,
  `∑_i (ℓ_i^{-ϑ} + ℓ_i^{-1/2} + W(Δ ℓ_i)) / ℓ_i` is bounded uniformly in `Δ > 0`. The part in `W`
  telescopes, as in `sum_rpow_div_log_le`: the paper's three unimodal functions and
  `lem:2a-sums`(c) are not needed.
-/

@[expose] public section

open Finset Filter

namespace Incognita.P009

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(ii), Step 4d] For levels `ℓ_i` with `ℓ_0 ≥ h`
and `ℓ_{i+1} ≥ ℓ_i + h`, `h > 0`, the sum `∑_i x_i^ϑ / ((1 + x_i^ϑ)² ℓ_i)`, `x_i = Δ ℓ_i`, is at
most `1 / (ϑ h)` for every `Δ > 0`: it telescopes with `V(i) = x_i^ϑ / (1 + x_i^ϑ)`. -/
lemma sum_rpow_div_level_le {ϑ h Δ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) (hh : 0 < h) (hΔ : 0 < Δ)
    {ℓ : ℕ → ℝ} (h0 : h ≤ ℓ 0) (hgap : ∀ i, ℓ i + h ≤ ℓ (i + 1)) (n : ℕ) :
    ∑ i ∈ range n, (Δ * ℓ i) ^ ϑ / (1 + (Δ * ℓ i) ^ ϑ) ^ 2 / ℓ i ≤ 1 / (ϑ * h) := by
  have hℓ : ∀ i, 0 < ℓ i := fun i ↦ by
    induction i with
    | zero => linarith
    | succ i ih => linarith [hgap i]
  set A : ℕ → ℝ := fun i ↦ (Δ * ℓ i) ^ ϑ with hA
  have hpos : ∀ i, 0 < A i := fun i ↦ Real.rpow_pos_of_pos (mul_pos hΔ (hℓ i)) ϑ
  have hsum : ∀ n : ℕ, ϑ * h * ∑ i ∈ range (n + 1), A i / (1 + A i) ^ 2 / ℓ i ≤
      A n / (1 + A n) := by
    intro n
    induction n with
    | zero =>
      have hA0 := hpos 0
      have h1 : ϑ * h / ℓ 0 ≤ 1 := by
        rw [div_le_one (hℓ 0)]
        nlinarith
      calc ϑ * h * ∑ i ∈ range (0 + 1), A i / (1 + A i) ^ 2 / ℓ i
          = ϑ * h / ℓ 0 * (A 0 / ((1 + A 0) * (1 + A 0))) := by simp; ring
        _ ≤ 1 * (A 0 / ((1 + A 0) * 1)) := by gcongr; linarith
        _ = _ := by ring
    | succ n ih =>
      rw [sum_range_succ, mul_add]
      have hL := hℓ (n + 1)
      have hA0 := hpos (n + 1)
      have ha0 := hpos n
      -- `A(n) = A(n + 1) t^ϑ ≤ A(n + 1) (1 - ϑ (1 - t))`, and `1 - t ≥ h / ℓ_{n+1}`
      set t := ℓ n / ℓ (n + 1) with ht
      have ht0 : 0 ≤ t := (div_pos (hℓ n) hL).le
      have h1 : A n = A (n + 1) * t ^ ϑ := by
        simp only [hA]
        rw [← Real.mul_rpow (by positivity) ht0, ht]
        congr 1
        field_simp
      have h2 := rpow_one_add_le_one_add_mul_self (s := t - 1) (by linarith) hϑ.le hϑ₁
      rw [add_sub_cancel] at h2
      have h3 : h / ℓ (n + 1) ≤ 1 - t := by
        rw [ht, one_sub_div hL.ne']
        gcongr
        linarith [hgap n]
      have h4 : ϑ * A (n + 1) * (h / ℓ (n + 1)) ≤ A (n + 1) - A n := by
        nlinarith [mul_le_mul_of_nonneg_left h3 (mul_pos hϑ hA0).le,
          mul_le_mul_of_nonneg_left h2 hA0.le]
      have h5 : 0 ≤ A (n + 1) - A n := le_trans (by positivity) h4
      have h6 : ϑ * h * (A (n + 1) / (1 + A (n + 1)) ^ 2 / ℓ (n + 1)) ≤
          A (n + 1) / (1 + A (n + 1)) - A n / (1 + A n) := by
        calc _ = ϑ * A (n + 1) * (h / ℓ (n + 1)) / ((1 + A (n + 1)) * (1 + A (n + 1))) := by ring
          _ ≤ (A (n + 1) - A n) / ((1 + A (n + 1)) * (1 + A n)) := by gcongr; linarith
          _ = _ := by field_simp; ring
      linarith
  rw [le_div_iff₀ (by positivity), mul_comm]
  rcases n with _ | n
  · simp
  · exact (hsum n).trans ((div_le_one (by linarith [hpos n])).2 (by linarith))

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(ii), Step 4c] For levels with `ℓ_0 ≥ h` and
`ℓ_{i+1} ≥ ℓ_i + h`, `h > 0`, and `p > 0`, `∑_i ℓ_i^{-p} / ℓ_i` is bounded by a constant that
depends on `(p, h)` only. -/
lemma exists_sum_rpow_neg_level_le {p h : ℝ} (hp : 0 < p) (hh : 0 < h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℕ → ℝ, h ≤ ℓ 0 → (∀ i, ℓ i + h ≤ ℓ (i + 1)) → ∀ n : ℕ,
      ∑ i ∈ range n, ℓ i ^ (-p) / ℓ i ≤ C := by
  set f : ℕ → ℝ := fun i ↦ (h * ((i + 1 : ℕ) : ℝ)) ^ (-(p + 1)) with hf
  have hfs : Summable f := by
    have h1 : Summable fun i : ℕ ↦ ((i : ℝ)) ^ (-(p + 1)) :=
      Real.summable_nat_rpow.2 (by linarith)
    refine (((summable_nat_add_iff 1).2 h1).mul_left (h ^ (-(p + 1)))).congr fun i ↦ ?_
    simp only [hf]
    rw [Real.mul_rpow hh.le (Nat.cast_nonneg _)]
  have hf0 : ∀ i, 0 ≤ f i := fun i ↦ by positivity
  refine ⟨∑' i, f i, tsum_nonneg hf0, fun ℓ h0 hgap n ↦
    (sum_le_sum fun i _ ↦ ?_).trans (hfs.sum_le_tsum (range n) fun i _ ↦ hf0 i)⟩
  have hℓ : ∀ i : ℕ, h * ((i + 1 : ℕ) : ℝ) ≤ ℓ i := fun i ↦ by
    induction i with
    | zero => simpa using h0
    | succ i ih => push_cast at ih ⊢; linarith [hgap i]
  have hpos : 0 < h * ((i + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.rpow_sub_one (hpos.trans_le (hℓ i)).ne', show -p - 1 = -(p + 1) by ring]
  exact Real.rpow_le_rpow_of_nonpos hpos (hℓ i) (by linarith)

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(ii), Steps 4c and 4d] For levels with a spacing
at least `h > 0`, `∑_i (ℓ_i^{-ϑ} + ℓ_i^{-1/2} + W(Δ ℓ_i)) / ℓ_i`, `W(x) = x^ϑ / (1 + x^ϑ)²`, is
bounded by a constant that depends on `(ϑ, h)` only. -/
lemma exists_sum_level_bracket_le {ϑ h : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) (hh : 0 < h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℕ → ℝ, h ≤ ℓ 0 → (∀ i, ℓ i + h ≤ ℓ (i + 1)) → ∀ Δ : ℝ, 0 < Δ →
      ∀ n : ℕ, ∑ i ∈ range n, (ℓ i ^ (-ϑ) + ℓ i ^ (-(1 / 2) : ℝ) +
        (Δ * ℓ i) ^ ϑ / (1 + (Δ * ℓ i) ^ ϑ) ^ 2) / ℓ i ≤ C := by
  obtain ⟨C₁, h1, hC₁⟩ := exists_sum_rpow_neg_level_le hϑ hh
  obtain ⟨C₂, h2, hC₂⟩ := exists_sum_rpow_neg_level_le (one_half_pos (α := ℝ)) hh
  refine ⟨C₁ + C₂ + 1 / (ϑ * h), by positivity, fun ℓ h0 hgap Δ hΔ n ↦ ?_⟩
  simp only [add_div, sum_add_distrib]
  exact add_le_add (add_le_add (hC₁ ℓ h0 hgap n) (hC₂ ℓ h0 hgap n))
    (sum_rpow_div_level_le hϑ hϑ₁ hh hΔ h0 hgap n)

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(ii), Step 4b] The bracket of
`lem:raised-crossing-kl` is at most a constant times `ℓ^{-ϑ} + ℓ^{-1/2} + x^ϑ / (1 + x^ϑ)²`. -/
lemma raised_kl_bracket_le {ϑ ℓ x y Ca Cb Cc : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) (hℓ : 0 < ℓ)
    (hx : 0 < x) (hy : 0 ≤ y) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCc : 0 ≤ Cc) :
    Ca * (min (2 * x ^ 2) (2 * Real.Gamma (2 * ϑ + 2) * x ^ (-(2 * ϑ))) +
        2 * ℓ ^ (-ϑ) + 2 * x ^ 2 * Real.exp (-x)) +
      Cb * x ^ 2 * (1 + Real.posLog (1 / x)) * Real.exp (-x) +
      Cc * ℓ ^ (-(1 / 2) : ℝ) * y ^ 2 * Real.exp (-y) ≤
    (Ca * (10 + 8 * Real.Gamma (2 * ϑ + 2) + 2 * (24 * 6 ^ 4 * Real.exp (1 / 3))) +
        Cb * (24 * 6 ^ 4 * Real.exp (1 / 3)) + 2 * Cc) *
      (ℓ ^ (-ϑ) + ℓ ^ (-(1 / 2) : ℝ) + x ^ ϑ / (1 + x ^ ϑ) ^ 2) := by
  set K : ℝ := 24 * 6 ^ 4 * Real.exp (1 / 3)
  set Γ := Real.Gamma (2 * ϑ + 2)
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (by linarith)
  have hK : 0 < K := by positivity
  have ha : 0 < x ^ ϑ := Real.rpow_pos_of_pos hx ϑ
  set W := x ^ ϑ / (1 + x ^ ϑ) ^ 2 with hW
  have hW0 : 0 < W := by positivity
  set u := ℓ ^ (-ϑ)
  set v := ℓ ^ (-(1 / 2) : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hℓ _
  have hv : 0 < v := Real.rpow_pos_of_pos hℓ _
  have hE : (x + x ^ 2) * Real.exp (-x) ≤ K * W := by
    refine le_trans ?_ (add_sq_mul_exp_neg_le hϑ hϑ₁ hx)
    gcongr
    linarith
  -- the minimum
  have h1 : min (2 * x ^ 2) (2 * Γ * x ^ (-(2 * ϑ))) ≤ (8 + 8 * Γ) * W := by
    rcases le_total x 1 with hx1 | hx1
    · have ha1 : x ^ ϑ ≤ 1 := Real.rpow_le_one hx.le hx1 hϑ.le
      have hw4 : x ^ ϑ ≤ 4 * W := by
        rw [hW, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        nlinarith [show (1 + x ^ ϑ) ^ 2 ≤ 4 by nlinarith]
      have hx2 : x ^ 2 ≤ x ^ ϑ :=
        le_trans (by nlinarith) (Real.self_le_rpow_of_le_one hx.le hx1 hϑ₁)
      refine (min_le_left _ _).trans ?_
      nlinarith [mul_pos hΓ hW0]
    · have ha1 : 1 ≤ x ^ ϑ := Real.one_le_rpow hx1 hϑ.le
      have hw4 : x ^ (-(2 * ϑ)) ≤ 4 * W := by
        rw [Real.rpow_neg hx.le, mul_comm 2 ϑ, Real.rpow_mul hx.le, Real.rpow_two, hW,
          ← mul_div_assoc, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : (1 + x ^ ϑ) ^ 2 ≤ (2 * x ^ ϑ) ^ 2 := by gcongr; linarith
        nlinarith [mul_le_mul_of_nonneg_left ha1 (sq_nonneg (x ^ ϑ))]
      refine (min_le_right _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hw4 hΓ.le]
  have h2 : x ^ 2 * Real.exp (-x) ≤ K * W := le_trans (by gcongr; linarith) hE
  -- the term with the logarithm
  have h3 : x ^ 2 * (1 + Real.posLog (1 / x)) * Real.exp (-x) ≤ K * W := by
    refine le_trans ?_ hE
    gcongr
    have h4 : Real.posLog (1 / x) ≤ 1 / x :=
      max_le (by positivity) (Real.log_le_self (by positivity))
    calc x ^ 2 * (1 + Real.posLog (1 / x)) ≤ x ^ 2 * (1 + 1 / x) := by gcongr
      _ = x + x ^ 2 := by field_simp; ring
  -- the restricted zone
  have h5 : y ^ 2 * Real.exp (-y) ≤ 2 := by
    have h := Real.pow_div_factorial_le_exp y hy 2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos y)]
    norm_num [Nat.factorial] at h
    linarith
  calc _ = Ca * (min (2 * x ^ 2) (2 * Γ * x ^ (-(2 * ϑ))) + 2 * u +
          2 * (x ^ 2 * Real.exp (-x))) +
        Cb * (x ^ 2 * (1 + Real.posLog (1 / x)) * Real.exp (-x)) +
        Cc * v * (y ^ 2 * Real.exp (-y)) := by ring
    _ ≤ Ca * ((8 + 8 * Γ) * W + 2 * u + 2 * (K * W)) + Cb * (K * W) + Cc * v * 2 := by gcongr
    _ ≤ Ca * ((10 + 8 * Γ + 2 * K) * (u + v + W)) + Cb * (K * (u + v + W)) +
        Cc * (u + v + W) * 2 := by
      gcongr
      · have : 0 < Γ * u := by positivity
        have : 0 < Γ * v := by positivity
        have : 0 < K * u := by positivity
        have : 0 < K * v := by positivity
        nlinarith
      · linarith
      · linarith
    _ = _ := by ring

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(ii), Steps 3a and 4e] The first probability of a
block, with its factor: for `ℓ ≥ 1`, `0 ≤ L ≤ 2ℓ + 1` and `c ≥ 0`,
`(ℓ + 1 + c) e ((ℓ + 1) L + 1) e^{-ℓ} ≤ 840 e (2 + c) ℓ^{-1/2} / ℓ`. -/
lemma first_probability_le {ℓ L c : ℝ} (hℓ : 1 ≤ ℓ) (hL0 : 0 ≤ L) (hL : L ≤ 2 * ℓ + 1)
    (hc : 0 ≤ c) :
    (ℓ + 1 + c) * (Real.exp 1 * ((ℓ + 1) * L + 1) * Real.exp (-ℓ)) ≤
      840 * Real.exp 1 * (2 + c) * (ℓ ^ (-(1 / 2) : ℝ) / ℓ) := by
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : (ℓ + 1) * L + 1 ≤ 7 * ℓ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ ℓ + 1)
    nlinarith
  have h2 : ℓ + 1 + c ≤ (2 + c) * ℓ := by nlinarith
  have h3 : ℓ ^ 3 * Real.exp (-ℓ) ≤ 120 * (ℓ ^ (-(1 / 2) : ℝ) / ℓ) := by
    have h := Real.pow_div_factorial_le_exp ℓ hℓ0.le 5
    rw [show (Nat.factorial 5 : ℝ) = 120 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num)]
      at h
    have h4 : 1 / ℓ ≤ ℓ ^ (-(1 / 2) : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hℓ (by norm_num)
    calc ℓ ^ 3 * Real.exp (-ℓ) ≤ 120 * (1 / ℓ / ℓ) := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos ℓ)]
          have : ℓ ^ 3 = ℓ ^ 5 * (1 / ℓ / ℓ) := by field_simp
          rw [this]
          have : 0 ≤ 1 / ℓ / ℓ := by positivity
          nlinarith
      _ ≤ _ := by gcongr
  calc _ ≤ (2 + c) * ℓ * (Real.exp 1 * (7 * ℓ ^ 2) * Real.exp (-ℓ)) := by gcongr
    _ = 7 * Real.exp 1 * (2 + c) * (ℓ ^ 3 * Real.exp (-ℓ)) := by ring
    _ ≤ 7 * Real.exp 1 * (2 + c) * (120 * (ℓ ^ (-(1 / 2) : ℝ) / ℓ)) := by gcongr
    _ = _ := by ring

/-- [INC-P009, (`eq:2a-kl-j1`) and Step 4d] For `j` large, the level `ℓ_j = ℓ(2^j)` at `β = 1/2` is
`j log 2 - log (j log 2) / 2 - κ`, at least `j log 2 / 2` and any `M`, and
`log 2 / 2 ≤ ℓ_{j+1} - ℓ_j ≤ log 2`. -/
lemma eventually_dyadicLevel (κ ℓmin M : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      StochasticBandits.anytimeLevel (1 / 2) κ ℓmin (2 ^ j) =
        j * Real.log 2 - 1 / 2 * Real.log (j * Real.log 2) - κ ∧
      j * Real.log 2 ≤ 2 * StochasticBandits.anytimeLevel (1 / 2) κ ℓmin (2 ^ j) ∧
      M ≤ StochasticBandits.anytimeLevel (1 / 2) κ ℓmin (2 ^ j) ∧
      StochasticBandits.anytimeLevel (1 / 2) κ ℓmin (2 ^ j) + Real.log 2 / 2 ≤
        StochasticBandits.anytimeLevel (1 / 2) κ ℓmin (2 ^ (j + 1)) ∧
      StochasticBandits.anytimeLevel (1 / 2) κ ℓmin (2 ^ (j + 1)) ≤
        StochasticBandits.anytimeLevel (1 / 2) κ ℓmin (2 ^ j) + Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlim : Tendsto (fun j : ℕ ↦ (j : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hl2
  have hx : ∀ᶠ x : ℝ in atTop, x ≤ 2 * (x - 1 / 2 * Real.log x - κ) ∧
      max ℓmin M ≤ x - 1 / 2 * Real.log x - κ := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_ge_atTop (4 * κ), eventually_ge_atTop 0,
      eventually_ge_atTop (2 * max ℓmin M)] with x hx hκ h0 hM
    simp only [Real.norm_eq_abs, id, abs_of_nonneg h0] at hx
    have := le_abs_self (Real.log x)
    constructor <;> linarith
  -- the formula of the level
  have hform : ∀ᶠ j : ℕ in atTop, StochasticBandits.anytimeLevel (1 / 2) κ ℓmin (2 ^ j) =
      j * Real.log 2 - 1 / 2 * Real.log (j * Real.log 2) - κ := by
    filter_upwards [hlim.eventually hx, eventually_ge_atTop 2] with j hj hj2
    have h3 : 3 ≤ 2 ^ j := (by norm_num : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos hj2)
    rw [StochasticBandits.anytimeLevel_of_three_le h3]
    push_cast
    rw [Real.log_pow]
    exact max_eq_right ((le_max_left _ _).trans hj.2)
  filter_upwards [hform, (tendsto_add_atTop_nat 1).eventually hform, hlim.eventually hx,
    eventually_ge_atTop 2] with j h1 h2 h3 hj2
  have hj0 : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have h4 : Real.log (((j + 1 : ℕ) : ℝ) * Real.log 2) - Real.log (j * Real.log 2) ≤
      Real.log 2 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have h5 : Real.log (j * Real.log 2) ≤ Real.log (((j + 1 : ℕ) : ℝ) * Real.log 2) := by
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith
  have h6 : ((j + 1 : ℕ) : ℝ) * Real.log 2 = j * Real.log 2 + Real.log 2 := by push_cast; ring
  refine ⟨h1, by rw [h1]; exact h3.1, by rw [h1]; exact (le_max_right _ _).trans h3.2, ?_, ?_⟩
  · rw [h1, h2]; linarith
  · rw [h1, h2]; linarith

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(ii), Step 4a] The prefactor of a block, where
`β = 1/2` is used: if `ℓ = L - log L / 2 - κ > 0` with `L = j log 2 ≤ 2ℓ` and `j ≥ 1`, then
`2^{j+1} e^{-ℓ} ℓ^{-3/2} ≤ 2√2 e^κ / ℓ`. -/
lemma two_pow_mul_exp_neg_le {κ ℓ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ = j * Real.log 2 - 1 / 2 * Real.log (j * Real.log 2) - κ)
    (hL : j * Real.log 2 ≤ 2 * ℓ) :
    2 ^ (j + 1) * (Real.exp (-ℓ) * ℓ ^ (-(3 / 2) : ℝ)) ≤ 2 * √2 * Real.exp κ / ℓ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL0 : 0 < j * Real.log 2 := mul_pos (by exact_mod_cast hj) hl2
  have h1 : 2 ^ j * Real.exp (-ℓ) = Real.exp κ * √(j * Real.log 2) := by
    have h2 : (2 : ℝ) ^ j = Real.exp (j * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
    have h3 : √(j * Real.log 2) = Real.exp (1 / 2 * Real.log (j * Real.log 2)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hL0, mul_comm]
    rw [h2, h3, ← Real.exp_add, ← Real.exp_add, hℓ]
    congr 1
    ring
  have h4 : ℓ ^ (-(3 / 2) : ℝ) = 1 / (√ℓ * ℓ) := by
    rw [show (-(3 / 2) : ℝ) = -(1 / 2 + 1) by norm_num, Real.rpow_neg hℓ0.le,
      Real.rpow_add_one hℓ0.ne', ← Real.sqrt_eq_rpow, one_div]
  have h5 : √(j * Real.log 2) ≤ √2 * √ℓ := by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt hL
  have h6 : 0 < √ℓ := Real.sqrt_pos.2 hℓ0
  calc _ = 2 * (2 ^ j * Real.exp (-ℓ)) * ℓ ^ (-(3 / 2) : ℝ) := by ring
    _ ≤ 2 * (Real.exp κ * (√2 * √ℓ)) * (1 / (√ℓ * ℓ)) := by rw [h1, h4]; gcongr
    _ = _ := by field_simp

end Incognita.P009
