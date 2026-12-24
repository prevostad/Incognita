/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.AnytimeUpper
public import Incognita.P009.RaisedCrossing

/-! # P009, `thm:anytime-upper`(i), Step 4: the crossings of the raised boundary, summed

The key step of the proof of [INC-P009, Theorem `thm:anytime-upper`(i)]: with the level
`ℓ(s) = anytimeLevel (1/2) κ ℓ_min s`, the crossing probabilities of `lem:raised-crossing` at the
levels `ℓ(s)` and the drift `Δ/4` sum to at most `C / Δ²`, with `C` free of `Δ` and of the horizon
(`exists_sum_raised_crossing_le`).

The paper bounds four integrals over `u = log s`. Here, with `L = log s` and `x = Δ L`, the four
terms of the bracket of `lem:raised-crossing`, times `Δ²`, are at most a constant times
`L^{-(1+ϑ)} + (1/L) x^ϑ / (1 + x^ϑ)²` (`exists_raised_bracket_le`). The first term gives Bertrand's
series. The second one is a derivative: `x^ϑ / (1 + x^ϑ)² ≤ (log s) s (W(s) - W(s-1)) / ϑ` for the
bounded function `W(s) = x_s^ϑ / (1 + x_s^ϑ)`, `x_s = Δ log s`, so its sum telescopes
(`sum_rpow_div_log_le`).
-/

@[expose] public section

open MeasureTheory Finset Filter

open ProbabilityTheory (gaussianReal gaussianPDFReal gaussianPDFReal_nonneg HasLaw iIndepFun)

namespace Incognita.P009

/-- For `ϑ ∈ (0, 1]` and `x > 0`, `(x + x²) e^{-x/6} ≤ 24 · 6⁴ e^{1/3} x^ϑ / (1 + x^ϑ)²`. -/
lemma add_sq_mul_exp_neg_le {ϑ x : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) (hx : 0 < x) :
    (x + x ^ 2) * Real.exp (-(x / 6)) ≤
      24 * 6 ^ 4 * Real.exp (1 / 3) * (x ^ ϑ / (1 + x ^ ϑ) ^ 2) := by
  have ha : 0 < x ^ ϑ := Real.rpow_pos_of_pos hx ϑ
  have h1 : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → x ^ p ≤ 1 + x := fun p hp hp1 ↦ by
    have := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hp hp1
    rw [add_sub_cancel] at this
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) hx.le]
  have h2 : x ≤ x ^ ϑ * (1 + x) := by
    calc x = x ^ ϑ * x ^ (1 - ϑ) := by rw [← Real.rpow_add hx]; simp
      _ ≤ _ := by gcongr; exact h1 _ (by linarith) (by linarith)
  have h3 : (2 + x) ^ 4 ≤ 24 * 6 ^ 4 * Real.exp (1 / 3) * Real.exp (x / 6) := by
    have h := Real.pow_div_factorial_le_exp (1 / 3 + x / 6) (by positivity) 4
    rw [Real.exp_add, show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at h
    linarith
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), Real.exp_neg, mul_right_comm,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc (x + x ^ 2) * (1 + x ^ ϑ) ^ 2 = x * (1 + x) * (1 + x ^ ϑ) ^ 2 := by ring
    _ ≤ x ^ ϑ * (1 + x) * (1 + x) * (1 + (1 + x)) ^ 2 := by gcongr; exact h1 ϑ hϑ.le hϑ₁
    _ = x ^ ϑ * ((1 + x) ^ 2 * (2 + x) ^ 2) := by ring
    _ ≤ x ^ ϑ * ((2 + x) ^ 2 * (2 + x) ^ 2) := by gcongr; norm_num
    _ = x ^ ϑ * (2 + x) ^ 4 := by ring
    _ ≤ x ^ ϑ * (24 * 6 ^ 4 * Real.exp (1 / 3) * Real.exp (x / 6)) := by gcongr
    _ = _ := by ring

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(i), Step 4b] The bracket of
`lem:raised-crossing` at a level `ℓ ≥ 1` with `L / 2 ≤ ℓ ≤ 2L` and the drift `Δ / 4`, times `Δ²`: at
most `C (L^{-(1+ϑ)} + (1/L) x^ϑ / (1 + x^ϑ)²)`, `x = Δ L`, with `C` depending on `ϑ` only. -/
lemma exists_raised_bracket_le {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ L Δ : ℝ, 1 ≤ ℓ → L ≤ 2 * ℓ → ℓ ≤ 2 * L → 0 < Δ →
      let b := √(2 * ℓ)
      let y := b ^ 2 * (Δ / 4)
      let υ := b ^ 2 / (b ^ 2 + 1)
      let M := min (ℓ / (ϑ + 1) + 2)
        (4 * ℓ ^ (1 - ϑ) / y ^ 2 + 2 ^ (ϑ + 2) * Real.Gamma (2 * ϑ + 2) * ℓ / y ^ (2 * ϑ + 2))
      Δ ^ 2 * (M + (ℓ + 1) * Real.exp (-(y / √2)) +
          2 * √(Real.exp 1) * √(1 + 1 / b ^ 2) *
            (1 + 2 * (b ^ 2 + 1) * Real.log (1 + 1 / (υ * y))) * Real.exp (-(υ * y))) ≤
        C * ((L ^ (1 + ϑ))⁻¹ + (Δ * L) ^ ϑ / (1 + (Δ * L) ^ ϑ) ^ 2 / L) := by
  set K : ℝ := 24 * 6 ^ 4 * Real.exp (1 / 3)
  set g : ℝ := 2 ^ (ϑ + 2) * Real.Gamma (2 * ϑ + 2)
  have hg0 : 0 < g := mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))
  set c : ℝ := g * (2 * 4 ^ (2 * ϑ + 2)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨128 + 24 + 4 * c + 580 * K, by positivity, fun ℓ L Δ hℓ hLℓ hℓL hΔ ↦ ?_⟩
  intro b y υ M
  have hℓ0 : 0 < ℓ := by linarith
  have hL0 : 0 < L := by linarith
  have hb2 : b ^ 2 = 2 * ℓ := Real.sq_sqrt (by positivity)
  set x := Δ * L with hx
  have hx0 : 0 < x := by positivity
  have hy : x / 4 ≤ y := by simp only [y, hb2, hx]; nlinarith
  have hy0 : 0 < y := by linarith
  have hΔx : Δ = x / L := by rw [hx]; field_simp
  set w := x ^ ϑ / (1 + x ^ ϑ) ^ 2 with hw
  have ha : 0 < x ^ ϑ := Real.rpow_pos_of_pos hx0 ϑ
  have hE : (x + x ^ 2) * Real.exp (-(x / 6)) ≤ K * w := add_sq_mul_exp_neg_le hϑ hϑ₁ hx0
  have hwL : 0 ≤ w / L := by positivity
  have hB0 : 0 ≤ (L ^ (1 + ϑ))⁻¹ := by positivity
  -- the minimum `M`
  have h1 : Δ ^ 2 * M ≤ 128 * (L ^ (1 + ϑ))⁻¹ + (24 + 4 * c) * (w / L) := by
    rcases le_total x 1 with hx1 | hx1
    · have ha1 : x ^ ϑ ≤ 1 := Real.rpow_le_one hx0.le hx1 hϑ.le
      have hw4 : x ^ ϑ ≤ 4 * w := by
        rw [hw, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        nlinarith [show (1 + x ^ ϑ) ^ 2 ≤ 4 by nlinarith]
      have hM : M ≤ 6 * L := (min_le_left _ _).trans (by
        linarith [div_le_self hℓ0.le (by linarith : 1 ≤ ϑ + 1)])
      calc Δ ^ 2 * M ≤ Δ ^ 2 * (6 * L) := by gcongr
        _ = 6 * (x * x) / L := by rw [hΔx]; field_simp
        _ ≤ 6 * (1 * (4 * w)) / L := by
            gcongr; exact (Real.self_le_rpow_of_le_one hx0.le hx1 hϑ₁).trans hw4
        _ = 24 * (w / L) := by ring
        _ ≤ _ := by nlinarith [mul_nonneg hc0.le hwL]
    · have ha1 : 1 ≤ x ^ ϑ := Real.one_le_rpow hx1 hϑ.le
      have hw4 : 1 / (x ^ ϑ) ^ 2 ≤ 4 * w := by
        rw [hw, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : (1 + x ^ ϑ) ^ 2 ≤ (2 * x ^ ϑ) ^ 2 := by gcongr; linarith
        nlinarith [mul_le_mul_of_nonneg_left ha1 (sq_nonneg (x ^ ϑ))]
      have h5 : ℓ ^ (1 - ϑ) ≤ 2 * ((L ^ (1 + ϑ))⁻¹ * L ^ 2) := by
        calc ℓ ^ (1 - ϑ) ≤ (2 * L) ^ (1 - ϑ) := by gcongr
          _ = 2 ^ (1 - ϑ) * L ^ (1 - ϑ) := Real.mul_rpow zero_le_two hL0.le
          _ ≤ 2 * L ^ (1 - ϑ) := by
              gcongr; exact Real.rpow_le_self_of_one_le one_le_two (by linarith)
          _ = _ := by
              rw [← Real.rpow_neg hL0.le, ← Real.rpow_natCast L 2, ← Real.rpow_add hL0]
              congr 2; push_cast; ring
      have h7 : (x / 4) ^ (2 * ϑ + 2) = (x ^ ϑ) ^ 2 * x ^ 2 / 4 ^ (2 * ϑ + 2) := by
        rw [Real.div_rpow hx0.le zero_le_four, Real.rpow_add hx0, mul_comm 2 ϑ,
          Real.rpow_mul hx0.le, Real.rpow_two, Real.rpow_two]
      calc Δ ^ 2 * M ≤ Δ ^ 2 * (4 * ℓ ^ (1 - ϑ) / y ^ 2 + g * ℓ / y ^ (2 * ϑ + 2)) := by
            gcongr; exact min_le_right _ _
        _ ≤ Δ ^ 2 * (4 * (2 * ((L ^ (1 + ϑ))⁻¹ * L ^ 2)) / (x / 4) ^ 2 +
              g * (2 * L) / (x / 4) ^ (2 * ϑ + 2)) := by gcongr
        _ = 128 * (L ^ (1 + ϑ))⁻¹ + c * (1 / (x ^ ϑ) ^ 2) / L := by
            rw [h7, hΔx, hc]; field_simp; ring
        _ ≤ 128 * (L ^ (1 + ϑ))⁻¹ + c * (4 * w) / L := by gcongr
        _ = 128 * (L ^ (1 + ϑ))⁻¹ + 4 * c * (w / L) := by ring
        _ ≤ _ := by linarith
  -- the counts `ℓ < n ≤ 2ℓ`
  have h2 : Δ ^ 2 * ((ℓ + 1) * Real.exp (-(y / √2))) ≤ 4 * K * (w / L) := by
    have h3 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h4 : x / 6 ≤ y / √2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    calc _ ≤ Δ ^ 2 * (4 * L * Real.exp (-(x / 6))) := by gcongr; linarith
      _ = 4 * (x ^ 2 * Real.exp (-(x / 6))) / L := by rw [hΔx]; field_simp
      _ ≤ 4 * ((x + x ^ 2) * Real.exp (-(x / 6))) / L := by gcongr; linarith
      _ ≤ 4 * (K * w) / L := by gcongr
      _ = _ := by ring
  -- the blocks
  have h3 : Δ ^ 2 * (2 * √(Real.exp 1) * √(1 + 1 / b ^ 2) *
      (1 + 2 * (b ^ 2 + 1) * Real.log (1 + 1 / (υ * y))) * Real.exp (-(υ * y))) ≤
      576 * K * (w / L) := by
    have he : √(Real.exp 1) ≤ 2 := Real.sqrt_le_iff.2
      ⟨zero_le_two, by linarith [Real.exp_one_lt_three]⟩
    have hb1 : √(1 + 1 / b ^ 2) ≤ 2 := by
      have : 1 / b ^ 2 ≤ 1 := by rw [hb2, div_le_one (by positivity)]; linarith
      exact Real.sqrt_le_iff.2 ⟨zero_le_two, by linarith⟩
    have hυ : x / 6 ≤ υ * y := by
      have : 2 / 3 ≤ υ := by
        simp only [υ, hb2]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      nlinarith
    have hυ0 : 0 < υ * y := (by positivity : 0 < x / 6).trans_le hυ
    have hlog : Real.log (1 + 1 / (υ * y)) ≤ 6 / x := by
      have h4 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (υ * y))
      have h5 : 1 / (υ * y) ≤ 1 / (x / 6) := by gcongr
      rw [one_div_div] at h5
      linarith
    have hbr : 1 + 2 * (b ^ 2 + 1) * Real.log (1 + 1 / (υ * y)) ≤ 2 * L * (1 + 36 / x) := by
      calc _ ≤ 1 + 2 * (b ^ 2 + 1) * (6 / x) := by gcongr
        _ = 1 + (24 * ℓ + 12) / x := by rw [hb2]; ring
        _ ≤ 2 * L + 72 * L / x := by gcongr <;> linarith
        _ = _ := by ring
    have hlog0 : 0 ≤ Real.log (1 + 1 / (υ * y)) :=
      Real.log_nonneg (by linarith [show 0 ≤ 1 / (υ * y) by positivity])
    calc _ ≤ Δ ^ 2 * (2 * 2 * 2 * (2 * L * (1 + 36 / x)) * Real.exp (-(x / 6))) := by gcongr
      _ = 16 * ((36 * x + x ^ 2) * Real.exp (-(x / 6))) / L := by
          rw [hΔx]; field_simp; ring
      _ ≤ 16 * (36 * (x + x ^ 2) * Real.exp (-(x / 6))) / L := by
          gcongr; nlinarith [sq_nonneg x]
      _ ≤ 16 * (36 * (K * w)) / L := by rw [mul_assoc 36]; gcongr
      _ = _ := by ring
  rw [mul_add, mul_add]
  calc _ ≤ 128 * (L ^ (1 + ϑ))⁻¹ + (24 + 4 * c) * (w / L) + 4 * K * (w / L) +
        576 * K * (w / L) := add_le_add (add_le_add h1 h2) h3
    _ ≤ _ := by nlinarith [show 0 ≤ (24 + 4 * c + 580 * K) * (L ^ (1 + ϑ))⁻¹ by positivity]

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(i), Step 4b] The sum that the raise makes
bounded: `∑_{1 ≤ s < T} x_s^ϑ / ((1 + x_s^ϑ)² s log s) ≤ 1 / ϑ`, `x_s = Δ log s`, for every
`Δ > 0`. It telescopes: with `W(s) = x_s^ϑ / (1 + x_s^ϑ)`, a concave function of `log s`, the term
of `s ≥ 2` is at most `(W(s) - W(s - 1)) / ϑ`. -/
lemma sum_rpow_div_log_le {ϑ Δ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) (hΔ : 0 < Δ) (T : ℕ) :
    ∑ s ∈ Ico 1 T, (Δ * Real.log s) ^ ϑ / (1 + (Δ * Real.log s) ^ ϑ) ^ 2 / (s * Real.log s) ≤
      1 / ϑ := by
  set A : ℕ → ℝ := fun s ↦ (Δ * Real.log s) ^ ϑ with hA
  have hpos : ∀ s : ℕ, 0 ≤ A s := fun s ↦
    Real.rpow_nonneg (mul_nonneg hΔ.le (Real.log_natCast_nonneg s)) ϑ
  have hsum : ∀ n : ℕ, ϑ * ∑ s ∈ Ico 1 (n + 1), A s / (1 + A s) ^ 2 / (s * Real.log s) ≤
      A n / (1 + A n) := by
    intro n
    induction n with
    | zero => simp [hA, hϑ.ne']
    | succ n ih =>
      rw [sum_Ico_succ_top (by omega), mul_add]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hA, hϑ.ne']
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hL : 0 < Real.log (n + 1 : ℕ) := Real.log_pos (by exact_mod_cast Nat.succ_lt_succ hn)
      have hA0 : 0 < A (n + 1) := Real.rpow_pos_of_pos (mul_pos hΔ hL) ϑ
      have ha0 := hpos n
      -- `A(n) = A(n + 1) t^ϑ ≤ A(n + 1) (1 - ϑ (1 - t))`, and `1 - t ≥ 1 / ((n + 1) log (n + 1))`
      set t := Real.log n / Real.log (n + 1 : ℕ) with ht
      have ht0 : 0 ≤ t := div_nonneg (Real.log_natCast_nonneg n) hL.le
      have h1 : A n = A (n + 1) * t ^ ϑ := by
        simp only [hA]
        rw [← Real.mul_rpow (by positivity) ht0, ht]
        congr 1
        field_simp
      have h2 := rpow_one_add_le_one_add_mul_self (s := t - 1) (by linarith) hϑ.le hϑ₁
      rw [add_sub_cancel] at h2
      have h3 : 1 / ((n + 1 : ℕ) * Real.log (n + 1 : ℕ)) ≤ 1 - t := by
        have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < ((n + 1 : ℕ) : ℝ) / n)
        rw [Real.log_div (by positivity) hn0.ne'] at h
        rw [ht, one_sub_div hL.ne', ← div_div]
        gcongr
        refine (le_of_eq ?_).trans h
        push_cast
        field_simp
        ring
      have h4 : ϑ * A (n + 1) * (1 / ((n + 1 : ℕ) * Real.log (n + 1 : ℕ))) ≤ A (n + 1) - A n := by
        nlinarith [mul_le_mul_of_nonneg_left h3 (mul_pos hϑ hA0).le,
          mul_le_mul_of_nonneg_left h2 hA0.le]
      have h5 : 0 ≤ A (n + 1) - A n := le_trans (by positivity) h4
      have h6 : ϑ * (A (n + 1) / (1 + A (n + 1)) ^ 2 / ((n + 1 : ℕ) * Real.log (n + 1 : ℕ))) ≤
          A (n + 1) / (1 + A (n + 1)) - A n / (1 + A n) := by
        calc _ = ϑ * A (n + 1) * (1 / ((n + 1 : ℕ) * Real.log (n + 1 : ℕ))) /
              ((1 + A (n + 1)) * (1 + A (n + 1))) := by ring
          _ ≤ (A (n + 1) - A n) / ((1 + A (n + 1)) * (1 + A n)) := by gcongr; linarith
          _ = _ := by field_simp; ring
      linarith
  rw [le_div_iff₀ hϑ, mul_comm]
  rcases T with _ | n
  · simp
  · exact (hsum n).trans ((div_le_one (by linarith [hpos n])).2 (by linarith))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : ℕ → Ω → ℝ}

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(i), Step 4] **Region I.** At `β = 1/2`, the
probabilities of a crossing of `-(Δ/4) n - B(ℓ(s), n) √n` by the walk, `1 ≤ s < T`, sum to at most
`C / Δ²`, with `C` free of `Δ > 0` and of `T`. -/
lemma exists_sum_raised_crossing_le (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {ϑ κ ℓmin : ℝ}
    (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δ : ℝ, 0 < Δ → ∀ T : ℕ,
      ∑ s ∈ Ico 1 T, P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ ∑ i ∈ range n, ξ i ω ≤
        -(Δ / 4) * n - √(2 * StochasticBandits.raisedLevel (1 / 2) κ ℓmin ϑ s n) * √(n : ℝ)} ≤
        C / Δ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_raised_bracket_le hϑ hϑ₁
  set F : ℝ → ℕ → ℝ := fun Δ s ↦ P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ ∑ i ∈ range n, ξ i ω ≤
    -(Δ / 4) * n - √(2 * StochasticBandits.raisedLevel (1 / 2) κ ℓmin ϑ s n) * √(n : ℝ)}
  set u : ℕ → ℝ := fun s ↦ ((s : ℝ) * Real.log s ^ (1 + ϑ))⁻¹ with hu
  set v : ℝ → ℕ → ℝ := fun Δ s ↦
    (Δ * Real.log s) ^ ϑ / (1 + (Δ * Real.log s) ^ ϑ) ^ 2 / (s * Real.log s) with hv
  have hus : Summable u := Real.summable_inv_mul_log_rpow (by linarith)
  have hu0 : ∀ s, 0 ≤ u s := fun s ↦ by have := Real.log_natCast_nonneg s; positivity
  set D := Real.exp κ * C with hD
  have hD0 : 0 ≤ D := by positivity
  have hnn : ∀ Δ, 0 < Δ → ∀ s, 0 ≤ D * (u s + v Δ s) := fun Δ hΔ s ↦ by
    have := Real.log_natCast_nonneg s; have := hu0 s; positivity
  -- large `s`: `lem:raised-crossing`
  have hlarge : ∀ᶠ s : ℕ in atTop, ∀ Δ : ℝ, 0 < Δ → F Δ s ≤ D * (u s + v Δ s) / Δ ^ 2 := by
    have hlog : Tendsto (fun s : ℕ ↦ Real.log s) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_anytimeLevel_bounds (β := 1 / 2) (κ := κ) (ℓmin := ℓmin)
      (by norm_num), hlog.eventually_ge_atTop 2, eventually_ge_atTop 1]
      with s ⟨_, h2, h3, h4, _⟩ hL2 hs Δ hΔ
    set ℓ := StochasticBandits.anytimeLevel (1 / 2) κ ℓmin s
    set L := Real.log s with hL
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    have hL0 : 0 < L := by linarith
    have hℓ0 : 0 < ℓ := by
      by_contra h
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith)] at h2
      linarith
    rw [Real.sq_sqrt (by positivity)] at h2 h3
    have hb0 : 0 < √(2 * ℓ) := Real.sqrt_pos.2 (by positivity)
    -- the key estimate (`eq:3-key`), where `β = 1/2` is used
    have hφ : gaussianPDFReal 0 1 √(2 * ℓ) / √(2 * ℓ) ≤ Real.exp κ / s := by
      rw [div_le_iff₀ hb0]
      calc _ ≤ Real.exp κ * L ^ (1 / 2 : ℝ) / s := h4
        _ = Real.exp κ / s * √L := by rw [← Real.sqrt_eq_rpow]; ring
        _ ≤ _ := by gcongr
    have hbr := hC ℓ L Δ (by linarith) h2 (by linarith) hΔ
    have hcr := raised_crossing hξm hξ hξind hϑ hϑ₁ hℓ0 (by positivity : 0 < Δ / 4)
    dsimp only at hbr hcr
    generalize min (ℓ / (ϑ + 1) + 2) _ + _ + _ = br at hbr hcr
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (hnn Δ hΔ s) (sq_nonneg Δ))
      (hcr.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [le_div_iff₀ (by positivity), mul_assoc, mul_comm br]
    refine ((mul_le_mul_of_nonneg_left hbr (div_nonneg (gaussianPDFReal_nonneg 0 1 _)
      hb0.le)).trans (mul_le_mul_of_nonneg_right hφ (by positivity))).trans_eq ?_
    simp only [hD, hu, hv, ← hL]
    field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
  -- every `s`: the union bound with the boundary `0`
  have hsmall : ∀ Δ : ℝ, 0 < Δ → ∀ s, F Δ s ≤ 8 / Δ ^ 2 := by
    intro Δ hΔ s
    have h1 := measureReal_exists_crossing_le hξind hξ 0 (by positivity : 0 < Δ / 4)
    simp only [sub_zero, integral_max_zero_sq_gaussianReal, zero_mul] at h1
    refine ((measureReal_mono ?_ (measure_ne_top P _)).trans h1).trans_eq (by field_simp; norm_num)
    rintro ω ⟨n, hn, hle⟩
    exact ⟨n, hn, hle.trans (sub_le_self _ (by positivity))⟩
  refine ⟨8 * N + D * (∑' s, u s + 1 / ϑ), add_nonneg (by positivity)
    (mul_nonneg hD0 (add_nonneg (tsum_nonneg hu0) (by positivity))), fun Δ hΔ T ↦ ?_⟩
  have hterm : ∀ s ∈ Ico 1 T, F Δ s ≤
      ((if s < N then 8 else 0) + D * (u s + v Δ s)) / Δ ^ 2 := by
    intro s _
    split_ifs with h
    · exact (hsmall Δ hΔ s).trans (by gcongr; linarith [hnn Δ hΔ s])
    · rw [zero_add]; exact hN s (not_lt.1 h) Δ hΔ
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_div, sum_add_distrib, ← mul_sum, sum_add_distrib]
  gcongr
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have hcard : (filter (fun s ↦ s < N) (Ico 1 T)).card ≤ N :=
      (card_le_card fun s hs ↦ mem_range.2 (mem_filter.1 hs).2).trans_eq (card_range N)
    gcongr
  · exact hus.sum_le_tsum _ fun s _ ↦ hu0 s
  · exact sum_rpow_div_log_le hϑ hϑ₁ hΔ T

end Incognita.P009
