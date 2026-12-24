/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.ElementarySums

/-! # P009, `lem:raised-crossing`: crossing of a raised boundary

The proof of the frozen statement [INC-P009, Lemma `lem:raised-crossing`], with the paper's three
ranges of the count `n`, for the boundary `B(ℓ, n) = √(2 (ℓ + ϑ log₊(ℓ / n)))` and `b = √(2ℓ)`:

* `n ≤ ℓ`: a union bound, where the raise gives `φ(B(ℓ, n)) = φ(b) (n / ℓ)^ϑ`
  (`cdf_neg_raised_le`), and the two bounds of `sum_rpow_mul_exp_le` on the sum;
* `ℓ < n ≤ 2ℓ`: a union bound at the level `b`;
* `n > 2ℓ`: geometric blocks of ratio `1 + 1/b²` and Lévy's inequality
  (`measure_crossing_large_le`).
  The sum over the blocks is `sum_range_exp_neg_mul_pow_le`: the paper compares it with the
  exponential integral `E₁` and bounds `E₁(z) < e^{-z} log (1 + 1/z)`; here
  `G(z) = e^{-z} log (1 + 1/z)` is used directly, by `e^{-qz} log q ≤ G(z) - G(qz)`.
-/

@[expose] public section

open MeasureTheory Real Set

open ProbabilityTheory (gaussianReal gaussianPDFReal gaussianPDFReal_nonneg cdf cdf_nonneg
  monotone_cdf HasLaw iIndepFun)

open scoped ENNReal

namespace Incognita.P009

/-- One step of the comparison with `G(z) = e^{-z} log (1 + 1/z)`: for `z > 0` and `q ≥ 1`,
`e^{-qz} log q ≤ G(z) - G(qz)`. -/
lemma exp_neg_mul_log_le_sub {z q : ℝ} (hz : 0 < z) (hq : 1 ≤ q) :
    exp (-(z * q)) * log q ≤
      exp (-z) * log (1 + 1 / z) - exp (-(z * q)) * log (1 + 1 / (z * q)) := by
  have hq0 : 0 < q := by linarith
  set L := log (1 + 1 / z) with hL
  have hL1 : 1 / (z + 1) ≤ L := by
    refine (le_of_eq ?_).trans (one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + 1 / z))
    field_simp
    ring
  have hqz : 0 ≤ (q - 1) * z := mul_nonneg (by linarith) hz.le
  -- `log q + log (1 + 1/(qz)) = L + log (1 + (q - 1) z / (z + 1)) ≤ L + (q - 1) z L`
  have h1 : log q + log (1 + 1 / (z * q)) = L + log (1 + (q - 1) * z * (1 / (z + 1))) := by
    rw [hL, ← log_mul hq0.ne' (by positivity), ← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have h2 := log_le_sub_one_of_pos (by positivity : 0 < 1 + (q - 1) * z * (1 / (z + 1)))
  have h3 := mul_le_mul_of_nonneg_left hL1 hqz
  have h4 := mul_le_mul_of_nonneg_left (add_one_le_exp ((q - 1) * z))
    ((by positivity : 0 ≤ 1 / (z + 1)).trans hL1)
  have h5 : exp (-z) = exp (-(z * q)) * exp ((q - 1) * z) := by rw [← exp_add]; congr 1; ring
  rw [h5]
  nlinarith [exp_pos (-(z * q))]

/-- [INC-P009, proof of Lemma `lem:raised-crossing`, (c)] The sum over the blocks: for `z > 0` and
`q > 1`, `∑_{k < K} e^{-z q^k} ≤ e^{-z} (1 + log (1 + 1/z) / log q)`. -/
lemma sum_range_exp_neg_mul_pow_le {z q : ℝ} (hz : 0 < z) (hq : 1 < q) (K : ℕ) :
    ∑ k ∈ Finset.range K, exp (-(z * q ^ k)) ≤ exp (-z) * (1 + log (1 + 1 / z) / log q) := by
  have hl : 0 < log q := log_pos hq
  have hq0 : 0 < q := by linarith
  set G : ℕ → ℝ := fun k ↦ exp (-(z * q ^ k)) * log (1 + 1 / (z * q ^ k)) with hG
  have hG0 : 0 ≤ G K :=
    mul_nonneg (exp_pos _).le (log_nonneg (by linarith [show 0 ≤ 1 / (z * q ^ K) by positivity]))
  have hstep : ∀ k, exp (-(z * q ^ (k + 1))) ≤ (G k - G (k + 1)) / log q := fun k ↦ by
    rw [le_div_iff₀ hl]
    have := exp_neg_mul_log_le_sub (z := z * q ^ k) (by positivity) hq.le
    simpa only [hG, pow_succ, ← mul_assoc] using this
  calc _ ≤ ∑ k ∈ Finset.range (K + 1), exp (-(z * q ^ k)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 K.le_succ)
          fun _ _ _ ↦ (exp_pos _).le
    _ ≤ (G 0 - G K) / log q + exp (-(z * q ^ 0)) := by
        rw [Finset.sum_range_succ', ← Finset.sum_range_sub', Finset.sum_div]
        gcongr with k
        exact hstep k
    _ ≤ G 0 / log q + exp (-(z * q ^ 0)) := by gcongr; linarith
    _ = _ := by simp only [hG, pow_zero, mul_one]; ring

/-- [INC-P009, proof of Lemma `lem:raised-crossing`, (a)] The two bounds on the sum over the counts
`n ≤ ℓ`, for `c > 0`: `∑_{n ≤ ℓ} (n / ℓ)^ϑ e^{-c √n} ≤ ℓ / (ϑ + 1) + 2`, by comparison with
`∫ x^ϑ`, and `≤ ℓ^{-ϑ} (2 / c² + 2 Γ(2ϑ + 2) / c^{2ϑ+2})`, by `lem:2a-sums`(b). -/
lemma sum_rpow_mul_exp_le {ϑ ℓ c : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) (hℓ : 0 < ℓ) (hc : 0 < c) :
    ∑ n ∈ Finset.range ⌊ℓ⌋₊, (((n : ℝ) + 1) / ℓ) ^ ϑ * exp (-(c * √((n : ℝ) + 1))) ≤
      min (ℓ / (ϑ + 1) + 2)
        (ℓ ^ (-ϑ) * (2 / c ^ 2 + 2 * Gamma (2 * ϑ + 2) / c ^ (2 * ϑ + 2))) := by
  refine le_min ?_ ?_
  · -- the terms are at most `(n / ℓ)^ϑ`, non-decreasing in `n`
    have hfl : (⌊ℓ⌋₊ : ℝ) ≤ ℓ := Nat.floor_le hℓ.le
    refine (Finset.sum_le_sum (g := fun n : ℕ ↦ (((n : ℝ) + 1) / ℓ) ^ ϑ) fun n _ ↦
      mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by
        have : 0 ≤ c * √((n : ℝ) + 1) := by positivity
        linarith))).trans ?_
    rcases h0 : ⌊ℓ⌋₊ with _ | N
    · simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    rw [h0] at hfl
    push_cast at hfl
    rw [Finset.sum_range_succ]
    have hlast : (((N : ℝ) + 1) / ℓ) ^ ϑ ≤ 1 :=
      rpow_le_one (by positivity) ((div_le_one hℓ).2 hfl) hϑ.le
    have hmono : MonotoneOn (fun x : ℝ ↦ (x / ℓ) ^ ϑ) (Icc 1 (1 + N)) := by
      intro x hx y _ hxy
      have hx0 : 0 ≤ x := by linarith [hx.1]
      dsimp only
      gcongr
    have h1 := hmono.sum_le_integral
    have h2 : ∫ x in (1 : ℝ)..1 + N, (x / ℓ) ^ ϑ ≤ ℓ / (ϑ + 1) := by
      have h3 : ∫ x in (1 : ℝ)..1 + N, (x / ℓ) ^ ϑ =
          ℓ * ((((1 + N : ℝ) / ℓ) ^ (ϑ + 1) - (1 / ℓ) ^ (ϑ + 1)) / (ϑ + 1)) := by
        rw [intervalIntegral.integral_comp_div (fun x ↦ x ^ ϑ) hℓ.ne',
          integral_rpow (Or.inl (by linarith)), smul_eq_mul]
      have h4 : ((1 + N : ℝ) / ℓ) ^ (ϑ + 1) ≤ 1 :=
        rpow_le_one (by positivity) ((div_le_one hℓ).2 (by linarith)) (by linarith)
      have h5 : 0 ≤ (1 / ℓ) ^ (ϑ + 1) := by positivity
      rw [h3, div_eq_mul_one_div ℓ]
      gcongr
      linarith
    simp_rw [add_comm (1 : ℝ)] at h1 h2
    linarith
  · have h := sum_range_rpow_exp_neg_sqrt_le hc ⟨hϑ.le, hϑ₁⟩ ⌊ℓ⌋₊
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ℓ ^ (-ϑ)))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [div_rpow (by positivity) hℓ.le, rpow_neg hℓ.le]
    ring

/-- [INC-P009, proof of Lemma `lem:raised-crossing`, (a)] For `0 < n ≤ ℓ`, `u ≥ 0` and the raised
boundary `B = B(ℓ, n) ≥ b = √(2ℓ)`: `Φ̄(B + u) ≤ (φ(b) / b) (n / ℓ)^ϑ e^{-bu}`. -/
lemma cdf_neg_raised_le {ϑ ℓ n u : ℝ} (hϑ : 0 < ϑ) (hn : 0 < n) (hnℓ : n ≤ ℓ) (hu : 0 ≤ u) :
    cdf (gaussianReal 0 1) (-(√(2 * (ℓ + ϑ * log⁺ (ℓ / n))) + u)) ≤
      gaussianPDFReal 0 1 √(2 * ℓ) / √(2 * ℓ) * ((n / ℓ) ^ ϑ * exp (-(√(2 * ℓ) * u))) := by
  have hℓ : 0 < ℓ := hn.trans_le hnℓ
  have hlog : log⁺ (ℓ / n) = log (ℓ / n) :=
    posLog_eq_log (by rw [abs_of_pos (by positivity)]; exact (one_le_div hn).2 hnℓ)
  have hl0 : 0 ≤ log (ℓ / n) := log_nonneg ((one_le_div hn).2 hnℓ)
  set b := √(2 * ℓ) with hb
  have hb0 : 0 < b := sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = 2 * ℓ := sq_sqrt (by positivity)
  set B := √(2 * (ℓ + ϑ * log⁺ (ℓ / n))) with hB
  have hB2 : B ^ 2 = 2 * (ℓ + ϑ * log (ℓ / n)) := by
    rw [hB, hlog, sq_sqrt (by positivity)]
  have hbB : b ≤ B := sqrt_le_sqrt (by
    have : 0 ≤ ϑ * log⁺ (ℓ / n) := mul_nonneg hϑ.le posLog_nonneg
    linarith)
  have hφ : gaussianPDFReal 0 1 B = gaussianPDFReal 0 1 b * (n / ℓ) ^ ϑ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, rpow_def_of_pos (by positivity),
      ← exp_add, hB2, hb2, ← inv_div ℓ n, log_inv]
    congr 2
    ring
  have hφ0 := gaussianPDFReal_nonneg 0 1 b
  calc _ ≤ gaussianPDFReal 0 1 B / B * exp (-(B * u)) := cdf_neg_add_le (hb0.trans_le hbB) hu
    _ ≤ gaussianPDFReal 0 1 b * (n / ℓ) ^ ϑ / b * exp (-(b * u)) := by
        rw [hφ]
        gcongr
    _ = _ := by ring

section Block

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : ℕ → Ω → ℝ}

/-- [INC-P009, proof of Lemma `lem:raised-crossing`, (c)] The counts `n > b²`:
`P(∃ n > b², S_n ≤ -γ n - b √n)` is at most
`(φ(b) / b) 2 √e √(1 + 1/b²) (1 + 2 (b² + 1) log (1 + 1/(υ y))) e^{-υ y}`, with `y = b² γ` and
`υ = b² / (b² + 1)`: Lévy's inequality on the blocks `n ∈ [M², r² M²)`, `r² = 1 + 1/b²`,
`M = b r^k`. -/
lemma measure_crossing_large_le (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {b γ : ℝ} (hb : 0 < b)
    (hγ : 0 < γ) :
    P {ω | ∃ n : ℕ, b ^ 2 < n ∧ ∑ i ∈ Finset.range n, ξ i ω ≤ -γ * n - b * √(n : ℝ)} ≤
      ENNReal.ofReal (gaussianPDFReal 0 1 b / b * (2 * √(exp 1) * √(1 + 1 / b ^ 2) *
        (1 + 2 * (b ^ 2 + 1) * log (1 + 1 / (b ^ 2 / (b ^ 2 + 1) * (b ^ 2 * γ)))) *
          exp (-(b ^ 2 / (b ^ 2 + 1) * (b ^ 2 * γ))))) := by
  set z := b ^ 2 / (b ^ 2 + 1) * (b ^ 2 * γ) with hz
  have hz0 : 0 < z := by positivity
  set r := √(1 + 1 / b ^ 2) with hr
  have hr2 : r ^ 2 = 1 + 1 / b ^ 2 := sq_sqrt (by positivity)
  have hb2 : 0 < b ^ 2 := by positivity
  have hη : 0 < 1 / b ^ 2 := by positivity
  have hr1 : 1 < r := by rw [hr, lt_sqrt zero_le_one]; linarith
  have hφ0 := gaussianPDFReal_nonneg 0 1 b
  have hsub : {ω | ∃ n : ℕ, b ^ 2 < n ∧ ∑ i ∈ Finset.range n, ξ i ω ≤ -γ * n - b * √(n : ℝ)} ⊆
      ⋃ k : ℕ, {ω | ∃ n ≤ ⌊(r * (b * r ^ k)) ^ 2⌋₊,
        ∑ i ∈ Finset.range n, ξ i ω ≤ -(γ * (b * r ^ k) ^ 2 + b * (b * r ^ k))} := by
    rintro ω ⟨n, hn, hle⟩
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := (n : ℝ) / b ^ 2) (y := r ^ 2)
      ((one_le_div hb2).2 hn.le) (by linarith)
    rw [le_div_iff₀ hb2] at hk1
    rw [div_lt_iff₀ hb2] at hk2
    have h1 : (b * r ^ k) ^ 2 ≤ n := hk1.trans_eq' (by ring)
    refine Set.mem_iUnion.2 ⟨k, n, Nat.le_floor (hk2.le.trans_eq (by ring)), hle.trans ?_⟩
    linarith [mul_le_mul_of_nonneg_left h1 hγ.le,
      mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le h1) hb.le]
  have hblock : ∀ k : ℕ, P {ω | ∃ n ≤ ⌊(r * (b * r ^ k)) ^ 2⌋₊,
        ∑ i ∈ Finset.range n, ξ i ω ≤ -(γ * (b * r ^ k) ^ 2 + b * (b * r ^ k))} ≤
      ENNReal.ofReal (gaussianPDFReal 0 1 b / b * (2 * √(exp 1) * r) * exp (-(z * r ^ k))) := by
    intro k
    have hzk : z * r ^ k = b ^ 2 / (b ^ 2 + 1) * (b * γ * (b * r ^ k)) := by rw [hz]; ring
    have hbM : b ≤ b * r ^ k := le_mul_of_one_le_right hb.le (one_le_pow₀ hr1.le)
    rw [hzk, ← ofReal_measureReal (measure_ne_top _ _)]
    generalize b * r ^ k = M at hbM ⊢
    have hM : 0 < M := hb.trans_le hbM
    refine ENNReal.ofReal_le_ofReal ?_
    have hm1 : 1 ≤ ⌊(r * M) ^ 2⌋₊ := Nat.le_floor (by
      calc ((1 : ℕ) : ℝ) ≤ r ^ 2 * b ^ 2 := by rw [hr2]; field_simp; push_cast; linarith
        _ ≤ (r * M) ^ 2 := by rw [mul_pow]; gcongr)
    set w := (b + γ * M) / r with hw
    have hw0 : 0 < w := by positivity
    -- `φ(w) ≤ √e φ(b) e^{-υ b γ M}` and `1 / w ≤ r / b`
    have hφ : gaussianPDFReal 0 1 w ≤
        gaussianPDFReal 0 1 b * (√(exp 1) * exp (-(b ^ 2 / (b ^ 2 + 1) * (b * γ * M)))) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        TauCeti.Probability.gaussianPDFReal_zero_one, ← exp_half, mul_assoc, ← exp_add, ← exp_add]
      have hw2 : w ^ 2 = b ^ 2 - b ^ 2 / (b ^ 2 + 1) +
          b ^ 2 / (b ^ 2 + 1) * (2 * (b * γ * M) + (γ * M) ^ 2) := by
        rw [hw, div_pow, hr2]; field_simp; ring
      have h2 : b ^ 2 / (b ^ 2 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h3 : 0 ≤ b ^ 2 / (b ^ 2 + 1) * (γ * M) ^ 2 := by positivity
      gcongr
      rw [hw2]
      linarith
    calc _ ≤ 2 * cdf (gaussianReal 0 1) (-w) := by
          refine (measureReal_exists_le_le_two_mul hξm hξind hξ _ _).trans ?_
          rw [measureReal_sum_range_le hξind hξ (by omega), neg_div]
          refine mul_le_mul_of_nonneg_left (monotone_cdf _ (neg_le_neg ?_)) zero_le_two
          rw [hw, le_div_iff₀ (sqrt_pos.2 (by exact_mod_cast hm1))]
          calc _ ≤ (b + γ * M) / r * (r * M) := by
                gcongr
                exact sqrt_le_iff.2 ⟨by positivity, Nat.floor_le (by positivity)⟩
            _ = _ := by field_simp; ring
      _ ≤ 2 * (gaussianPDFReal 0 1 w * (r / (b + γ * M))) := by
          rw [← one_div_div (b + γ * M), mul_one_div]
          exact mul_le_mul_of_nonneg_left (cdf_neg_le_gaussianPDFReal_div hw0) zero_le_two
      _ ≤ 2 * (gaussianPDFReal 0 1 b *
            (√(exp 1) * exp (-(b ^ 2 / (b ^ 2 + 1) * (b * γ * M)))) * (r / b)) := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  have hlogr : 1 / log r ≤ 2 * (b ^ 2 + 1) := by
    have h2 := one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + 1 / b ^ 2)
    have h3 : 1 - (1 + 1 / b ^ 2)⁻¹ = 1 / (b ^ 2 + 1) := by field_simp; ring
    rw [h3, div_le_iff₀ (by positivity)] at h2
    rw [hr, log_sqrt (by positivity), one_div_div, div_le_iff₀ (log_pos (by linarith))]
    linarith
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum hblock).trans (ENNReal.tsum_le_of_sum_range_le fun K ↦ ?_)))
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hL0 : 0 ≤ log (1 + 1 / z) := log_nonneg (by linarith [show 0 ≤ 1 / z by positivity])
  calc _ ≤ gaussianPDFReal 0 1 b / b * (2 * √(exp 1) * r) *
        (exp (-z) * (1 + log (1 + 1 / z) * (1 / log r))) := by
        rw [mul_one_div]
        exact mul_le_mul_of_nonneg_left (sum_range_exp_neg_mul_pow_le hz0 hr1 K) (by positivity)
    _ ≤ gaussianPDFReal 0 1 b / b * (2 * √(exp 1) * r) *
        (exp (-z) * (1 + log (1 + 1 / z) * (2 * (b ^ 2 + 1)))) := by gcongr
    _ = _ := by ring

end Block

/-- [INC-P009, Lemma `lem:raised-crossing`] For a random walk with `𝒩(0, 1)` steps, `ϑ ∈ (0, 1]`,
`ℓ > 0` and `γ > 0`, with `b = √(2ℓ)`, `y = b² γ`, `υ = b² / (b² + 1)`: the probability of a
crossing `S_n ≤ -γ n - B(ℓ, n) √n` at some `n ≥ 1` is at most
`φ(b)/b [M_ϑ(ℓ, y) + (ℓ + 1) e^{-y/√2}
+ 2 √e √(1 + b⁻²) (1 + 2 (b² + 1) log(1 + 1/(υ y))) e^{-υ y}]`. -/
theorem raised_crossing {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {γ : ℝ} (hγ : 0 < γ) :
    let b := √(2 * ℓ)
    let y := b ^ 2 * γ
    let υ := b ^ 2 / (b ^ 2 + 1)
    let M := min (ℓ / (ϑ + 1) + 2)
      (4 * ℓ ^ (1 - ϑ) / y ^ 2 + 2 ^ (ϑ + 2) * Real.Gamma (2 * ϑ + 2) * ℓ / y ^ (2 * ϑ + 2))
    ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ ∑ i ∈ Finset.range n, ξ i ω ≤
        -γ * n - √(2 * (ℓ + ϑ * Real.posLog (ℓ / n))) * √(n : ℝ)} ≤
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 b / b *
        (M + (ℓ + 1) * Real.exp (-(y / √2)) +
          2 * √(Real.exp 1) * √(1 + 1 / b ^ 2) *
            (1 + 2 * (b ^ 2 + 1) * Real.log (1 + 1 / (υ * y))) * Real.exp (-(υ * y)))) := by
  intro b y υ M
  have hb0 : 0 < b := sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = 2 * ℓ := sq_sqrt (by positivity)
  have hy0 : 0 < y := by positivity
  have hφ0 : 0 ≤ gaussianPDFReal 0 1 b / b := div_nonneg (gaussianPDFReal_nonneg 0 1 b) hb0.le
  set B : ℕ → ℝ := fun n ↦ √(2 * (ℓ + ϑ * log⁺ (ℓ / n))) with hB
  have hbB : ∀ n, b ≤ B n := fun n ↦ sqrt_le_sqrt (by
    have : 0 ≤ ϑ * log⁺ (ℓ / n) := mul_nonneg hϑ.le posLog_nonneg
    linarith)
  -- the crossing at the count `n + 1`
  let A : ℕ → Set Ω := fun n ↦ {ω | ∑ i ∈ Finset.range (n + 1), ξ i ω ≤
    -γ * ((n + 1 : ℕ) : ℝ) - B (n + 1) * √((n + 1 : ℕ) : ℝ)}
  have hA : ∀ n, ℙ (A n) = ENNReal.ofReal
      (cdf (gaussianReal 0 1) (-(B (n + 1) + γ * √((n : ℝ) + 1)))) := by
    intro n
    rw [← ofReal_measureReal (measure_ne_top _ _),
      measureReal_sum_range_le hξind hξ (Nat.succ_ne_zero n)]
    have hs : 0 < √(((n + 1 : ℕ) : ℝ)) := sqrt_pos.2 (by positivity)
    have hs2 : (((n + 1 : ℕ) : ℝ)) = √(((n + 1 : ℕ) : ℝ)) ^ 2 := (sq_sqrt (by positivity)).symm
    congr 2
    rw [div_eq_iff hs.ne', show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    linear_combination (-γ) * hs2
  have hU : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ n ∈ s, cdf (gaussianReal 0 1)
        (-(B (n + 1) + γ * √((n : ℝ) + 1))) ≤ gaussianPDFReal 0 1 b / b * f n) →
      ℙ (⋃ n ∈ s, A n) ≤ ENNReal.ofReal (gaussianPDFReal 0 1 b / b * ∑ n ∈ s, f n) := fun s f h ↦ by
    refine (measure_biUnion_finset_le _ _).trans ?_
    simp_rw [hA]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ cdf_nonneg _ _, Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum h)
  have hsub : {ω | ∃ n : ℕ, 1 ≤ n ∧ ∑ i ∈ Finset.range n, ξ i ω ≤ -γ * n - B n * √(n : ℝ)} ⊆
      ((⋃ n ∈ Finset.range ⌊ℓ⌋₊, A n) ∪ ⋃ n ∈ Finset.Ico ⌊ℓ⌋₊ ⌊2 * ℓ⌋₊, A n) ∪
        {ω | ∃ n : ℕ, b ^ 2 < n ∧ ∑ i ∈ Finset.range n, ξ i ω ≤ -γ * n - b * √(n : ℝ)} := by
    rintro ω ⟨n, hn, hle⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rcases lt_or_ge k ⌊ℓ⌋₊ with h1 | h1
    · exact Or.inl (Or.inl (Set.mem_biUnion (Finset.mem_range.2 h1) hle))
    rcases lt_or_ge k ⌊2 * ℓ⌋₊ with h2 | h2
    · exact Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_Ico.2 ⟨h1, h2⟩) hle))
    · refine Or.inr ⟨k + 1, ?_, hle.trans ?_⟩
      · rw [hb2]
        exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ h2)
      · have := mul_le_mul_of_nonneg_right (hbB (k + 1)) (sqrt_nonneg ((k + 1 : ℕ) : ℝ))
        linarith
  -- (a) the counts `n ≤ ℓ`
  have ha : ℙ (⋃ n ∈ Finset.range ⌊ℓ⌋₊, A n) ≤ ENNReal.ofReal (gaussianPDFReal 0 1 b / b * M) := by
    refine (hU _ (fun n ↦ (((n : ℝ) + 1) / ℓ) ^ ϑ * exp (-(b * γ * √((n : ℝ) + 1)))) fun n hn ↦
      ?_).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((sum_rpow_mul_exp_le hϑ hϑ₁ hℓ
        (by positivity : 0 < b * γ)).trans_eq ?_) hφ0))
    · have hnℓ : (n : ℝ) + 1 ≤ ℓ := by
        exact_mod_cast (Nat.le_floor_iff hℓ.le).1 (Nat.succ_le_of_lt (Finset.mem_range.1 hn))
      have := cdf_neg_raised_le (u := γ * √((n : ℝ) + 1)) hϑ (by positivity) hnℓ (by positivity)
      simp only [hB, Nat.cast_add, Nat.cast_one]
      rwa [mul_assoc b γ]
    -- the second entry in terms of `y`
    have hc2 : (b * γ) ^ 2 = y ^ 2 / (2 * ℓ) := by
      simp only [y]; rw [mul_pow, mul_pow, hb2]; field_simp
    have hc3 : (b * γ) ^ (2 * ϑ + 2) = y ^ (2 * ϑ + 2) / (2 * ℓ) ^ (ϑ + 1) := by
      have h1 : ∀ x : ℝ, 0 < x → x ^ (2 * ϑ + 2) = (x ^ 2) ^ (ϑ + 1) := fun x hx ↦ by
        rw [← rpow_natCast x 2, ← rpow_mul hx.le]; congr 1; push_cast; ring
      rw [h1 _ (by positivity), h1 y hy0, hc2, div_rpow (by positivity) (by positivity)]
    simp only [M]
    congr 1
    have h2 : ℓ ^ (1 - ϑ) = ℓ * ℓ ^ (-ϑ) := by
      rw [sub_eq_add_neg, rpow_add hℓ, rpow_one]
    have h3 : (2 * ℓ) ^ (ϑ + 1) = 2 ^ ϑ * 2 * (ℓ ^ ϑ * ℓ) := by
      rw [mul_rpow zero_le_two hℓ.le, rpow_add two_pos, rpow_add hℓ, rpow_one, rpow_one]
    have h4 : (2 : ℝ) ^ (ϑ + 2) = 2 ^ ϑ * 4 := by
      rw [rpow_add two_pos]; norm_num
    have h5 : ℓ ^ (-ϑ) * ℓ ^ ϑ = 1 := by rw [← rpow_add hℓ]; simp
    have hy2 : 0 < y ^ (2 * ϑ + 2) := by positivity
    rw [hc2, hc3, h2, h3, h4]
    field_simp
    linear_combination (4 * Gamma (2 * (ϑ + 1)) * 2 ^ ϑ * y ^ 2) * h5
  -- (b) the counts `ℓ < n ≤ 2ℓ`
  have hbb : ℙ (⋃ n ∈ Finset.Ico ⌊ℓ⌋₊ ⌊2 * ℓ⌋₊, A n) ≤
      ENNReal.ofReal (gaussianPDFReal 0 1 b / b * ((ℓ + 1) * exp (-(y / √2)))) := by
    refine (hU _ (fun _ ↦ exp (-(y / √2))) fun n hn ↦ ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hφ0))
    · have hnℓ : ℓ ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one ℓ).le.trans
        (by exact_mod_cast Nat.succ_le_succ (Finset.mem_Ico.1 hn).1)
      have hy : y / √2 = b * (γ * √ℓ) := by
        have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
        have h3 : b = √2 * √ℓ := sqrt_mul zero_le_two _
        rw [div_eq_iff (by positivity)]
        simp only [y, h3]
        ring
      calc _ ≤ cdf (gaussianReal 0 1) (-(b + γ * √ℓ)) :=
            monotone_cdf _ (neg_le_neg (add_le_add (hbB (n + 1)) (by gcongr)))
        _ ≤ _ := by rw [hy]; exact cdf_neg_add_le hb0 (by positivity)
    · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (Nat.floor_mono (by linarith))]
      gcongr
      linarith [Nat.floor_le (by positivity : 0 ≤ 2 * ℓ), Nat.lt_floor_add_one ℓ]
  have hL0 : 0 ≤ log (1 + 1 / (υ * y)) :=
    log_nonneg (by linarith [show 0 ≤ 1 / (υ * y) by positivity])
  have hM0 : 0 ≤ M := le_min (by positivity) (by
    have := Gamma_pos_of_pos (by linarith : 0 < 2 * ϑ + 2)
    positivity)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add ha hbb))
    (measure_crossing_large_le hξm hξ hξind hb0 hγ)).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, ← mul_add]

end Incognita.P009
