/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.Crossing
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SumIntegralComparisons

/-! # P009, `lem:2b-gauss`: Gaussian tails

[INC-P009, Lemma `lem:2b-gauss`], items (a), (b) and (c):

* `cdf_neg_add_le`: (a), `Φ̄(b + u) ≤ (φ(b) / b) e^{-bu}` for `b > 0` and `u ≥ 0`;
* `tsum_exp_neg_mul_sqrt_le`: (b), `∑_{k ≥ 1} e^{-ξ √k} ≤ e^{-ξ} (1 + 2 (1 + ξ) / ξ²)` for `ξ > 0`,
  by comparison with `∫_1^∞ e^{-ξ √x} dx`, whose antiderivative is
  `-2 (√x / ξ + 1 / ξ²) e^{-ξ √x}`; and `mul_tsum_cdf_neg_add_mul_sqrt_le`, its consequence
  `T x² ∑_{k ≥ 1} Φ̄(b + x √k) ≤ (2 T φ(b) / b³) χ(bx)`, `χ(ξ) = (ξ²/2 + ξ + 1) e^{-ξ}`;
* `pstar_le_two_mul_sqrt_two_mul_exp`: (c), for `b ≥ 1` and `m ≥ 1`, the crossing bound
  `p*(b, m)` of [INC-P009, Lemma `lem:crossing`(ii)] is at most
  `2 √(2e) ((b² + 1) log m + 1) φ(b) / b`, from its value at `η = 1 / b²`; the tail factor is
  `cdf_neg_div_sqrt_le_sqrt_two_mul_exp`, `Φ̄(b / √(1 + 1/b²)) ≤ √(2e) φ(b) / b`.

As in `Incognita.P009.Crossing`, `Φ̄(x)` is `cdf (gaussianReal 0 1) (-x)`, `φ` is
`gaussianPDFReal 0 1`, and `p*(b, m)` is the infimum over `η ∈ (0, ∞)` of
`2 (⌊log m / log (1 + η)⌋ + 1) Φ̄(b / √(1 + η))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set

namespace Incognita.P009

/-- Mills' inequality in the form `Φ̄(v) ≤ φ(v) / v`, for `v > 0`. -/
lemma cdf_neg_le_gaussianPDFReal_div {v : ℝ} (hv : 0 < v) :
    cdf (gaussianReal 0 1) (-v) ≤ gaussianPDFReal 0 1 v / v := by
  have hcdf : cdf (gaussianReal 0 1) (-v) = (gaussianReal 0 1).real (Ici v) := by
    rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero]; simp
  rw [hcdf]
  exact LMLExplore.measureReal_Ici_gaussianReal_zero_one_le_div hv

/-- **[INC-P009, Lemma `lem:2b-gauss`(a)]**: `Φ̄(b + u) ≤ (φ(b) / b) e^{-bu}` for `b > 0` and
`u ≥ 0`, by Mills' inequality at `b + u` and `φ(b + u) = φ(b) e^{-bu - u²/2}`. -/
theorem cdf_neg_add_le {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) :
    cdf (gaussianReal 0 1) (-(b + u)) ≤ gaussianPDFReal 0 1 b / b * exp (-(b * u)) := by
  have hbu : 0 < b + u := by linarith
  have hφ : gaussianPDFReal 0 1 (b + u) ≤ gaussianPDFReal 0 1 b * exp (-(b * u)) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← exp_add]
    gcongr
    nlinarith [sq_nonneg u]
  have hinv : 1 / (b + u) ≤ 1 / b := one_div_le_one_div_of_le hb (by linarith)
  calc cdf (gaussianReal 0 1) (-(b + u)) ≤ gaussianPDFReal 0 1 (b + u) / (b + u) :=
        cdf_neg_le_gaussianPDFReal_div hbu
    _ = gaussianPDFReal 0 1 (b + u) * (1 / (b + u)) := by ring
    _ ≤ gaussianPDFReal 0 1 b * exp (-(b * u)) * (1 / b) :=
        mul_le_mul hφ hinv (by positivity)
          (mul_nonneg (gaussianPDFReal_nonneg 0 1 b) (exp_pos _).le)
    _ = gaussianPDFReal 0 1 b / b * exp (-(b * u)) := by ring

/-- `-2 (√x / ξ + 1 / ξ²) e^{-ξ √x}` has the derivative `e^{-ξ √x}` at `x > 0`. -/
lemma hasDerivAt_exp_neg_mul_sqrt_antideriv {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    HasDerivAt (fun x ↦ -2 * (√x / ξ + 1 / ξ ^ 2) * exp (-(ξ * √x))) (exp (-(ξ * √x))) x := by
  have hs : √x ≠ 0 := (sqrt_pos.2 hx).ne'
  have h1 := hasDerivAt_sqrt hx.ne'
  have h2 : HasDerivAt (fun x ↦ -2 * (√x / ξ + 1 / ξ ^ 2)) (-2 * (1 / (2 * √x) / ξ)) x :=
    ((h1.div_const ξ).add_const _).const_mul _
  have h3 : HasDerivAt (fun x ↦ exp (-(ξ * √x))) (exp (-(ξ * √x)) * -(ξ * (1 / (2 * √x)))) x :=
    ((h1.const_mul ξ).neg).exp
  convert h2.mul h3 using 1
  field_simp
  ring

/-- The partial sums of `∑_{k ≥ 1} e^{-ξ √k}` are at most `e^{-ξ} (1 + 2 (1 + ξ) / ξ²)`, for
`ξ > 0`. -/
lemma sum_range_exp_neg_mul_sqrt_le {ξ : ℝ} (hξ : 0 < ξ) (N : ℕ) :
    ∑ k ∈ Finset.range N, exp (-(ξ * √((k : ℝ) + 1))) ≤ exp (-ξ) * (1 + 2 * (1 + ξ) / ξ ^ 2) := by
  set f : ℝ → ℝ := fun x ↦ exp (-(ξ * √x)) with hf
  set F : ℝ → ℝ := fun x ↦ -2 * (√x / ξ + 1 / ξ ^ 2) * exp (-(ξ * √x)) with hF
  have hanti : Antitone f := fun x y hxy ↦ by
    simp only [hf]
    gcongr
  rcases N with _ | M
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  rw [Finset.sum_range_succ']
  -- the terms `k ≥ 2` are below `∫_1^{1+M} e^{-ξ √x} dx = F(1 + M) - F(1) ≤ -F(1)`
  have hsum : ∑ i ∈ Finset.range M, f (1 + ↑(i + 1)) ≤ ∫ x in (1 : ℝ)..1 + M, f x :=
    (hanti.antitoneOn _).sum_le_integral
  have hint : ∫ x in (1 : ℝ)..1 + M, f x = F (1 + M) - F 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_)
      (by simp only [hf]; exact (by fun_prop : Continuous f).intervalIntegrable _ _)
    have : (1 : ℝ) ≤ x := by
      rw [uIcc_of_le (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])] at hx
      exact hx.1
    exact hasDerivAt_exp_neg_mul_sqrt_antideriv hξ (by linarith)
  have hFN : F (1 + M) ≤ 0 := by
    simp only [hF]
    have : 0 ≤ √(1 + (M : ℝ)) / ξ + 1 / ξ ^ 2 := by positivity
    have := exp_pos (-(ξ * √(1 + (M : ℝ))))
    nlinarith
  have hF1 : -F 1 = exp (-ξ) * (2 * (1 + ξ) / ξ ^ 2) := by
    simp only [hF, sqrt_one, mul_one]
    field_simp
    ring
  have hterm : ∀ i ∈ Finset.range M, exp (-(ξ * √(((i + 1 : ℕ) : ℝ) + 1))) = f (1 + ↑(i + 1)) :=
    fun i _ ↦ by simp only [hf, add_comm (1 : ℝ)]
  rw [Finset.sum_congr rfl hterm]
  simp only [Nat.cast_zero, zero_add, sqrt_one, mul_one]
  nlinarith

/-- **[INC-P009, Lemma `lem:2b-gauss`(b)]**, the sum: for `ξ > 0`,
`∑_{k ≥ 1} e^{-ξ √k} ≤ e^{-ξ} (1 + 2 (1 + ξ) / ξ²)`; the series converges. -/
theorem tsum_exp_neg_mul_sqrt_le {ξ : ℝ} (hξ : 0 < ξ) :
    Summable (fun k : ℕ ↦ exp (-(ξ * √((k : ℝ) + 1)))) ∧
      ∑' k : ℕ, exp (-(ξ * √((k : ℝ) + 1))) ≤ exp (-ξ) * (1 + 2 * (1 + ξ) / ξ ^ 2) :=
  ⟨summable_of_sum_range_le (fun _ ↦ (exp_pos _).le) (sum_range_exp_neg_mul_sqrt_le hξ),
    Real.tsum_le_of_sum_range_le (fun _ ↦ (exp_pos _).le) (sum_range_exp_neg_mul_sqrt_le hξ)⟩

/-- **[INC-P009, Lemma `lem:2b-gauss`(b)]**, the consequence: for `b > 0`, `x > 0` and `T ≥ 0`,
`T x² ∑_{k ≥ 1} Φ̄(b + x √k) ≤ (2 T φ(b) / b³) χ(bx)`, with `χ(ξ) = (ξ²/2 + ξ + 1) e^{-ξ}` (the
paper's `T ≥ 1` is not used); the series converges. -/
theorem mul_tsum_cdf_neg_add_mul_sqrt_le {b x T : ℝ} (hb : 0 < b) (hx : 0 < x) (hT : 0 ≤ T) :
    Summable (fun k : ℕ ↦ cdf (gaussianReal 0 1) (-(b + x * √((k : ℝ) + 1)))) ∧
      T * x ^ 2 * ∑' k : ℕ, cdf (gaussianReal 0 1) (-(b + x * √((k : ℝ) + 1))) ≤
        2 * T * gaussianPDFReal 0 1 b / b ^ 3 *
          (((b * x) ^ 2 / 2 + b * x + 1) * exp (-(b * x))) := by
  have hξ : 0 < b * x := mul_pos hb hx
  obtain ⟨hs, hle⟩ := tsum_exp_neg_mul_sqrt_le hξ
  have hterm : ∀ k : ℕ, cdf (gaussianReal 0 1) (-(b + x * √((k : ℝ) + 1))) ≤
      gaussianPDFReal 0 1 b / b * exp (-(b * x * √((k : ℝ) + 1))) := fun k ↦ by
    rw [mul_assoc]
    exact cdf_neg_add_le hb (by positivity)
  have hs' : Summable (fun k : ℕ ↦ gaussianPDFReal 0 1 b / b * exp (-(b * x * √((k : ℝ) + 1)))) :=
    hs.mul_left _
  have hsum : Summable (fun k : ℕ ↦ cdf (gaussianReal 0 1) (-(b + x * √((k : ℝ) + 1)))) :=
    Summable.of_nonneg_of_le (fun _ ↦ cdf_nonneg _ _) hterm hs'
  refine ⟨hsum, ?_⟩
  have hc : 0 ≤ gaussianPDFReal 0 1 b / b := div_nonneg (gaussianPDFReal_nonneg 0 1 b) hb.le
  have htsum : ∑' k : ℕ, cdf (gaussianReal 0 1) (-(b + x * √((k : ℝ) + 1))) ≤
      gaussianPDFReal 0 1 b / b * (exp (-(b * x)) * (1 + 2 * (1 + b * x) / (b * x) ^ 2)) := by
    calc ∑' k : ℕ, cdf (gaussianReal 0 1) (-(b + x * √((k : ℝ) + 1)))
        ≤ ∑' k : ℕ, gaussianPDFReal 0 1 b / b * exp (-(b * x * √((k : ℝ) + 1))) :=
          hsum.tsum_le_tsum hterm hs'
      _ = gaussianPDFReal 0 1 b / b * ∑' k : ℕ, exp (-(b * x * √((k : ℝ) + 1))) := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left hle hc
  have hTx : 0 ≤ T * x ^ 2 := by positivity
  calc T * x ^ 2 * ∑' k : ℕ, cdf (gaussianReal 0 1) (-(b + x * √((k : ℝ) + 1)))
      ≤ T * x ^ 2 * (gaussianPDFReal 0 1 b / b *
          (exp (-(b * x)) * (1 + 2 * (1 + b * x) / (b * x) ^ 2))) :=
        mul_le_mul_of_nonneg_left htsum hTx
    _ = 2 * T * gaussianPDFReal 0 1 b / b ^ 3 *
          (((b * x) ^ 2 / 2 + b * x + 1) * exp (-(b * x))) := by
        field_simp
        ring

/-- The tail factor of [INC-P009, Lemma `lem:2b-gauss`(c)]: for `b ≥ 1`, with
`v = b / √(1 + 1/b²)`, `v² ≥ b² - 1` and `v ≥ b / √2`, so `Φ̄(v) ≤ φ(v) / v ≤ √(2e) φ(b) / b`. -/
lemma cdf_neg_div_sqrt_le_sqrt_two_mul_exp {b : ℝ} (hb : 1 ≤ b) :
    cdf (gaussianReal 0 1) (-(b / √(1 + 1 / b ^ 2))) ≤
      √(2 * exp 1) * (gaussianPDFReal 0 1 b / b) := by
  have hb0 : 0 < b := by linarith
  set v := b / √(1 + 1 / b ^ 2) with hvdef
  have hs : 0 < √(1 + 1 / b ^ 2) := sqrt_pos.2 (by positivity)
  have hv0 : 0 < v := div_pos hb0 hs
  -- `v² = b⁴ / (b² + 1)`
  have hv2 : v ^ 2 = b ^ 4 / (b ^ 2 + 1) := by
    rw [hvdef, div_pow, sq_sqrt (by positivity)]
    field_simp
  have hv2' : b ^ 2 - 1 ≤ v ^ 2 := by
    rw [hv2, le_div_iff₀ (by positivity)]; nlinarith
  have hv2'' : b ^ 2 / 2 ≤ v ^ 2 := by
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    rw [hv2, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg b)]
  -- `1 / v ≤ √2 / b`
  have hinv : 1 / v ≤ √2 / b := by
    have hbv : b / √2 ≤ v := by
      rw [← sqrt_sq hv0.le, ← sqrt_sq hb0.le, ← sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact sqrt_le_sqrt hv2''
    calc 1 / v ≤ 1 / (b / √2) := one_div_le_one_div_of_le (by positivity) hbv
      _ = √2 / b := by field_simp
  have hφ : gaussianPDFReal 0 1 v ≤ exp (1 / 2) * gaussianPDFReal 0 1 b := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one, mul_left_comm, ← exp_add]
    gcongr
    linarith
  have he : √(2 * exp 1) = √2 * exp (1 / 2) := by
    rw [sqrt_mul (by norm_num), ← exp_half]
  calc cdf (gaussianReal 0 1) (-v) ≤ gaussianPDFReal 0 1 v / v :=
        cdf_neg_le_gaussianPDFReal_div hv0
    _ = gaussianPDFReal 0 1 v * (1 / v) := by ring
    _ ≤ exp (1 / 2) * gaussianPDFReal 0 1 b * (√2 / b) :=
        mul_le_mul hφ hinv (by positivity)
          (mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg 0 1 b))
    _ = √(2 * exp 1) * (gaussianPDFReal 0 1 b / b) := by rw [he]; ring

/-- **[INC-P009, Lemma `lem:2b-gauss`(c)]**: for `b ≥ 1` and `m ≥ 1`, the crossing bound
`p*(b, m)` of [INC-P009, Lemma `lem:crossing`(ii)] is at most
`2 √(2e) ((b² + 1) log m + 1) φ(b) / b`, from its value at `η = 1 / b²`. -/
theorem pstar_le_two_mul_sqrt_two_mul_exp {b : ℝ} (hb : 1 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    ⨅ η : Ioi (0 : ℝ), 2 * (⌊log m / log (1 + (η : ℝ))⌋₊ + 1) *
        cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ)))) ≤
      2 * √(2 * exp 1) * ((b ^ 2 + 1) * log m + 1) * (gaussianPDFReal 0 1 b / b) := by
  have hb0 : 0 < b := by linarith
  have hlogm : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm)
  have hbdd : BddBelow (Set.range fun η : Ioi (0 : ℝ) ↦
      2 * (⌊log m / log (1 + (η : ℝ))⌋₊ + 1 : ℝ) *
        cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))) :=
    ⟨0, by rintro _ ⟨η, rfl⟩; exact mul_nonneg (by positivity) (cdf_nonneg _ _)⟩
  refine (ciInf_le hbdd ⟨1 / b ^ 2, (by positivity : (0 : ℝ) < 1 / b ^ 2)⟩).trans ?_
  -- the number of blocks: `log(1 + η) ≥ η / (1 + η) = 1 / (b² + 1)`
  have hl : 1 / (b ^ 2 + 1) ≤ log (1 + 1 / b ^ 2) := by
    have h := one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + 1 / b ^ 2)
    have : 1 - (1 + 1 / b ^ 2)⁻¹ = 1 / (b ^ 2 + 1) := by field_simp; ring
    linarith
  have hlpos : 0 < log (1 + 1 / b ^ 2) :=
    (by positivity : (0 : ℝ) < 1 / (b ^ 2 + 1)).trans_le hl
  have hfl : (⌊log m / log (1 + 1 / b ^ 2)⌋₊ : ℝ) + 1 ≤ (b ^ 2 + 1) * log m + 1 := by
    have h1 := Nat.floor_le (div_nonneg hlogm hlpos.le)
    have h2 : log m / log (1 + 1 / b ^ 2) ≤ (b ^ 2 + 1) * log m := by
      rw [div_le_iff₀ hlpos]
      have : 1 ≤ (b ^ 2 + 1) * log (1 + 1 / b ^ 2) := by
        rw [div_le_iff₀ (by positivity)] at hl; linarith
      nlinarith
    linarith
  have hc := cdf_neg_div_sqrt_le_sqrt_two_mul_exp hb
  have hc0 := cdf_nonneg (gaussianReal 0 1) (-(b / √(1 + 1 / b ^ 2)))
  calc 2 * ((⌊log m / log (1 + 1 / b ^ 2)⌋₊ : ℝ) + 1) *
        cdf (gaussianReal 0 1) (-(b / √(1 + 1 / b ^ 2)))
      ≤ 2 * ((b ^ 2 + 1) * log m + 1) * (√(2 * exp 1) * (gaussianPDFReal 0 1 b / b)) := by
        gcongr
    _ = 2 * √(2 * exp 1) * ((b ^ 2 + 1) * log m + 1) * (gaussianPDFReal 0 1 b / b) := by ring

end Incognita.P009
