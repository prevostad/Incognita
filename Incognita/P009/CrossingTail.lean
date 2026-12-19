/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.Probability.Distributions.Gaussian.Tail

/-! # P009, `lem:crossing`(iii)–(iv): Gaussian tail sums and `Ψ₂`

The analytic half of [INC-P009, Lemma `lem:crossing`]. With `Z ∼ 𝒩(0, 1)`,
`Φ = cdf (gaussianReal 0 1)`, `φ = gaussianPDFReal 0 1` and `Ψ₂(x) = E[(Z + x)₊²]` (written
`∫ z, max (z + x) 0 ^ 2 ∂𝒩(0, 1)`):

* `tsum_measure_mul_sqrt_lt_le`: for `Y` real and `c > 0`, `∑_{n ≥ 1} P(c √n < Y) ≤ E[Y₊²] / c²`
  (pointwise, the number of `n ≥ 1` with `c √n < Y` is at most `Y₊² / c²`);
* `tsum_cdf_sub_mul_sqrt_le`: hence `∑_{n ≥ 1} Φ(x - c √n) ≤ Ψ₂(x) / c²`, the sum-integral
  comparison of the proofs of (i) and (iv), here without an integral;
* `integral_max_add_sq_le`: `Ψ₂(b) ≤ b² + 1`, which gives (iv)
  (`tsum_cdf_sub_mul_sqrt_le_sq_add_one`);
* `integral_max_sub_sq_eq`: `Ψ₂(-b) = (1 + b²) Φ̄(b) - b φ(b)`;
* `one_sub_cdf_le_mills`: Mills' third-order bound `Φ̄(b) ≤ φ(b) (1/b - 1/b³ + 3/b⁵)`;
* `integral_max_sub_sq_le`: (iii), `Ψ₂(-b) ≤ φ(b) (2/b³ + 3/b⁵)` for `b > 0`.

`Φ̄(x)` is written `cdf (gaussianReal 0 1) (-x)` or `1 - cdf (gaussianReal 0 1) x`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Real Set TauCeti.Probability

open scoped ENNReal NNReal

namespace Incognita.P009

/-- The number of `n < k` with `n + 1 < t` is at most `t`. -/
lemma card_filter_add_one_lt_le (k : ℕ) (t : ℝ) :
    (((Finset.range k).filter fun n : ℕ ↦ ((n : ℝ) + 1 < t)).card : ℝ) ≤ max t 0 := by
  set A := (Finset.range k).filter fun n : ℕ ↦ ((n : ℝ) + 1 < t)
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  · have hsub : A ⊆ Finset.range (A.max' h + 1) := fun n hn ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (A.le_max' n hn))
    have hcard : (A.card : ℝ) ≤ A.max' h + 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range _).le
    have hmax : ((A.max' h : ℕ) : ℝ) + 1 < t := (Finset.mem_filter.1 (A.max'_mem h)).2
    exact (hcard.trans hmax.le).trans (le_max_left _ _)

/-- Pointwise count: `#{n ≥ 1 : c √n < y} ≤ y₊² / c²`, as a sum of indicators. -/
lemma tsum_indicator_mul_sqrt_lt_le {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ∑' n : ℕ, (if c * √((n : ℝ) + 1) < y then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (max y 0 ^ 2 / c ^ 2) := by
  refine ENNReal.tsum_le_of_sum_range_le fun k ↦ ?_
  have hle : ∀ n : ℕ, c * √((n : ℝ) + 1) < y → (n : ℝ) + 1 < max y 0 ^ 2 / c ^ 2 := by
    intro n hn
    have hy : 0 < y := (mul_nonneg hc.le (sqrt_nonneg _)).trans_lt hn
    rw [max_eq_left hy.le, lt_div_iff₀ (by positivity)]
    have h2 : (c * √((n : ℝ) + 1)) ^ 2 < y ^ 2 :=
      pow_lt_pow_left₀ hn (by positivity) two_ne_zero
    rwa [mul_pow, sq_sqrt (by positivity), mul_comm] at h2
  calc ∑ n ∈ Finset.range k, (if c * √((n : ℝ) + 1) < y then (1 : ℝ≥0∞) else 0)
      ≤ ∑ n ∈ Finset.range k, (if (n : ℝ) + 1 < max y 0 ^ 2 / c ^ 2 then (1 : ℝ≥0∞) else 0) :=
        Finset.sum_le_sum fun n _ ↦ by
          by_cases h1 : c * √((n : ℝ) + 1) < y
          · simp [h1, hle n h1]
          · simp [h1]
    _ = (((Finset.range k).filter fun n : ℕ ↦ ((n : ℝ) + 1 < max y 0 ^ 2 / c ^ 2)).card :
          ℝ≥0∞) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
    _ ≤ ENNReal.ofReal (max y 0 ^ 2 / c ^ 2) := by
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ((card_filter_add_one_lt_le k _).trans ?_)
        exact (max_eq_left (by positivity)).le

/-- **Tail sums of a square-integrable variable**: `∑_{n ≥ 1} P(c √n < Y) ≤ E[Y₊²] / c²` for
`c > 0` [INC-P009, proofs of Lemma `lem:crossing`(i) and (iv)]: the paper compares the sum with
`∫_0^∞ P(c √x < Y) dx`; here the count of the `n` is bounded pointwise. -/
lemma tsum_measure_mul_sqrt_lt_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (ν : Measure Ω)
    {Y : Ω → ℝ} (hY : Measurable Y) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, ν {ω | c * √((n : ℝ) + 1) < Y ω} ≤
      ∫⁻ ω, ENNReal.ofReal (max (Y ω) 0 ^ 2 / c ^ 2) ∂ν := by
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | c * √((n : ℝ) + 1) < Y ω} := fun n ↦
    measurableSet_lt measurable_const hY
  calc ∑' n : ℕ, ν {ω | c * √((n : ℝ) + 1) < Y ω}
      = ∑' n : ℕ, ∫⁻ ω, {ω | c * √((n : ℝ) + 1) < Y ω}.indicator 1 ω ∂ν := by
        congr 1; ext n; rw [lintegral_indicator_one (hmeas n)]
    _ = ∫⁻ ω, ∑' n : ℕ, {ω | c * √((n : ℝ) + 1) < Y ω}.indicator 1 ω ∂ν :=
        (lintegral_tsum fun n ↦ (measurable_one.indicator (hmeas n)).aemeasurable).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (max (Y ω) 0 ^ 2 / c ^ 2) ∂ν := by
        refine lintegral_mono fun ω ↦ ?_
        convert tsum_indicator_mul_sqrt_lt_le hc (Y ω) using 2 with n
        simp [Set.indicator_apply]

/-- `max (z + x) 0 ^ 2` is integrable under `𝒩(0, 1)`. -/
lemma integrable_max_add_sq (x : ℝ) :
    Integrable (fun z : ℝ ↦ max (z + x) 0 ^ 2) (gaussianReal 0 1) := by
  refine (LMLExplore.integrable_sub_sq_gaussianReal (-x)).mono' (by fun_prop)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sub_neg_eq_add]
  rcases le_total (z + x) 0 with h | h
  · rw [max_eq_right h]; simp [sq_nonneg]
  · rw [max_eq_left h]

/-- **Gaussian tail sums** [INC-P009, proofs of Lemma `lem:crossing`(i) and (iv)]: for `c > 0`,
`∑_{n ≥ 1} Φ(x - c √n) ≤ Ψ₂(x) / c²`, with `Ψ₂(x) = E[(Z + x)₊²]`; the series converges. -/
lemma tsum_cdf_sub_mul_sqrt_le (x : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ cdf (gaussianReal 0 1) (x - c * √((n : ℝ) + 1))) ∧
    ∑' n : ℕ, cdf (gaussianReal 0 1) (x - c * √((n : ℝ) + 1)) ≤
      (∫ z, max (z + x) 0 ^ 2 ∂gaussianReal 0 1) / c ^ 2 := by
  have hterm : ∀ n : ℕ, gaussianReal 0 1 {z | c * √((n : ℝ) + 1) < z + x} =
      ENNReal.ofReal (cdf (gaussianReal 0 1) (x - c * √((n : ℝ) + 1))) := by
    intro n
    have hset : {z : ℝ | c * √((n : ℝ) + 1) < z + x} = Ioi (c * √((n : ℝ) + 1) - x) := by
      ext z; simp [sub_lt_iff_lt_add]
    rw [hset, ← ofReal_measureReal (measure_ne_top _ _),
      measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
    congr 2
    simp
  have hbound := tsum_measure_mul_sqrt_lt_le (gaussianReal 0 1) (Y := fun z ↦ z + x)
    (by fun_prop) hc
  simp_rw [hterm] at hbound
  have hint : ∫⁻ z, ENNReal.ofReal (max (z + x) 0 ^ 2 / c ^ 2) ∂gaussianReal 0 1 =
      ENNReal.ofReal ((∫ z, max (z + x) 0 ^ 2 ∂gaussianReal 0 1) / c ^ 2) := by
    rw [← integral_div, ofReal_integral_eq_lintegral_ofReal ((integrable_max_add_sq x).div_const _)
      (ae_of_all _ fun z ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [hint] at hbound
  have hnn : ∀ n : ℕ, 0 ≤ cdf (gaussianReal 0 1) (x - c * √((n : ℝ) + 1)) := fun n ↦
    cdf_nonneg _ _
  have hfin : ∑' n : ℕ, ENNReal.ofReal (cdf (gaussianReal 0 1) (x - c * √((n : ℝ) + 1))) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hsum : Summable (fun n : ℕ ↦ cdf (gaussianReal 0 1) (x - c * √((n : ℝ) + 1))) := by
    simpa [ENNReal.toReal_ofReal (hnn _)] using ENNReal.summable_toReal hfin
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by
      exact div_nonneg (integral_nonneg fun z ↦ by positivity) (by positivity)),
    ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact hbound

/-- `Ψ₂(b) = E[(Z + b)₊²] ≤ E[(Z + b)²] = b² + 1` [INC-P009, proof of Lemma `lem:crossing`(iv)]. -/
lemma integral_max_add_sq_le (b : ℝ) :
    ∫ z, max (z + b) 0 ^ 2 ∂gaussianReal 0 1 ≤ b ^ 2 + 1 := by
  have h := LMLExplore.integral_sub_sq_gaussianReal (μ := 0) (v := 1) (-b)
  simp only [sub_neg_eq_add, zero_add, NNReal.coe_one] at h
  rw [add_comm (b ^ 2), ← h]
  refine integral_mono (integrable_max_add_sq b) ?_ fun z ↦ ?_
  · simpa using LMLExplore.integrable_sub_sq_gaussianReal (μ := 0) (v := 1) (-b)
  · rcases le_total (z + b) 0 with h | h
    · simp only [max_eq_right h]; nlinarith [sq_nonneg (z + b)]
    · simp only [max_eq_left h, le_refl]

/-- [INC-P009, Lemma `lem:crossing`(iv)], the analytic form: for `Δ > 0` and every `b`,
`∑_{s ≥ 1} Φ̄(√s Δ - b) ≤ (b² + 1) / Δ²` (`Φ̄(√s Δ - b) = Φ(b - Δ √s)`); the paper's `b > 0` is not
used. -/
lemma tsum_cdf_sub_mul_sqrt_le_sq_add_one (b : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Summable (fun s : ℕ ↦ cdf (gaussianReal 0 1) (b - Δ * √((s : ℝ) + 1))) ∧
    ∑' s : ℕ, cdf (gaussianReal 0 1) (b - Δ * √((s : ℝ) + 1)) ≤ (b ^ 2 + 1) / Δ ^ 2 := by
  obtain ⟨hs, h⟩ := tsum_cdf_sub_mul_sqrt_le b hΔ
  exact ⟨hs, h.trans (div_le_div_of_nonneg_right (integral_max_add_sq_le b) (by positivity))⟩

/-- The antiderivative of the proof of [INC-P009, Lemma `lem:crossing`(iii)]:
`H(z) = -φ(z) ((1 + b²) g(z) + z - 2b)` with Mills' function `g(z) = 1/z - 1/z³ + 3/z⁵` has the
derivative `φ(z) ((z - b)² + 15 (1 + b²) / z⁶)` for `z > 0`. -/
lemma hasDerivAt_millsAntideriv (b : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z ↦ -(gaussianPDFReal 0 1 z *
        ((1 + b ^ 2) * (1 / z - 1 / z ^ 3 + 3 / z ^ 5) + (z - 2 * b))))
      (gaussianPDFReal 0 1 z * ((z - b) ^ 2 + 15 * (1 + b ^ 2) / z ^ 6)) z := by
  have hz0 : z ≠ 0 := hz.ne'
  have h1 := (hasDerivAt_const z (1 : ℝ)).div (hasDerivAt_id z) hz0
  have h3 := (hasDerivAt_const z (1 : ℝ)).div (hasDerivAt_pow 3 z) (pow_ne_zero 3 hz0)
  have h5 := (hasDerivAt_const z (3 : ℝ)).div (hasDerivAt_pow 5 z) (pow_ne_zero 5 hz0)
  have hg := (((h1.sub h3).add h5).const_mul (1 + b ^ 2)).add ((hasDerivAt_id z).sub_const (2 * b))
  have hφ := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z
  refine (hφ.mul hg).neg.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, id, NNReal.coe_one, sub_zero, div_one]
  field_simp
  ring

/-- `φ(z) ((z - b)² + K / z⁶)` is integrable on `(b, ∞)` for `b > 0`. -/
lemma integrableOn_millsDeriv {b : ℝ} (hb : 0 < b) (K : ℝ) :
    IntegrableOn (fun z ↦ gaussianPDFReal 0 1 z * ((z - b) ^ 2 + K / z ^ 6)) (Ioi b) := by
  have hsq : Integrable (fun z ↦ gaussianPDFReal 0 1 z * (z - b) ^ 2) := by
    have := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).1
      (LMLExplore.integrable_sub_sq_gaussianReal (μ := 0) (v := 1) b)
    simpa [smul_eq_mul] using this
  have hdom : Integrable (fun z ↦ gaussianPDFReal 0 1 z * (z - b) ^ 2 +
      |K| / b ^ 6 * gaussianPDFReal 0 1 z) :=
    hsq.add ((integrable_gaussianPDFReal 0 1).const_mul _)
  refine hdom.integrableOn.mono' ?_ ?_
  · exact ((measurable_gaussianPDFReal 0 1).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz' : b < z := hz
    have hz0 : 0 < z := hb.trans hz'
    have hφ := gaussianPDFReal_nonneg 0 1 z
    have hK : |K / z ^ 6| ≤ |K| / b ^ 6 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < z ^ 6)]
      exact div_le_div_of_nonneg_left (abs_nonneg K) (by positivity)
        (pow_le_pow_left₀ hb.le hz'.le 6)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ]
    have : |(z - b) ^ 2 + K / z ^ 6| ≤ (z - b) ^ 2 + |K| / b ^ 6 :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hφ]

/-- **[INC-P009, Lemma `lem:crossing`(iii)]**: `Ψ₂(-b) = E[(Z - b)₊²] ≤ φ(b) (2/b³ + 3/b⁵)` for
`b > 0`. The paper writes `Ψ₂(-b) = (1 + b²) Φ̄(b) - b φ(b)` and inserts Mills' bound
`Φ̄(b) ≤ φ(b) (1/b - 1/b³ + 3/b⁵)`; here both steps are one comparison of `(z - b)² φ(z)` on
`(b, ∞)` with the derivative of `H(z) = -φ(z) ((1 + b²)(1/z - 1/z³ + 3/z⁵) + z - 2b)`. -/
lemma integral_max_sub_sq_le {b : ℝ} (hb : 0 < b) :
    ∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1 ≤
      gaussianPDFReal 0 1 b * (2 / b ^ 3 + 3 / b ^ 5) := by
  set H : ℝ → ℝ := fun z ↦ -(gaussianPDFReal 0 1 z *
    ((1 + b ^ 2) * (1 / z - 1 / z ^ 3 + 3 / z ^ 5) + (z - 2 * b)))
  have hderiv : ∀ z ∈ Ioi b, HasDerivAt H
      (gaussianPDFReal 0 1 z * ((z - b) ^ 2 + 15 * (1 + b ^ 2) / z ^ 6)) z :=
    fun z hz ↦ hasDerivAt_millsAntideriv b (hb.trans hz)
  have htend : Tendsto H atTop (𝓝 0) := by
    have hg : Tendsto (fun z : ℝ ↦ (1 + b ^ 2) * (1 / z - 1 / z ^ 3 + 3 / z ^ 5)) atTop (𝓝 0) := by
      have hi : ∀ k : ℕ, k ≠ 0 → Tendsto (fun z : ℝ ↦ (z ^ k)⁻¹) atTop (𝓝 0) := fun k hk ↦
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)
      have := (((hi 1 one_ne_zero).sub (hi 3 (by norm_num))).add
        ((hi 5 (by norm_num)).const_mul 3)).const_mul (1 + b ^ 2)
      simp only [sub_zero, add_zero, mul_zero] at this
      refine this.congr fun z ↦ ?_
      simp [div_eq_mul_inv]
    have hφ := LMLExplore.tendsto_gaussianPDFReal_atTop 0 1
    have h := ((hφ.mul hg).add ((tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atTop_le_cocompact).sub (hφ.const_mul (2 * b)))).neg
    simp only [mul_zero, add_zero, sub_zero, neg_zero] at h
    refine h.congr fun z ↦ ?_
    simp only [H]
    ring
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto
    (hasDerivAt_millsAntideriv b hb).continuousAt.continuousWithinAt hderiv
    (integrableOn_millsDeriv hb _) htend
  have hlhs : ∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1 =
      ∫ z in Ioi b, gaussianPDFReal 0 1 z * ((z - b) ^ 2 + 0 / z ^ 6) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_indicator measurableSet_Ioi]
    congr 1
    ext z
    simp only [smul_eq_mul, Set.indicator_apply, mem_Ioi, zero_div, add_zero]
    split_ifs with h
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]; simp
  rw [hlhs]
  calc ∫ z in Ioi b, gaussianPDFReal 0 1 z * ((z - b) ^ 2 + 0 / z ^ 6)
      ≤ ∫ z in Ioi b, gaussianPDFReal 0 1 z * ((z - b) ^ 2 + 15 * (1 + b ^ 2) / z ^ 6) := by
        refine setIntegral_mono_on (integrableOn_millsDeriv hb 0) (integrableOn_millsDeriv hb _)
          measurableSet_Ioi fun z hz ↦ ?_
        have hz0 : 0 < z := hb.trans hz
        have : (0 : ℝ) / z ^ 6 ≤ 15 * (1 + b ^ 2) / z ^ 6 := by
          rw [zero_div]; positivity
        exact mul_le_mul_of_nonneg_left (by linarith) (gaussianPDFReal_nonneg 0 1 z)
    _ = gaussianPDFReal 0 1 b * (2 / b ^ 3 + 3 / b ^ 5) := by
        rw [hFTC]
        field_simp
        ring

end Incognita.P009
