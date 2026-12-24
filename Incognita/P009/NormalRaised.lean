/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.GaussianTails
public import Incognita.P009.NormalCost
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-! # P009, `lem:normal-raised`: the normal term with the raise

[INC-P009, Lemma `lem:normal-raised`]: for `ϑ ∈ (0, 1]`, `ℓ > 0`, `Δ > 0` and the raised boundary
`B(ℓ, s) = √(2ℓ + 2ϑ log₊(ℓ / s))`, `(Δ² / 2) ∑_{s ≥ 1} Φ̄(√s Δ - B(ℓ, s)) ≤ ℓ + 5.2`
(`normal_raised`).

* `log ℓ ≤ 4.7` (`normal_raised_of_log_le`): from the bound `ℓ + 1/2 + log₊ ℓ`
  (`normal_raised_le_add_posLog`), the consequence of Step 3 of the paper's proof that the paper
  uses for `ℓ < 8`. The paper's Step 3 goes through the exact form of the sum and Chebyshev's
  covariance inequality; here, more simply, `B(ℓ, s) ≤ b' = √(2 (ℓ + log₊ ℓ))` for `s ≥ 1` and
  `ϑ ≤ 1`, and [INC-P009, Lemma `lem:crossing`(iv)] at the constant boundary `b'`
  (`tsum_cdf_sub_mul_sqrt_le_sq_add_one`) gives `(Δ² / 2) ∑ Φ̄(√s Δ - b') ≤ (b'² + 1) / 2`.
* `ℓ ≥ 100` (`normal_raised_of_le`): Steps 4 to 6 of the paper, the penalty of the integer part,
  from `normal_cost_add_penalty_le`. The paper bounds `E[pen(Z)]` by counting the pieces between
  the consecutive thresholds `α(k)` in `[-1, 1]`; here `pen(z) + pen(z - δ)` is bounded below
  (`le_penalty_add_penalty`), and then integrated over `z`
  (`le_integral_gaussianReal_of_le_add_sub`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

namespace Incognita.P009

/-- [INC-P009, Lemma `lem:normal-raised`], the bound of Step 3 of its proof: for `ϑ ∈ (0, 1]`,
`ℓ > 0` and `Δ > 0`, the series `∑_{s ≥ 1} Φ̄(√s Δ - B(ℓ, s))` converges, and
`(Δ² / 2) ∑_{s ≥ 1} Φ̄(√s Δ - B(ℓ, s)) ≤ ℓ + log₊ ℓ + 1/2`, where
`B(ℓ, s) = √(2ℓ + 2ϑ log₊(ℓ / s))`. By comparison with the constant boundary
`√(2 (ℓ + log₊ ℓ)) ≥ B(ℓ, s)` and [INC-P009, Lemma `lem:crossing`(iv)] (`ϑ > 0` is not used). -/
theorem normal_raised_le_add_posLog {ϑ : ℝ} (hϑ₁ : ϑ ≤ 1) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Summable (fun s : ℕ ↦ cdf (gaussianReal 0 1)
        (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * log⁺ (ℓ / ((s : ℝ) + 1))))))) ∧
      Δ ^ 2 / 2 * ∑' s : ℕ, cdf (gaussianReal 0 1)
          (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * log⁺ (ℓ / ((s : ℝ) + 1)))))) ≤
        ℓ + log⁺ ℓ + 1 / 2 := by
  set b := √(2 * (ℓ + log⁺ ℓ)) with hb
  obtain ⟨hsum, hle⟩ := tsum_cdf_sub_mul_sqrt_le_sq_add_one b hΔ
  -- the raised boundary is below `b` at every count `s + 1 ≥ 1`
  have hterm : ∀ s : ℕ, cdf (gaussianReal 0 1)
      (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * log⁺ (ℓ / ((s : ℝ) + 1)))))) ≤
        cdf (gaussianReal 0 1) (b - Δ * √((s : ℝ) + 1)) := by
    intro s
    refine monotone_cdf _ ?_
    have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [s.cast_nonneg (α := ℝ)]
    have hdiv : ℓ / ((s : ℝ) + 1) ≤ ℓ := div_le_self hℓ.le hs1
    have hlog : log⁺ (ℓ / ((s : ℝ) + 1)) ≤ log⁺ ℓ :=
      posLog_le_posLog (by linarith [div_nonneg hℓ.le (by linarith : (0 : ℝ) ≤ (s : ℝ) + 1)])
        hdiv
    have hpos : 0 ≤ log⁺ (ℓ / ((s : ℝ) + 1)) := posLog_nonneg
    have hB : √(2 * (ℓ + ϑ * log⁺ (ℓ / ((s : ℝ) + 1)))) ≤ b :=
      sqrt_le_sqrt (by nlinarith)
    linarith
  have hsum' : Summable (fun s : ℕ ↦ cdf (gaussianReal 0 1)
      (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * log⁺ (ℓ / ((s : ℝ) + 1))))))) :=
    hsum.of_nonneg_of_le (fun _ ↦ cdf_nonneg _ _) hterm
  refine ⟨hsum', ?_⟩
  have hb2 : b ^ 2 = 2 * (ℓ + log⁺ ℓ) := by
    rw [hb, sq_sqrt (by linarith [posLog_nonneg (x := ℓ)])]
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  calc Δ ^ 2 / 2 * ∑' s : ℕ, cdf (gaussianReal 0 1)
          (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * log⁺ (ℓ / ((s : ℝ) + 1))))))
      ≤ Δ ^ 2 / 2 * ((b ^ 2 + 1) / Δ ^ 2) := by
        gcongr
        exact (hsum'.tsum_le_tsum hterm hsum).trans hle
    _ = ℓ + log⁺ ℓ + 1 / 2 := by
        rw [hb2]
        field_simp

/-- [INC-P009, Lemma `lem:normal-raised`] when `log ℓ ≤ 4.7`: for `ϑ ∈ (0, 1]`, `ℓ > 0` with
`log ℓ ≤ 4.7` and `Δ > 0`, `(Δ² / 2) ∑_{s ≥ 1} Φ̄(√s Δ - B(ℓ, s)) ≤ ℓ + 5.2` (the paper's case
`ℓ < 8`, extended to `ℓ ≤ e^{4.7}`), with the summability of the series, in the form of the frozen
statement `Incognita.Statements.P009.normal_raised` (`ϑ > 0` is not used). From
`normal_raised_le_add_posLog`. -/
theorem normal_raised_of_log_le {ϑ : ℝ} (hϑ₁ : ϑ ≤ 1) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hℓ₁ : log ℓ ≤ 4.7) {Δ : ℝ} (hΔ : 0 < Δ) :
    Summable (fun s : ℕ ↦ cdf (gaussianReal 0 1)
        (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * Real.posLog (ℓ / ((s : ℝ) + 1))))))) ∧
      Δ ^ 2 / 2 * ∑' s : ℕ, cdf (gaussianReal 0 1)
          (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * Real.posLog (ℓ / ((s : ℝ) + 1)))))) ≤
        ℓ + 5.2 := by
  obtain ⟨hs, h⟩ := normal_raised_le_add_posLog hϑ₁ hℓ hΔ
  refine ⟨hs, h.trans ?_⟩
  have : log⁺ ℓ ≤ 4.7 := by
    rw [posLog_def]
    exact max_le (by norm_num) hℓ₁
  linarith

/-- **The penalty at two points** [INC-P009, proof of Lemma `lem:normal-raised`, Step 5]. Let
`b ≤ β_s ≤ B` for `s ≥ 1` and `pen(z) = (z + β̂(z))² / 2 - (Δ² / 2) k(z)`. For `δ ≥ 0` and
`-1 ≤ z - δ`, `z ≤ 1`: if `k(z - δ) = k(z)`, then `pen(z) ≥ δ (b - 3/2)`; otherwise
`k(z - δ) ≤ k(z) - 1` and `pen(z - δ) ≥ Δ² / 2 - δ (1 + B)`. The paper counts the pieces between
the thresholds; this comparison replaces the count. -/
lemma le_penalty_add_penalty {β : ℕ → ℝ} {Δ : ℝ} {k : ℝ → ℕ} (hΔ : 0 < Δ)
    (hβmono : ∀ s s', 1 ≤ s → s ≤ s' → β s' ≤ β s)
    (hk : ∀ z, ∀ s, 1 ≤ s → (s ≤ k z ↔ Δ * √(s : ℝ) - β s < z)) {b B : ℝ} (hb : 3 / 2 ≤ b)
    (hbβ : ∀ s, 1 ≤ s → b ≤ β s) (hB : β 1 ≤ B) {δ m z : ℝ} (hδ₀ : 0 ≤ δ)
    (hz : -1 ≤ z - δ) (hz₁ : z ≤ 1) (hm₁ : m ≤ δ * (b - 3 / 2))
    (hm₂ : m ≤ Δ ^ 2 / 2 - δ * (1 + B)) :
    m ≤ ((z + β (max (k z) 1)) ^ 2 / 2 - Δ ^ 2 / 2 * k z) +
      ((z - δ + β (max (k (z - δ)) 1)) ^ 2 / 2 - Δ ^ 2 / 2 * k (z - δ)) := by
  have hp := count_mul_le hΔ hk z
  have hp' := count_mul_le hΔ hk (z - δ)
  have hkk : k (z - δ) ≤ k z := monotone_of_le_iff hk (by linarith)
  have hβb := hbβ _ (le_max_right (k z) 1)
  have hβB := (hβmono _ _ le_rfl (le_max_right (k z) 1)).trans hB
  rcases hkk.eq_or_lt with h | h
  · rw [h] at hp' ⊢
    nlinarith [mul_nonneg hδ₀ (by linarith : 0 ≤ z + β (max (k z) 1) - δ / 2 - (b - 3 / 2))]
  · have h1 : (k (z - δ) : ℝ) + 1 ≤ k z := by exact_mod_cast h
    have h2 : β (max (k z) 1) ≤ β (max (k (z - δ)) 1) :=
      antitone_level hβmono hk (by linarith : z - δ ≤ z)
    have h3 : (z - δ + β (max (k z) 1)) ^ 2 ≤ (z - δ + β (max (k (z - δ)) 1)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 : Δ ^ 2 / 2 * (k (z - δ) + 1) ≤ Δ ^ 2 / 2 * k z := by gcongr
    nlinarith [mul_nonneg hδ₀ (by linarith : 0 ≤ 1 + B - (z + β (max (k z) 1))), sq_nonneg δ]

/-- If `f ≥ 0` is integrable under `𝒩(0, 1)` and `f(z) + f(z - δ) ≥ m ≥ 0` for
`-1 + δ ≤ z ≤ 1`, with `δ ∈ [0, 1]`, then `E[f(Z)] ≥ 0.12 m` (`φ ≥ φ(1) ≥ 0.24` on `[-1, 1]`). -/
lemma le_integral_gaussianReal_of_le_add_sub {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) (hfm : Measurable f)
    (hfi : Integrable f (gaussianReal 0 1)) {δ m : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hm : 0 ≤ m)
    (h : ∀ z, -1 ≤ z - δ → z ≤ 1 → m ≤ f z + f (z - δ)) :
    0.12 * m ≤ ∫ z, f z ∂gaussianReal 0 1 := by
  have hφ : ∀ z ∈ Icc (-1 : ℝ) 1, 0.24 ≤ gaussianPDFReal 0 1 z := by
    intro z hz
    have hsq : √(2 * π) * exp (z ^ 2 / 2) ≤ 25 / 6 := by
      have h1 : exp (z ^ 2 / 2) ≤ exp (1 / 2) := exp_le_exp.2 (by nlinarith [hz.1, hz.2])
      have h2 : exp (1 / 2) = √(exp 1) := by rw [← exp_half]
      calc √(2 * π) * exp (z ^ 2 / 2) ≤ √(2 * π) * √(exp 1) := by rw [← h2]; gcongr
        _ = √(2 * π * exp 1) := (sqrt_mul (by positivity) _).symm
        _ ≤ 25 / 6 := by
          rw [sqrt_le_left (by norm_num)]
          nlinarith [pi_lt_d4, exp_one_lt_d9, pi_pos, exp_pos 1]
    have hval : gaussianPDFReal 0 1 z = (√(2 * π) * exp (z ^ 2 / 2))⁻¹ := by
      rw [gaussianPDFReal_def, mul_inv, ← exp_neg]
      simp [neg_div]
    rw [hval, le_inv_comm₀ (by norm_num) (by positivity)]
    exact hsq.trans (by norm_num)
  have hprod : Integrable (fun z ↦ gaussianPDFReal 0 1 z * f z) := by
    simpa [smul_eq_mul] using
      (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).1 hfi
  set g : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator f
  have hgle : ∀ z, 0.24 * g z ≤ gaussianPDFReal 0 1 z * f z := by
    intro z
    by_cases hz : z ∈ Icc (-1 : ℝ) 1
    · simp only [g, Set.indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_right (hφ z hz) (hf z)
    · simp only [g, Set.indicator_of_notMem hz, mul_zero]
      exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hf z)
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ Set.indicator_nonneg (fun z _ ↦ hf z) z
  have hgi : Integrable g := by
    refine (hprod.const_mul (0.24)⁻¹).mono' (hfm.indicator measurableSet_Icc).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_of_nonneg (hg0 z), le_inv_mul_iff₀ (by norm_num)]
    exact hgle z
  have hsum : m ≤ 2 * ∫ z, g z := by
    have h1 : ∫ z, (Icc (-1 + δ) 1).indicator (fun _ ↦ m) z ≤ ∫ z, (g z + g (z - δ)) := by
      refine integral_mono ((integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (by simp))) (hgi.add (hgi.comp_sub_right δ)) fun z ↦ ?_
      by_cases hz : z ∈ Icc (-1 + δ) 1
      · have h2 : z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
        have h3 : z - δ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
        simp only [g, Set.indicator_of_mem hz, Set.indicator_of_mem h2, Set.indicator_of_mem h3]
        exact h z h3.1 hz.2
      · simp only [Set.indicator_of_notMem hz]
        exact add_nonneg (hg0 _) (hg0 _)
    rw [integral_add hgi (hgi.comp_sub_right δ), integral_sub_right_eq_self g δ,
      integral_indicator_const _ measurableSet_Icc, volume_real_Icc_of_le (by linarith),
      smul_eq_mul] at h1
    nlinarith
  have hint : 0.24 * ∫ z, g z ≤ ∫ z, f z ∂gaussianReal 0 1 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    simp only [smul_eq_mul]
    exact integral_mono (hgi.const_mul _) hprod hgle
  linarith

/-- The tangent bound `log x ≤ log c + x / c - 1`. -/
lemma log_le_log_add_div_sub_one {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    log x ≤ log c + x / c - 1 := by
  have := log_le_sub_one_of_pos (div_pos hx hc)
  rw [log_div hx.ne' hc.ne'] at this
  linarith

/-- The constants of [INC-P009, proof of Lemma `lem:normal-raised`, Step 6] for `ℓ ≥ 100` and
`b = √(2ℓ)`: `log ℓ ≤ 0.0465 ℓ`, and `(ℓ + log ℓ) Φ̄(b / 4) ≤ 0.11`. -/
lemma log_le_and_mul_cdf_le {ℓ : ℝ} (hℓ : 100 ≤ ℓ) :
    log ℓ ≤ 0.0465 * ℓ ∧
      (ℓ + log ℓ) * cdf (gaussianReal 0 1) (-(√(2 * ℓ) / 4)) ≤ 0.11 := by
  have hlog100 : log 100 ≤ 4.6211 := by
    have h := log_le_log (by norm_num) (by norm_num : (100 : ℝ) ^ 3 ≤ 2 ^ 20)
    rw [log_pow, log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have h1 : log ℓ ≤ 0.0465 * ℓ := by
    linarith [log_le_log_add_div_sub_one (by linarith : 0 < ℓ) (by norm_num : (0 : ℝ) < 100)]
  refine ⟨h1, ?_⟩
  set v := √(2 * ℓ) / 4 with hv
  have hb : 14 ≤ √(2 * ℓ) := le_sqrt_of_sq_le (by linarith)
  have hv3 : 3.5 ≤ v := by rw [hv]; linarith
  have hv2 : v ^ 2 / 2 = ℓ / 16 := by rw [hv, div_pow, sq_sqrt (by linarith)]; ring
  have hexp : 400 * (ℓ / 16 - 5) ≤ exp (v ^ 2 / 2) := by
    rw [hv2]
    have h6 : (400 : ℝ) ≤ exp 6 := by
      have := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 6
      rw [← exp_natCast_mul] at this
      norm_num at this
      linarith
    have h7 : ℓ / 16 - 5 ≤ exp (ℓ / 16 - 6) := by linarith [add_one_le_exp (ℓ / 16 - 6)]
    calc 400 * (ℓ / 16 - 5) ≤ exp 6 * exp (ℓ / 16 - 6) :=
          mul_le_mul h6 h7 (by linarith) (exp_pos _).le
      _ = exp (ℓ / 16) := by rw [← exp_add]; ring_nf
  have hpdf : gaussianPDFReal 0 1 v = (√(2 * π) * exp (v ^ 2 / 2))⁻¹ := by
    rw [gaussianPDFReal_def, mul_inv, ← exp_neg]
    simp [neg_div]
  have hpi : 1 ≤ √(2 * π) := one_le_sqrt.2 (by linarith [pi_gt_three])
  have hcdf : cdf (gaussianReal 0 1) (-v) ≤ (3.5 * (400 * (ℓ / 16 - 5)))⁻¹ := by
    refine (cdf_neg_le_gaussianPDFReal_div (by linarith)).trans ?_
    rw [hpdf, div_eq_mul_inv, ← mul_inv]
    refine inv_anti₀ (by nlinarith) ?_
    have : 400 * (ℓ / 16 - 5) ≤ √(2 * π) * exp (v ^ 2 / 2) :=
      hexp.trans (le_mul_of_one_le_left (exp_pos _).le hpi)
    nlinarith [exp_pos (v ^ 2 / 2)]
  calc (ℓ + log ℓ) * cdf (gaussianReal 0 1) (-v)
      ≤ (1.0465 * ℓ) * (3.5 * (400 * (ℓ / 16 - 5)))⁻¹ :=
        mul_le_mul (by linarith) hcdf (cdf_nonneg _ _) (by linarith)
    _ ≤ 0.11 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by nlinarith)]
        linarith

/-- [INC-P009, Lemma `lem:normal-raised`] when `ℓ ≥ 100`, in terms of the count `k(z)` of the
boundary `β_s = √(2 (ℓ + ϑ log₊(ℓ / s)))`: the raise at the exit is paid by the penalty
[INC-P009, proof of Lemma `lem:normal-raised`, Steps 4 to 6]. With `y = Δ² / 2` and `b = √(2ℓ)`:
for `y ≤ 27`, `log₊(ℓ / k̂) ≤ log (32 y / 9)` is small enough; for `27 < y ≤ 2b` the penalty is at
least `0.0528 y`, and for `y > 2b` at least `0.102 b`. -/
lemma normal_raised_of_le {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (hϑ₁ : ϑ ≤ 1) {ℓ : ℝ} (hℓ : 100 ≤ ℓ) {Δ : ℝ}
    (hΔ : 0 < Δ) :
    Δ ^ 2 / 2 * ∑' s : ℕ, cdf (gaussianReal 0 1)
        (-(Δ * √((s + 1 : ℕ) : ℝ) - √(2 * (ℓ + ϑ * log⁺ (ℓ / (s + 1 : ℕ)))))) ≤ ℓ + 5.2 := by
  have hℓ0 : 0 < ℓ := by linarith
  set β : ℕ → ℝ := fun s ↦ √(2 * (ℓ + ϑ * log⁺ (ℓ / s))) with hβdef
  have hpl : ∀ s : ℕ, 0 ≤ log⁺ (ℓ / (s : ℝ)) := fun s ↦ posLog_nonneg
  have hβsq : ∀ s, β s ^ 2 = 2 * (ℓ + ϑ * log⁺ (ℓ / s)) := fun s ↦
    sq_sqrt (by have := mul_nonneg hϑ (hpl s); linarith)
  have hβ : ∀ s, 1 ≤ s → 0 < β s := fun s _ ↦
    sqrt_pos.2 (by have := mul_nonneg hϑ (hpl s); linarith)
  have hplmono : ∀ s s' : ℕ, 1 ≤ s → s ≤ s' → log⁺ (ℓ / (s' : ℝ)) ≤ log⁺ (ℓ / (s : ℝ)) := by
    intro s s' hs hss
    have h1 : (0 : ℝ) < s := by exact_mod_cast hs
    have h2 : (s : ℝ) ≤ s' := by exact_mod_cast hss
    exact posLog_le_posLog (by have := div_nonneg hℓ0.le (h1.le.trans h2); linarith)
      (div_le_div_of_nonneg_left hℓ0.le h1 h2)
  have hβmono : ∀ s s', 1 ≤ s → s ≤ s' → β s' ≤ β s := fun s s' hs hss ↦
    sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left (hplmono s s' hs hss) hϑ; linarith)
  set b := √(2 * ℓ) with hbdef
  have hb2 : b ^ 2 = 2 * ℓ := sq_sqrt (by linarith)
  have hb14 : 14.1 ≤ b := le_sqrt_of_sq_le (by linarith)
  have hbβ : ∀ s, 1 ≤ s → b ≤ β s := fun s _ ↦
    sqrt_le_sqrt (by have := mul_nonneg hϑ (hpl s); linarith)
  obtain ⟨hlog, hfar⟩ := log_le_and_mul_cdf_le hℓ
  have hlog0 : 0 ≤ log ℓ := log_nonneg (by linarith)
  have hpl1 : log⁺ (ℓ / ((1 : ℕ) : ℝ)) = log ℓ := by
    rw [Nat.cast_one, div_one, posLog_eq_log (by rw [abs_of_pos hℓ0]; linarith)]
  have hβ1sq : β 1 ^ 2 ≤ 2 * (ℓ + log ℓ) := by
    rw [hβsq, hpl1]; nlinarith
  have hB : β 1 ≤ 1.1 * b - 1 := by
    refine abs_le_of_sq_le_sq' (hβ1sq.trans ?_) (by linarith) |>.2
    nlinarith
  have hk : ∀ z, ∀ s, 1 ≤ s →
      (s ≤ {s : ℕ | 1 ≤ s ∧ Δ * √(s : ℝ) - β s < z}.ncard ↔ Δ * √(s : ℝ) - β s < z) :=
    fun z _ hs ↦ le_ncard_iff_sub_lt hβmono hΔ z hs
  set k : ℝ → ℕ := fun z ↦ {s : ℕ | 1 ≤ s ∧ Δ * √(s : ℝ) - β s < z}.ncard
  obtain ⟨hpi, hmain⟩ := normal_cost_add_penalty_le hβ hβmono hΔ hk
  have hpen0 := fun z ↦ count_mul_le hΔ hk z
  set pen : ℝ → ℝ := fun z ↦ (z + β (max (k z) 1)) ^ 2 / 2 - Δ ^ 2 / 2 * k z
  have hpenm : Measurable pen :=
    ((measurable_id.add (antitone_level hβmono hk).measurable).pow_const 2 |>.div_const 2).sub
      ((Nat.mono_cast.comp (monotone_of_le_iff hk)).measurable.const_mul _)
  have hpenint : 0 ≤ ∫ z, pen z ∂gaussianReal 0 1 := integral_nonneg hpen0
  -- the raise at the exit count `k(-b / 4)`
  set k₀ := k (-(b / 4))
  set E := log⁺ (ℓ / ((max k₀ 1 : ℕ) : ℝ))
  have hE0 : 0 ≤ E := posLog_nonneg
  have hE1 : E ≤ log ℓ := hpl1 ▸ hplmono 1 _ le_rfl (le_max_right _ _)
  have hlevel : 1 / 2 * ∫ z, β (max (k z) 1) ^ 2 ∂gaussianReal 0 1 ≤ ℓ + E + 0.11 := by
    have h1 := integral_level_sq_le hβ hβmono hk (b / 4)
    rw [hβsq] at h1
    have h2 := mul_le_mul_of_nonneg_right hβ1sq (cdf_nonneg (gaussianReal 0 1) (-(b / 4)))
    have h3 : ϑ * E ≤ E := mul_le_of_le_one_left hE0 hϑ₁
    linarith
  have hE2 : E ≤ max 0 (log (32 / 9 * (Δ ^ 2 / 2))) := by
    have h1 : 3 / 4 * b ≤ Δ * √((k₀ + 1 : ℕ) : ℝ) := by
      have h := (hk (-(b / 4)) (k₀ + 1) (Nat.le_add_left 1 k₀)).not.1 (Nat.not_succ_le_self k₀)
      linarith [hbβ (k₀ + 1) (Nat.le_add_left 1 k₀)]
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    rw [mul_pow, mul_pow, hb2, sq_sqrt (Nat.cast_nonneg _)] at h2
    have h3 : ((k₀ + 1 : ℕ) : ℝ) ≤ 2 * ((max k₀ 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k₀ + 1 ≤ 2 * max k₀ 1)
    have h4 : (0 : ℝ) < ((max k₀ 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max k₀ 1)
    have h5 : ℓ / ((max k₀ 1 : ℕ) : ℝ) ≤ 32 / 9 * (Δ ^ 2 / 2) := by
      rw [div_le_iff₀ h4]
      nlinarith [sq_nonneg Δ]
    exact (posLog_le_posLog (by have := div_nonneg hℓ0.le h4.le; linarith) h5).trans
      (congrFun posLog_def _).le
  have hlog96 : log 96 ≤ 4.575 := by
    have h := log_le_log (by norm_num) (by norm_num : (96 : ℝ) ^ 5 ≤ 2 ^ 33)
    rw [log_pow, log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have key : E ≤ 4.59 + ∫ z, pen z ∂gaussianReal 0 1 := by
    obtain ⟨y, hyΔ⟩ : ∃ y, Δ ^ 2 / 2 = y := ⟨_, rfl⟩
    have hy : 0 < y := hyΔ ▸ by positivity
    rw [hyΔ] at hE2
    have hlog0' : 0 ≤ log 96 := log_nonneg (by norm_num)
    rcases le_or_gt y 27 with hy27 | hy27
    · have : log (32 / 9 * y) ≤ log 96 := log_le_log (by positivity) (by linarith)
      have := hE2.trans (max_le (by norm_num) (this.trans hlog96))
      linarith
    · rcases le_or_gt y (2 * b) with hyb | hyb
      · have hδ : y / (2 * b) * b = y / 2 := by field_simp
        have hδ0 : 0 ≤ y / (2 * b) := by positivity
        have hδ1 : y / (2 * b) ≤ 1 := (div_le_one (by linarith)).2 hyb
        have hpen := le_integral_gaussianReal_of_le_add_sub (m := 0.44 * y) hpen0 hpenm hpi hδ0
          hδ1 (by positivity) fun z hz hz₁ ↦ le_penalty_add_penalty hΔ hβmono hk (by linarith)
            hbβ hB hδ0 hz hz₁ (by nlinarith) (by nlinarith)
        have h1 := log_le_log_add_div_sub_one (by positivity : 0 < 32 / 9 * y)
          (by norm_num : (0 : ℝ) < 96)
        have := hE2.trans (max_le (by linarith) h1)
        linarith
      · have hpen := le_integral_gaussianReal_of_le_add_sub (m := 0.85 * b) hpen0 hpenm hpi
          zero_le_one le_rfl (by positivity) fun z hz hz₁ ↦ le_penalty_add_penalty hΔ hβmono hk
            (by linarith) hbβ hB zero_le_one hz hz₁ (by linarith) (by linarith)
        have h20 : log 20 ≤ 3.004 := by
          have h := log_le_log (by norm_num) (by norm_num : (20 : ℝ) ^ 3 ≤ 2 ^ 13)
          rw [log_pow, log_pow] at h
          push_cast at h
          linarith [log_two_lt_d9]
        have h1 := log_le_log_add_div_sub_one (by linarith : 0 < b) (by norm_num : (0 : ℝ) < 20)
        have h2 : 2 * log b = log 2 + log ℓ := by
          rw [← log_mul two_ne_zero hℓ0.ne', ← hb2, log_pow]; norm_num
        linarith [log_two_gt_d9]
  linarith

/-- [INC-P009, Lemma `lem:normal-raised`] For every `ϑ ∈ (0, 1]`, `ℓ > 0` and `Δ > 0`,
`(Δ² / 2) ∑_{s ≥ 1} Φ̄(√s Δ - B(ℓ, s)) ≤ ℓ + 5.2`, where `B(ℓ, s) = √(2ℓ + 2ϑ log₊(ℓ / s))`; the
series converges. From `normal_raised_of_log_le` (`log ℓ ≤ 4.7`) and `normal_raised_of_le`
(`ℓ ≥ 100`). -/
theorem normal_raised {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Summable (fun s : ℕ ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * Real.posLog (ℓ / ((s : ℝ) + 1))))))) ∧
      Δ ^ 2 / 2 * ∑' s : ℕ, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * Real.posLog (ℓ / ((s : ℝ) + 1)))))) ≤
        ℓ + 5.2 := by
  refine ⟨(normal_raised_le_add_posLog hϑ₁ hℓ hΔ).1, ?_⟩
  rcases le_total 100 ℓ with h | h
  · refine le_of_eq_of_le ?_ (normal_raised_of_le hϑ.le hϑ₁ h hΔ)
    simp only [Nat.cast_add, Nat.cast_one, mul_comm Δ]
  · refine (normal_raised_of_log_le hϑ₁ hℓ ((log_le_log hℓ h).trans ?_) hΔ).2
    have h := log_le_log (by norm_num) (by norm_num : (100 : ℝ) ^ 3 ≤ 2 ^ 20)
    rw [log_pow, log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]

end Incognita.P009
