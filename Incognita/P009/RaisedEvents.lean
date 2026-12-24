/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.RaisedCrossing
public import Incognita.P009.RobbinsExcess
public import Incognita.P009.SumFailures

/-! # P009, `lem:raised-crossing-kl`: events and sums for the raised boundary

The events and the sums used by the proof of [INC-P009, Lemma `lem:raised-crossing-kl`]
(`Incognita/P009/RaisedCrossingKl.lean`), for the level `Λ(ℓ, n) = ℓ + ϑ log₊(ℓ / n) ≥ ℓ`:

* `llr_of_glrIndex_lt`: a failure at the count `n` forces a large likelihood ratio, that of `a₁` in
  the restricted zone, that of some `λ ∈ 𝒜` in the Gaussian zone;
* `measure_exists_lt_llr_le`: Ville's inequality for one alternative;
* `measure_exists_interior_lt_llr_le`: the windowed Robbins mixture (`robbins_mixture`) bounds the
  probability of one block `[N, 2N)` when the maximum over `𝒜` is inside `𝒜`;
* `sum_small_counts_le`: the sum over the counts `n ≤ 2ℓ`, where the raise gives the factor
  `min {1, (n / ℓ)^ϑ}`;
* `sum_blocks_exp_le`: the sum over the blocks, by telescoping, with
  `sum_range_exp_neg_mul_pow_le`, instead of the numerical values of the paper's two series; the
  constants obtained are smaller than the paper's.
-/

@[expose] public section

open MeasureTheory Real Set

open ProbabilityTheory (gaussianReal cgf integrableExpSet HasLaw iIndepFun)

open scoped ENNReal

namespace Incognita.P009

section Elementary

/-- [INC-P009, proof of Lemma `lem:raised-crossing-kl`, Step 3c] The sum over the blocks: for
`ω_k = x 2^{(k+1)/2}`, `∑_k (1 + 2 r ω_k) e^{-ω_k}` is at most
`e^{-x} (2 + 6.84 r + (2 / log 2) log₊(1/x))`. The first sum is `sum_range_exp_neg_mul_pow_le`, the
second telescopes: `q z e^{-q z} ≤ q / (q - 1) (e^{-z} - e^{-q z})`. -/
lemma sum_blocks_exp_le {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 + 2 * r * (x * √2 ^ (k + 1))) * exp (-(x * √2 ^ (k + 1))) ≤
      exp (-x) * (2 + 6.84 * r + 2 / log 2 * posLog (1 / x)) := by
  have hq : (1.4142 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  have hq1 : (1 : ℝ) < √2 := by linarith
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have h1 : ∑ k ∈ Finset.range K, exp (-(x * √2 ^ (k + 1))) ≤
      exp (-x) * (2 + 2 / log 2 * posLog (1 / x)) := by
    have h := sum_range_exp_neg_mul_pow_le hx hq1 (K + 1)
    rw [Finset.sum_range_succ', pow_zero, mul_one, log_sqrt two_pos.le] at h
    have h2 : log (1 + 1 / x) ≤ log 2 + posLog (1 / x) := by
      have h3 : 1 + 1 / x ≤ 2 * max 1 (1 / x) := by
        linarith [le_max_left 1 (1 / x), le_max_right 1 (1 / x)]
      refine (log_le_log (by positivity) h3).trans ?_
      rw [log_mul two_ne_zero (by positivity)]
      refine add_le_add_right ?_ _
      rcases max_cases 1 (1 / x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [log_one]; exact posLog_nonneg
      · exact le_max_right _ _
    have h4 : log (1 + 1 / x) / (log 2 / 2) ≤ 2 + 2 / log 2 * posLog (1 / x) := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ _ := h2
        _ = _ := by field_simp
    nlinarith [exp_pos (-x), mul_le_mul_of_nonneg_left h4 (exp_pos (-x)).le]
  have h2 : ∑ k ∈ Finset.range K, x * √2 ^ (k + 1) * exp (-(x * √2 ^ (k + 1))) ≤
      3.42 * exp (-x) := by
    have hstep : ∀ k : ℕ, x * √2 ^ (k + 1) * exp (-(x * √2 ^ (k + 1))) ≤
        3.42 * (exp (-(x * √2 ^ k)) - exp (-(x * √2 ^ (k + 1)))) := fun k ↦ by
      set z := x * √2 ^ k with hz
      have hz0 : 0 < z := by positivity
      have e : x * √2 ^ (k + 1) = z * √2 := by rw [hz, pow_succ, mul_assoc]
      rw [e]
      have h3 : exp (-z) = exp (-(z * √2)) * exp (z * (√2 - 1)) := by
        rw [← exp_add]; congr 1; ring
      have h4 := add_one_le_exp (z * (√2 - 1))
      have h5 : z * √2 ≤ 3.42 * (z * (√2 - 1)) := by nlinarith
      rw [h3]
      nlinarith [exp_pos (-(z * √2)), mul_le_mul_of_nonneg_left h4 (exp_pos (-(z * √2))).le,
        mul_le_mul_of_nonneg_left h5 (exp_pos (-(z * √2))).le]
    refine (Finset.sum_le_sum fun k _ ↦ hstep k).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ exp (-(x * √2 ^ k))), pow_zero, mul_one]
    linarith [exp_pos (-(x * √2 ^ K))]
  calc _ = ∑ k ∈ Finset.range K, exp (-(x * √2 ^ (k + 1))) +
        2 * r * ∑ k ∈ Finset.range K, x * √2 ^ (k + 1) * exp (-(x * √2 ^ (k + 1))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ exp (-x) * (2 + 2 / log 2 * posLog (1 / x)) + 2 * r * (3.42 * exp (-x)) := by gcongr
    _ = _ := by ring

/-- [INC-P009, proof of Lemma `lem:raised-crossing-kl`, Step 2] The sum over the counts `n ≤ 2ℓ`:
with `x = α √ℓ`, `α² ∑_{n ≤ 2ℓ} e^{-ϑ log₊(ℓ/n)} e^{-α √n}` is at most
`min {2x², 2 Γ(2ϑ+2) x^{-2ϑ}} + 2 ℓ^{-ϑ} + 2 x² e^{-x}`. -/
lemma sum_small_counts_le {ϑ ℓ α x : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) (hℓ : 1 ≤ ℓ) (hα : 0 < α)
    (hx : α * √ℓ = x) :
    α ^ 2 * ∑ n ∈ Finset.range ⌊2 * ℓ⌋₊,
        exp (-(ϑ * posLog (ℓ / ((n : ℝ) + 1)))) * exp (-(α * √((n : ℝ) + 1))) ≤
      min (2 * x ^ 2) (2 * Gamma (2 * ϑ + 2) * x ^ (-(2 * ϑ))) + 2 * ℓ ^ (-ϑ) +
        2 * x ^ 2 * exp (-x) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hx0 : 0 < x := by rw [← hx]; positivity
  have hαx : α ^ 2 * ℓ = x ^ 2 := by rw [← hx, mul_pow, sq_sqrt hℓ0.le]
  have hα2 : α ^ 2 ≤ x ^ 2 := by nlinarith [sq_nonneg α]
  have hfl : (⌊ℓ⌋₊ : ℝ) ≤ ℓ := Nat.floor_le hℓ0.le
  have hle : ⌊ℓ⌋₊ ≤ ⌊2 * ℓ⌋₊ := Nat.floor_le_floor (by linarith)
  rw [← Finset.sum_range_add_sum_Ico _ hle, mul_add]
  refine add_le_add ?_ ?_
  · -- the counts `n ≤ ℓ`
    have h1 : ∑ n ∈ Finset.range ⌊ℓ⌋₊,
        exp (-(ϑ * posLog (ℓ / ((n : ℝ) + 1)))) * exp (-(α * √((n : ℝ) + 1))) =
        ∑ n ∈ Finset.range ⌊ℓ⌋₊, (((n : ℝ) + 1) / ℓ) ^ ϑ * exp (-(α * √((n : ℝ) + 1))) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : (n : ℝ) + 1 ≤ ℓ :=
        le_trans (by exact_mod_cast Finset.mem_range.1 hn) hfl
      have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [posLog_eq_log (by rw [abs_of_pos (by positivity)]; exact (one_le_div hn0).2 hn1),
        rpow_def_of_pos (by positivity), ← inv_div ((n : ℝ) + 1) ℓ, log_inv]
      congr 2; ring
    rw [h1]
    have h2 := (sum_rpow_mul_exp_le hϑ hϑ₁ hℓ0 hα).trans (min_le_right _ _)
    set S := ∑ n ∈ Finset.range ⌊ℓ⌋₊, (((n : ℝ) + 1) / ℓ) ^ ϑ * exp (-(α * √((n : ℝ) + 1)))
    have h3 : S ≤ ℓ := by
      refine (Finset.sum_le_card_nsmul _ _ 1 fun n hn ↦ ?_).trans (by simpa using hfl)
      have hn1 : (n : ℝ) + 1 ≤ ℓ :=
        le_trans (by exact_mod_cast Finset.mem_range.1 hn) hfl
      refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by
        have : 0 ≤ α * √((n : ℝ) + 1) := by positivity
        linarith))).trans (rpow_le_one (by positivity) ((div_le_one hℓ0).2 hn1) hϑ.le)
    have h4 : α ^ 2 * (ℓ ^ (-ϑ) * (2 / α ^ 2 + 2 * Gamma (2 * ϑ + 2) / α ^ (2 * ϑ + 2))) =
        2 * ℓ ^ (-ϑ) + 2 * Gamma (2 * ϑ + 2) * x ^ (-(2 * ϑ)) := by
      have e1 : x ^ (-(2 * ϑ)) = α ^ (-(2 * ϑ)) * ℓ ^ (-ϑ) := by
        rw [← hx, mul_rpow hα.le (sqrt_nonneg _), sqrt_eq_rpow, ← rpow_mul hℓ0.le]
        congr 2; ring
      have e2 : α ^ (2 * ϑ + 2) = α ^ (2 * ϑ) * α ^ 2 := by
        rw [rpow_add hα, rpow_two]
      rw [e1, e2, rpow_neg hα.le]
      have : 0 < α ^ (2 * ϑ) := by positivity
      field_simp
    have h5 : α ^ 2 * S ≤ 2 * x ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg α)]
    have h6 : α ^ 2 * S ≤ 2 * ℓ ^ (-ϑ) + 2 * Gamma (2 * ϑ + 2) * x ^ (-(2 * ϑ)) :=
      h4 ▸ mul_le_mul_of_nonneg_left h2 (sq_nonneg α)
    have h7 : 0 < ℓ ^ (-ϑ) := by positivity
    rw [← min_add_add_right]
    exact le_min (by linarith) (by linarith)
  · -- the counts `ℓ < n ≤ 2ℓ`
    have h1 : ∑ n ∈ Finset.Ico ⌊ℓ⌋₊ ⌊2 * ℓ⌋₊,
        exp (-(ϑ * posLog (ℓ / ((n : ℝ) + 1)))) * exp (-(α * √((n : ℝ) + 1))) ≤
        (ℓ + 1) * exp (-x) := by
      refine (Finset.sum_le_card_nsmul _ _ (exp (-x)) fun n hn ↦ ?_).trans ?_
      · have hn1 : ℓ ≤ (n : ℝ) + 1 :=
          (Nat.lt_floor_add_one ℓ).le.trans (by
            have : (⌊ℓ⌋₊ : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.1 hn).1
            linarith)
        have h2 : exp (-(ϑ * posLog (ℓ / ((n : ℝ) + 1)))) ≤ 1 :=
          exp_le_one_iff.2 (by
            have : 0 ≤ ϑ * posLog (ℓ / ((n : ℝ) + 1)) := mul_nonneg hϑ.le posLog_nonneg
            linarith)
        refine (mul_le_of_le_one_left (exp_pos _).le h2).trans (exp_le_exp.2 ?_)
        rw [← hx]
        gcongr
      · rw [Nat.card_Ico, nsmul_eq_mul]
        gcongr
        rw [Nat.cast_sub hle]
        linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * ℓ), Nat.lt_floor_add_one ℓ]
    calc _ ≤ α ^ 2 * ((ℓ + 1) * exp (-x)) := by gcongr
      _ = (α ^ 2 * ℓ + α ^ 2) * exp (-x) := by ring
      _ ≤ (x ^ 2 + x ^ 2) * exp (-x) := by rw [hαx]; gcongr
      _ = _ := by ring

/-- [INC-P009, proof of Lemma `lem:raised-crossing-kl`, Step 3c] The factor of one block:
`√(1 + 2r(ℓ + ω)) ≤ √(3r) √ℓ (1 + 2 r ω)` for `ℓ, r ≥ 1` and `ω ≥ 0`. -/
lemma sqrt_block_le {ℓ r ω : ℝ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (hω : 0 ≤ ω) :
    √(1 + 2 * r * (ℓ + ω)) ≤ √(3 * r) * √ℓ * (1 + 2 * r * ω) := by
  rw [← sqrt_mul (by positivity), sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
  have h1 : 1 ≤ r * ℓ := one_le_mul_of_one_le_of_one_le hr hℓ
  have h2 : 0 ≤ r * ω := by positivity
  nlinarith [mul_nonneg (by linarith : 0 ≤ r * ℓ - 1) h2,
    mul_nonneg (by linarith : 0 ≤ r * ℓ) (sq_nonneg (r * ω))]

end Elementary

section Events

variable {𝔪 : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
  {X : ℕ → Ω → ℝ}

/-- **Ville's inequality for one alternative**: for natural parameters `a` and `λ` and `X` i.i.d.
of law `P_λ`, the log-likelihood ratio `(a - λ) S_n - n (ψ(a) - ψ(λ))` of `P_a` against `P_λ`
exceeds `y` at some `n` with probability at most `e^{-y}`. -/
lemma measure_exists_lt_llr_le [NeZero 𝔪] {a l : ℝ} (ha : a ∈ integrableExpSet id 𝔪)
    (hl : l ∈ integrableExpSet id 𝔪) (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : iIndepFun X ℙ) (y : ℝ) :
    ℙ {ω | ∃ n : ℕ, y < (a - l) * ∑ i ∈ Finset.range n, X i ω -
        n * (cgf id 𝔪 a - cgf id 𝔪 l)} ≤ ENNReal.ofReal (exp (-y)) := by
  set ψ := cgf id 𝔪
  set e : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (exp ((a - l) * x + ψ l - ψ a)) with hedef
  have he : Measurable e := by fun_prop
  have heμ : ∫⁻ x, e x ∂(𝔪.expFamily id l) ≤ 1 := by
    have h := Measure.withDensity_expFamily ha hl
    have := Measure.isProbabilityMeasure_expFamily ha (ρ := 𝔪) (T := id)
    have h1 : ∫⁻ x, e x ∂(𝔪.expFamily id l) = (𝔪.expFamily id a) Set.univ := by
      rw [← h, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      rfl
    rw [h1, measure_univ]
  have hV := Incognita.measure_exists_le_prod_le_of_iIndepFun hX hXind he heμ
    (ENNReal.ofReal (exp y))
  rw [← ENNReal.ofReal_inv_of_pos (exp_pos _), ← exp_neg] at hV
  refine (measure_mono fun ω hω ↦ ?_).trans hV
  obtain ⟨n, hn⟩ := hω
  refine ⟨n, ?_⟩
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le, ← exp_sum]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (hn.le.trans (le_of_eq ?_)))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- [INC-P009, proof of Lemma `lem:raised-crossing-kl`, Step 3b] **One block, maximum inside the
window**: for `X` i.i.d. of law `P_λ`, `λ ∈ 𝒜 = [a₁, a₂]`, `N > 0` and `Y > 1`, the probability that
at some count `n ∈ [N, 2N)` the likelihood ratio `n ((t - λ) x̄_n - ψ(t) + ψ(λ))` has a maximiser
`t` over `𝒜` inside `(a₁, a₂)`, with a maximum above `Y`, is at most
`e √(1 + 2 r Y) / m · e^{-Y}`, if `0 < m ≤ P(0 ≤ Z ≤ |𝒜| √(n₁ v₋) / 2)` for `n₁ = N / Y`: Ville's
inequality for the martingale of `robbins_mixture`. -/
lemma measure_exists_interior_lt_llr_le [SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {vm vp : ℝ} (hvm : 0 < vm)
    (hvmA : ∀ t ∈ Icc a₁ a₂, vm ≤ iteratedDeriv 2 (cgf id 𝔪) t)
    (hvpA : ∀ t ∈ Icc a₁ a₂, iteratedDeriv 2 (cgf id 𝔪) t ≤ vp) {l : ℝ} (hl : l ∈ Icc a₁ a₂)
    (hXm : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : iIndepFun X ℙ) {N Y m : ℝ} (hN : 0 < N) (hY : 1 < Y) (hm : 0 < m)
    (hmN : m ≤ (gaussianReal 0 1).real (Icc 0 ((a₂ - a₁) * √(N / Y * vm) / 2))) :
    ℙ {ω | ∃ n : ℕ, N ≤ n ∧ n < 2 * N ∧ ∃ t ∈ Ioo a₁ a₂,
        (∀ t' ∈ Icc a₁ a₂,
          (t' - l) * ((∑ i ∈ Finset.range n, X i ω) / n) - cgf id 𝔪 t' + cgf id 𝔪 l ≤
            (t - l) * ((∑ i ∈ Finset.range n, X i ω) / n) - cgf id 𝔪 t + cgf id 𝔪 l) ∧
        Y < n * ((t - l) * ((∑ i ∈ Finset.range n, X i ω) / n) - cgf id 𝔪 t + cgf id 𝔪 l)} ≤
      ENNReal.ofReal (exp 1 * √(1 + 2 * (vp / vm) * Y) / m * exp (-Y)) := by
  have hY0 : 0 < Y := by linarith
  have hn₁ : 0 < N / Y := by positivity
  have hr : 0 ≤ vp / vm := div_nonneg (hvm.le.trans ((hvmA l hl).trans (hvpA l hl))) hvm.le
  obtain ⟨hpos, hmart, hmean, hK⟩ := robbins_mixture 𝔪 h𝔪 h₁₂ hA hvm hvmA hvpA hl hXm hX hXind hn₁
  set c := m * (1 + 2 * (vp / vm) * Y) ^ (-(1 / 2) : ℝ) * exp (Y - 1) with hc
  have hb : 0 < 1 + 2 * (vp / vm) * Y := by positivity
  have hc0 : 0 < c := by positivity
  have hville := hmart.supermartingale.measure_exists_le_le
    (fun k ↦ ae_of_all _ fun ω ↦ (hpos (k + 1) (by omega) ω).le) hc0
  refine (measure_mono ?_).trans (hville.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨n, hNn, hn2, t, ht, hmax, hYt⟩
    have hn0 : (0 : ℝ) < n := hN.trans_le hNn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := Nat.cast_pos.1 hn0; omega⟩
    refine ⟨k, le_trans ?_ (hK (k + 1) (by omega) ω ⟨t, ht, hmax⟩)⟩
    have hψc : ContinuousOn (cgf id 𝔪) (Icc a₁ a₂) :=
      ProbabilityTheory.analyticOnNhd_cgf.continuousOn.mono hA
    have hYG := hYt.le.trans ((glrWindow_attained h₁₂.le hψc ((k + 1 : ℕ) : ℝ)
      ((∑ i ∈ Finset.range (k + 1), X i ω) / (k + 1 : ℕ)) l).1 t (Ioo_subset_Icc_self ht))
    set G := ⨆ t' : Icc a₁ a₂, ((k + 1 : ℕ) : ℝ) *
      ((t' - l) * ((∑ i ∈ Finset.range (k + 1), X i ω) / (k + 1 : ℕ)) - cgf id 𝔪 t' + cgf id 𝔪 l)
    have h1 : N / Y / ((k + 1 : ℕ) : ℝ) ≤ 1 / Y := by
      rw [div_div, div_le_div_iff₀ (by positivity) hY0]
      nlinarith
    have h2 : vp / vm * ((k + 1 : ℕ) : ℝ) / (N / Y) ≤ 2 * (vp / vm) * Y := by
      rw [div_div_eq_mul_div, div_le_iff₀ hN]
      have := mul_le_mul_of_nonneg_left hn2.le (mul_nonneg hr hY0.le)
      linarith
    have h3 : 0 < 1 - 1 / Y := by rw [sub_pos, div_lt_one hY0]; exact hY
    have h4 : Y - 1 ≤ G * (1 - N / Y / ((k + 1 : ℕ) : ℝ)) :=
      calc Y - 1 = Y * (1 - 1 / Y) := by field_simp
        _ ≤ G * (1 - N / Y / ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul hYG (by linarith) h3.le (hY0.le.trans hYG)
    have h5 : (1 + 2 * (vp / vm) * Y) ^ (-(1 / 2) : ℝ) ≤
        (1 + vp / vm * ((k + 1 : ℕ) : ℝ) / (N / Y)) ^ (-(1 / 2) : ℝ) :=
      rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    rw [hc]
    gcongr
  · refine (div_le_div_of_nonneg_right (hmean 1 le_rfl) hc0.le).trans (le_of_eq ?_)
    rw [hc, rpow_neg hb.le, ← sqrt_eq_rpow, exp_sub, exp_neg]
    have : 0 < √(1 + 2 * (vp / vm) * Y) := by positivity
    field_simp

/-- [INC-P009, proof of Lemma `lem:raised-crossing-kl`, Steps 1 and 3] **A failure forces a large
likelihood ratio**: let `a₁ < w < θ ≤ a₂`, `g = θ - w`, `n ≥ 1`, and `0 < ℓ ≤ L`. If the restricted
index at the level `L` of a sum `S` of `n` samples is below `w`, then, in the restricted zone, the
log-likelihood ratio of `a₁` against `θ` exceeds `ℓ + g ℓ / (w - a₁)`; in the Gaussian zone, that of
some `λ ∈ 𝒜` exceeds `ℓ + g v₋ √(2ℓ / v₊) √n`. From `lem:mills`(a), (c) and (d). -/
lemma llr_of_glrIndex_lt [SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {vm vp : ℝ}
    (hvm : sInf (iteratedDeriv 2 (cgf id 𝔪) '' Icc a₁ a₂) = vm)
    (hvp : sSup (iteratedDeriv 2 (cgf id 𝔪) '' Icc a₁ a₂) = vp)
    {w θ ℓ L : ℝ} (hw : a₁ < w) (hwθ : w < θ) (hθ : θ ≤ a₂) (hℓ : 0 < ℓ) (hL : ℓ ≤ L)
    (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id θ) ℙ) (hXind : iIndepFun X ℙ) {n : ℕ} (hn : 1 ≤ n)
    {ω : Ω} (hω : Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ L n
      ((∑ i ∈ Finset.range n, X i ω) / n) < w) :
    ((InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal ≤ L / n ∧
      ℓ + (θ - w) * ℓ / (w - a₁) <
        (a₁ - θ) * ∑ i ∈ Finset.range n, X i ω - n * (cgf id 𝔪 a₁ - cgf id 𝔪 θ)) ∨
    (L / n < (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal ∧
      ∃ lam ∈ Icc a₁ a₂, ℓ + (θ - w) * vm * √(2 * ℓ / vp) * √n <
        (lam - θ) * ∑ i ∈ Finset.range n, X i ω - n * (cgf id 𝔪 lam - cgf id 𝔪 θ)) := by
  have hL0 : 0 < L := hℓ.trans_le hL
  have hwmem : w ∈ Ioc a₁ a₂ := ⟨hw, hwθ.le.trans hθ⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨⟨lam, hlam, hmax⟩, hall⟩ := glr_index_halfLine 𝔪 h𝔪 h₁₂ hA hL0 hn hwmem
  obtain ⟨hiff, -, -, hrestr, -⟩ := hall lam hlam hmax
  have hS := (hiff _).1 ((((glr_index_event 𝔪 h𝔪 h₁₂ hA _).2.2.2 n hn).2 L hL0).2.2 w hwmem |>.1 hω)
  have hlamA : lam ∈ Icc a₁ a₂ := ⟨hlam.1, hlam.2.le.trans hwmem.2⟩
  have hprob := Measure.isProbabilityMeasure_expFamily (T := id) (ρ := 𝔪)
    (interior_subset (hA hlamA))
  obtain ⟨Ω', mΩ', ℙ', Y, -, hY, hYind, hℙ'⟩ :=
    ProbabilityTheory.exists_hasLaw_indepFun (fun _ : ℕ ↦ ℝ) fun _ ↦ 𝔪.expFamily id lam
  have hD := (mills_identity 𝔪 h𝔪 h₁₂ hA hw hwθ hθ hL0 hn hlam hmax hX hXind hY hYind).2.2 ω hS
  rcases le_or_gt (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal
    (L / n) with hz | hz
  · refine Or.inl ⟨hz, ?_⟩
    have hD' := (mills_restricted_zone 𝔪 h𝔪 h₁₂ hA hw hwθ hθ hL0 hn hlam hmax hz).1
    have h1 : (θ - w) * ℓ / (w - a₁) ≤ (θ - w) * L / (w - a₁) := by
      have : 0 < w - a₁ := sub_pos.2 hw
      have : 0 < θ - w := sub_pos.2 hwθ
      gcongr
    rw [← hrestr hz]
    rw [← hrestr hz] at h1 hD'
    linarith
  · refine Or.inr ⟨hz, lam, hlamA, ?_⟩
    have hD' := (mills_gaussian_zone 𝔪 h𝔪 h₁₂ hA hw hwθ hθ hL0 hn hlam hmax hz hY hYind).2
    simp only [hvm, hvp] at hD'
    obtain ⟨hv0, -⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA hvm hvp
    have h1 : √(2 * ℓ / vp) * √n ≤ √(2 * L * n / vp) := by
      rw [← sqrt_mul' _ hn'.le]
      have hvp0 : 0 < vp := by
        have := iteratedDeriv_two_cgf_mem_Icc hA hvm hvp hlamA
        exact hv0.trans_le (this.1.trans this.2)
      refine sqrt_le_sqrt ?_
      rw [div_mul_eq_mul_div]
      gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.2 hwθ.le) hv0.le)
    have h3 : 0 ≤ n * (InformationTheory.klDiv (𝔪.expFamily id w)
      (𝔪.expFamily id θ)).toReal := by positivity
    linarith

end Events

end Incognita.P009
