/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.RaisedEvents

/-! # P009, `lem:raised-crossing-kl`: crossing of a raised boundary, restricted index

The proof of the frozen statement [INC-P009, Lemma `lem:raised-crossing-kl`], from the events and
the sums of `Incognita/P009/RaisedEvents.lean`, with the paper's three ranges of the count `n`:

* the restricted zone: Ville's inequality for the likelihood ratio of `a₁`
  (`measure_exists_lt_llr_le`);
* the Gaussian zone, `n ≤ 2ℓ`: `measure_small_counts_le`, a union bound where the raise gives the
  factor `min {1, (n / ℓ)^ϑ}`;
* the Gaussian zone, `n > 2ℓ`: `measure_large_counts_le`, by dyadic blocks.

Each range is then multiplied by `I(w, θ⋆) ≤ v₊ g² / 2` (`restricted_constants_le`,
`small_constants_le`, `large_constants_le`).
-/

@[expose] public section

open MeasureTheory Real Set

open ProbabilityTheory (gaussianReal cgf integrableExpSet HasLaw iIndepFun)

namespace Incognita.P009

section Constants

/-- [INC-P009, proof of Lemma `lem:raised-crossing-kl`, Step 1] The normalised restricted zone. -/
private lemma restricted_constants_le {vp ℓ g d D : ℝ} (hvp : 0 < vp) (hℓ : 0 < ℓ) (hg : 0 < g)
    (hd : 0 < d) (hdD : d ≤ D) :
    vp * g ^ 2 / 2 * exp (-(ℓ + g * ℓ / d)) ≤ exp (-ℓ) * ℓ ^ (-(3 / 2) : ℝ) *
      (vp * D ^ 2 / 2 * ℓ ^ (-(1 / 2) : ℝ) * (ℓ * g / d) ^ 2 * exp (-(ℓ * g / d))) := by
  have e1 : ℓ ^ (-(3 / 2) : ℝ) * ℓ ^ (-(1 / 2) : ℝ) = 1 / ℓ ^ 2 := by
    rw [← rpow_add hℓ, show (-(3 / 2) : ℝ) + -(1 / 2) = -((2 : ℕ) : ℝ) by norm_num,
      rpow_neg hℓ.le, rpow_natCast, one_div]
  have e2 : exp (-(ℓ + g * ℓ / d)) = exp (-ℓ) * exp (-(ℓ * g / d)) := by
    rw [← exp_add]; congr 1; ring
  calc _ = exp (-ℓ) * (1 / ℓ ^ 2) * (vp * d ^ 2 / 2 * (ℓ * g / d) ^ 2 * exp (-(ℓ * g / d))) := by
        rw [e2]; field_simp
    _ ≤ exp (-ℓ) * (1 / ℓ ^ 2) * (vp * D ^ 2 / 2 * (ℓ * g / d) ^ 2 * exp (-(ℓ * g / d))) := by
        gcongr
    _ = _ := by rw [← e1]; ring

/-- [INC-P009, proof of Lemma `lem:raised-crossing-kl`, Step 2] The normalised small counts. -/
private lemma small_constants_le {vm vp ℓ g C S B : ℝ} (hvm : 0 < vm) (hvp : 0 < vp) (hℓ : 0 < ℓ)
    (hC : 0 ≤ C) (hS : (g * vm * √(2 * ℓ / vp)) ^ 2 * S ≤ B) :
    vp * g ^ 2 / 2 * (exp (-ℓ) * (C * √(vp / (2 * ℓ))) * S) ≤
      exp (-ℓ) * ℓ ^ (-(3 / 2) : ℝ) * ((vp / vm) ^ 2 * C / 4 * √(vp / 2) * B) := by
  have hsℓ : 0 < √ℓ := sqrt_pos.2 hℓ
  have e1 : ℓ ^ (-(3 / 2) : ℝ) = 1 / (ℓ * √ℓ) := by
    rw [rpow_neg hℓ.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hℓ, rpow_one,
      ← sqrt_eq_rpow, one_div]
  have e2 : √(vp / (2 * ℓ)) = √(vp / 2) / √ℓ := by
    rw [← div_div, sqrt_div (by positivity)]
  calc _ = exp (-ℓ) * (1 / (ℓ * √ℓ)) * ((vp / vm) ^ 2 * C / 4 * √(vp / 2) *
        ((g * vm * √(2 * ℓ / vp)) ^ 2 * S)) := by
        rw [e2, mul_pow, mul_pow, sq_sqrt (by positivity)]; field_simp; ring
    _ ≤ _ := by rw [e1]; gcongr

/-- [INC-P009, proof of Lemma `lem:raised-crossing-kl`, Step 3d] The normalised large counts. -/
private lemma large_constants_le {vm vp ℓ g x m : ℝ} (hvm : 0 < vm) (hvp : 0 < vp) (hℓ : 1 ≤ ℓ)
    (hm : 0 < m) (hx : vm * √(2 / vp) * g * ℓ = x) :
    vp * g ^ 2 / 2 * (2 * exp (-(ℓ + x)) + exp 1 * (√(3 * (vp / vm)) * √ℓ) / m * exp (-ℓ) *
        (exp (-x) * (2 + 6.84 * (vp / vm) + 2 / log 2 * posLog (1 / x)))) ≤
      exp (-ℓ) * ℓ ^ (-(3 / 2) : ℝ) * (((vp / vm) ^ 2 / 4 * (exp 1 * √(3 * (vp / vm)) / m) *
        (2 * (1 + 2 * (vp / vm)) / log 2 + 3.1 + 22.1 * (vp / vm)) + (vp / vm) ^ 2 / 2) *
          x ^ 2 * (1 + posLog (1 / x)) * exp (-x)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hsℓ : 0 < √ℓ := sqrt_pos.2 hℓ0
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hr0 : 0 < vp / vm := by positivity
  have e1 : ℓ ^ (-(3 / 2) : ℝ) = √ℓ / ℓ ^ 2 := by
    rw [rpow_neg hℓ0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hℓ0, rpow_one,
      ← sqrt_eq_rpow, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -ℓ * mul_self_sqrt hℓ0.le
  have e2 : vp * g ^ 2 / 2 = (vp / vm) ^ 2 * x ^ 2 / (4 * ℓ ^ 2) := by
    rw [← hx, mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity)]; field_simp; ring
  have e3 : exp (-(ℓ + x)) = exp (-ℓ) * exp (-x) := by rw [← exp_add]; congr 1; ring
  set r := vp / vm
  set p := posLog (1 / x)
  have hp : 0 ≤ p := posLog_nonneg
  have h1 : 1 ≤ √ℓ * (1 + p) :=
    one_le_mul_of_one_le_of_one_le (one_le_sqrt.2 hℓ) (by linarith)
  have h2 : 2 + 6.84 * r + 2 / log 2 * p ≤
      (2 * (1 + 2 * r) / log 2 + 3.1 + 22.1 * r) * (1 + p) := by
    have h3 : 2 / log 2 ≤ 2 * (1 + 2 * r) / log 2 := by gcongr; linarith
    have h4 : 0 ≤ 2 / log 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h3 hp, mul_nonneg hr0.le hp]
  rw [e1, e2, e3]
  calc _ = exp (-ℓ) * (r ^ 2 * x ^ 2 / (4 * ℓ ^ 2)) * exp (-x) *
        (2 * 1 + exp 1 * √(3 * r) / m * √ℓ * (2 + 6.84 * r + 2 / log 2 * p)) := by ring
    _ ≤ exp (-ℓ) * (r ^ 2 * x ^ 2 / (4 * ℓ ^ 2)) * exp (-x) * (2 * (√ℓ * (1 + p)) +
        exp 1 * √(3 * r) / m * √ℓ *
          ((2 * (1 + 2 * r) / log 2 + 3.1 + 22.1 * r) * (1 + p))) := by gcongr
    _ = _ := by ring
/-- The scale `x = c_𝒜 g ℓ` is `α √ℓ`, `α = g v₋ √(2ℓ / v₊)`. -/
private lemma scale_mul_sqrt {vm vp ℓ g : ℝ} (hvp : 0 < vp) (hℓ : 0 < ℓ) :
    g * vm * √(2 * ℓ / vp) * √ℓ = vm * √(2 / vp) * g * ℓ := by
  have h1 : √(2 * ℓ / vp) * √ℓ = √(2 / vp) * ℓ := by
    rw [mul_div_right_comm, sqrt_mul (by positivity), mul_assoc, mul_self_sqrt hℓ.le]
  linear_combination g * vm * h1

/-- [INC-P009, proof of Lemma `lem:raised-crossing-kl`, Step 4] The three ranges, normalised by
`I ≤ v₊ g² / 2`, give the bound of the lemma. -/
private lemma three_ranges_le {vm vp ℓ g d D C m ϑ x I : ℝ} {q : ENNReal} (hvm : 0 < vm)
    (hvp : 0 < vp) (hℓ : 1 ≤ ℓ) (hg : 0 < g) (hd : 0 < d) (hdD : d ≤ D) (hC : 0 ≤ C) (hm : 0 < m)
    (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) (hx : vm * √(2 / vp) * g * ℓ = x) (hI0 : 0 ≤ I)
    (hI : I ≤ vp * g ^ 2 / 2)
    (hq : q ≤ ENNReal.ofReal (exp (-(ℓ + g * ℓ / d))) +
      ENNReal.ofReal (exp (-ℓ) * (C * √(vp / (2 * ℓ))) * ∑ n ∈ Finset.range ⌊2 * ℓ⌋₊,
        exp (-(ϑ * posLog (ℓ / ((n : ℝ) + 1)))) *
          exp (-(g * vm * √(2 * ℓ / vp) * √((n : ℝ) + 1)))) +
      ENNReal.ofReal (2 * exp (-(ℓ + x)) + exp 1 * (√(3 * (vp / vm)) * √ℓ) / m * exp (-ℓ) *
        (exp (-x) * (2 + 6.84 * (vp / vm) + 2 / log 2 * posLog (1 / x))))) :
    ENNReal.ofReal I * q ≤ ENNReal.ofReal (exp (-ℓ) * ℓ ^ (-(3 / 2) : ℝ) *
      ((vp / vm) ^ 2 * C / 4 * √(vp / 2) * (min (2 * x ^ 2)
            (2 * Gamma (2 * ϑ + 2) * x ^ (-(2 * ϑ))) + 2 * ℓ ^ (-ϑ) + 2 * x ^ 2 * exp (-x)) +
        ((vp / vm) ^ 2 / 4 * (exp 1 * √(3 * (vp / vm)) / m) *
          (2 * (1 + 2 * (vp / vm)) / log 2 + 3.1 + 22.1 * (vp / vm)) + (vp / vm) ^ 2 / 2) *
            x ^ 2 * (1 + posLog (1 / x)) * exp (-x) +
        vp * D ^ 2 / 2 * ℓ ^ (-(1 / 2) : ℝ) * (ℓ * g / d) ^ 2 * exp (-(ℓ * g / d)))) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hp0 : 0 ≤ posLog (1 / x) := posLog_nonneg
  have hl2 : 0 < log 2 := log_pos one_lt_two
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hq
  refine (mul_le_mul_of_nonneg_left hq zero_le).trans ?_
  rw [← ENNReal.ofReal_mul hI0]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hI (by positivity)).trans ?_)
  have t1 := restricted_constants_le hvp hℓ0 hg hd hdD
  have t2 := small_constants_le hvm hvp hℓ0 hC (sum_small_counts_le hϑ hϑ₁ hℓ
    (by positivity) ((scale_mul_sqrt hvp hℓ0).trans hx))
  have t3 := large_constants_le hvm hvp hℓ hm hx
  rw [mul_add, mul_add]
  refine (add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_)
  ring

end Constants

section Ranges

variable {𝔪 : Measure ℝ} [SigmaFinite 𝔪] [NeZero 𝔪] {Ω : Type*} [MeasurableSpace Ω]
  {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ} {a₁ a₂ vm vp θ ℓ : ℝ}

/-- [INC-P009, proof of Lemma `lem:raised-crossing-kl`, Step 2] **The Gaussian zone at the counts
`n ≤ 2ℓ`**: a union bound, with `prob_failure_le` at the level `ℓ + ϑ log₊(ℓ / n) ≥ ℓ`. -/
lemma measure_small_counts_le (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) (h₁₂ : a₁ < a₂)
    (hA : Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {ρ C w ϑ : ℝ}
    (hvm : sInf (iteratedDeriv 2 (cgf id 𝔪) '' Icc a₁ a₂) = vm)
    (hvp : sSup (iteratedDeriv 2 (cgf id 𝔪) '' Icc a₁ a₂) = vp)
    (hρ : sSup ((fun t ↦ ∫ x, |x - deriv (cgf id 𝔪) t| ^ 3 ∂(𝔪.expFamily id t)) ''
      Icc a₁ a₂) = ρ)
    (hC : exp 1 / (exp 1 - 1) *
      (1 / √(2 * π * vm) + 2 * 0.4748 * ρ * (a₂ - a₁) / vm ^ (3 / 2 : ℝ)) = C)
    (hC0 : 0 ≤ C) (hw : a₁ < w) (hwθ : w < θ) (hθ : θ ≤ a₂) (hℓ : 0 < ℓ) (hϑ : 0 ≤ ϑ)
    (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id θ) ℙ) (hXind : iIndepFun X ℙ) :
    ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ 2 * ℓ ∧ (ℓ + ϑ * posLog (ℓ / n)) / n <
        (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal ∧
        Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ (ℓ + ϑ * posLog (ℓ / n)) n
          ((∑ i ∈ Finset.range n, X i ω) / n) < w} ≤
      ENNReal.ofReal (exp (-ℓ) * (C * √(vp / (2 * ℓ))) * ∑ n ∈ Finset.range ⌊2 * ℓ⌋₊,
        exp (-(ϑ * posLog (ℓ / ((n : ℝ) + 1)))) *
          exp (-((θ - w) * vm * √(2 * ℓ / vp) * √((n : ℝ) + 1)))) := by
  obtain ⟨hvm0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA hvm hvp
  have hvp0 : 0 < vp := by
    have := iteratedDeriv_two_cgf_mem_Icc hA hvm hvp ⟨le_rfl, h₁₂.le⟩
    exact hvm0.trans_le (this.1.trans this.2)
  set I₀ := (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal
  set lev : ℕ → ℝ := fun n ↦ ℓ + ϑ * posLog (ℓ / n) with hlev
  have hle : ∀ n, ℓ ≤ lev n := fun n ↦ le_add_of_nonneg_right (mul_nonneg hϑ posLog_nonneg)
  have hθw : 0 < θ - w := sub_pos.2 hwθ
  set F : ℕ → Set Ω := fun n ↦ {ω | Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ (lev n) n
    ((∑ i ∈ Finset.range n, X i ω) / n) < w} with hF
  have hsub : {ω | ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ 2 * ℓ ∧ lev n / n < I₀ ∧ ω ∈ F n} ⊆
      ⋃ i ∈ Finset.range ⌊2 * ℓ⌋₊, {ω | lev (i + 1) / (i + 1 : ℕ) < I₀ ∧ ω ∈ F (i + 1)} := by
    rintro ω ⟨n, hn, hn2, h⟩
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    exact mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (Nat.le_floor hn2), h⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hz : lev (i + 1) / (i + 1 : ℕ) < I₀
  · have h := prob_failure_le 𝔪 h𝔪 h₁₂ hA hw hwθ hθ (hℓ.trans_le (hle (i + 1))) hX hXind
      hvm hvp hρ hC hC0 (n := i + 1) (by omega)
    rw [ite_eq_right (not_le.2 hz), mul_zero, add_zero] at h
    refine (measure_mono (t := F (i + 1)) fun ω hω ↦ by exact hω.2).trans ?_
    rw [← ofReal_measureReal (measure_ne_top ℙ _)]
    refine ENNReal.ofReal_le_ofReal (h.trans ?_)
    have e1 : exp (-ℓ) * (C * √(vp / (2 * ℓ))) * (exp (-(ϑ * posLog (ℓ / ((i : ℝ) + 1)))) *
        exp (-((θ - w) * vm * √(2 * ℓ / vp) * √((i : ℝ) + 1)))) =
        exp (-lev (i + 1)) * (C * √(vp / (2 * ℓ))) *
          exp (-((θ - w) * vm * √(2 * ℓ / vp) * √((i + 1 : ℕ) : ℝ))) := by
      have : exp (-lev (i + 1)) = exp (-ℓ) * exp (-(ϑ * posLog (ℓ / ((i : ℝ) + 1)))) := by
        rw [← exp_add]; simp only [hlev]; push_cast; congr 1; ring
      rw [this]; push_cast; ring
    rw [e1]
    have := hle (i + 1)
    gcongr
  · simp only [hz, false_and, ofPred_false, measure_empty, zero_le]

/-- [INC-P009, proof of Lemma `lem:raised-crossing-kl`, Step 3] **The counts `n > 2ℓ`**: for `X`
i.i.d. of law `P_θ`, the probability that at some `n > 2ℓ` the log-likelihood ratio of some
`λ ∈ 𝒜` against `θ` exceeds `ℓ + α √n`. On the block `[2^{k+1} ℓ, 2^{k+2} ℓ)`, `k ≥ 0`, its maximum
over `𝒜` exceeds `ℓ + ω_k`, `ω_k = x 2^{(k+1)/2}`, `x = α √ℓ`; it is at an end of `𝒜`
(`measure_exists_lt_llr_le`) or inside (`measure_exists_interior_lt_llr_le` with
`n₁ = 2^{k+1} ℓ / (ℓ + ω_k) ≥ n_c`). -/
lemma measure_large_counts_le (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) (h₁₂ : a₁ < a₂)
    (hA : Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) (hvm : 0 < vm)
    (hvmA : ∀ t ∈ Icc a₁ a₂, vm ≤ iteratedDeriv 2 (cgf id 𝔪) t)
    (hvpA : ∀ t ∈ Icc a₁ a₂, iteratedDeriv 2 (cgf id 𝔪) t ≤ vp) (hθ : θ ∈ Icc a₁ a₂)
    (hXm : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id θ) ℙ)
    (hXind : iIndepFun X ℙ) (hℓ : 1 ≤ ℓ) (hr : 1 ≤ vp / vm) {α x nc m : ℝ} (hα : 0 < α)
    (hαx : α * √ℓ = x) (hnc1 : nc ≤ 1) (hncα : nc * α ≤ √(2 * ℓ) / 2) (hm : 0 < m)
    (hmn : m ≤ (gaussianReal 0 1).real (Icc 0 ((a₂ - a₁) * √(nc * vm) / 2))) :
    ℙ {ω | ∃ n : ℕ, 2 * ℓ < n ∧ ∃ lam ∈ Icc a₁ a₂, ℓ + α * √n <
        (lam - θ) * ∑ i ∈ Finset.range n, X i ω - n * (cgf id 𝔪 lam - cgf id 𝔪 θ)} ≤
      ENNReal.ofReal (2 * exp (-(ℓ + x)) + exp 1 * (√(3 * (vp / vm)) * √ℓ) / m * exp (-ℓ) *
        (exp (-x) * (2 + 6.84 * (vp / vm) + 2 / log 2 * posLog (1 / x)))) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hx0 : 0 < x := by rw [← hαx]; positivity
  have hL : 0 < a₂ - a₁ := sub_pos.2 h₁₂
  have hψc : ContinuousOn (cgf id 𝔪) (Icc a₁ a₂) :=
    ProbabilityTheory.analyticOnNhd_cgf.continuousOn.mono hA
  set r := vp / vm
  have hr0 : 0 < r := by linarith
  have hpow2 : ∀ k : ℕ, √((2 : ℝ) ^ k) = √2 ^ k := fun k ↦ by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      mul_self_sqrt two_pos.le]
  set ωk : ℕ → ℝ := fun k ↦ x * √2 ^ (k + 1) with hωk
  have hωe : ∀ k, ωk k = α * √(2 ^ (k + 1) * ℓ) := fun k ↦ by
    rw [sqrt_mul (by positivity), hpow2]
    simp only [hωk, ← hαx]; ring
  set E : ℝ → Set Ω := fun a ↦ {ω | ∃ n : ℕ, ℓ + x < (a - θ) * ∑ i ∈ Finset.range n, X i ω -
    n * (cgf id 𝔪 a - cgf id 𝔪 θ)} with hE
  set B : ℕ → Set Ω := fun k ↦ {ω | ∃ n : ℕ, 2 ^ (k + 1) * ℓ ≤ n ∧ n < 2 * (2 ^ (k + 1) * ℓ) ∧
    ∃ t ∈ Ioo a₁ a₂, (∀ t' ∈ Icc a₁ a₂,
      (t' - θ) * ((∑ i ∈ Finset.range n, X i ω) / n) - cgf id 𝔪 t' + cgf id 𝔪 θ ≤
        (t - θ) * ((∑ i ∈ Finset.range n, X i ω) / n) - cgf id 𝔪 t + cgf id 𝔪 θ) ∧
    ℓ + ωk k < n * ((t - θ) * ((∑ i ∈ Finset.range n, X i ω) / n) - cgf id 𝔪 t +
      cgf id 𝔪 θ)} with hB
  have hsub : {ω | ∃ n : ℕ, 2 * ℓ < n ∧ ∃ lam ∈ Icc a₁ a₂, ℓ + α * √n <
      (lam - θ) * ∑ i ∈ Finset.range n, X i ω - n * (cgf id 𝔪 lam - cgf id 𝔪 θ)} ⊆
      (E a₁ ∪ E a₂) ∪ ⋃ k, B k := by
    rintro ω ⟨n, hn2, lam, hlam, h⟩
    have hn0 : (0 : ℝ) < n := by linarith
    -- the block of `n`
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near ((one_le_div hℓ0).2 (by linarith : ℓ ≤ n))
      one_lt_two
    rw [le_div_iff₀ hℓ0] at hj1
    rw [div_lt_iff₀ hℓ0] at hj2
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := by
      refine ⟨j - 1, ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · norm_num at hj2; linarith
      · omega
    have hωn : ωk k ≤ α * √n := by
      rw [hωe]
      gcongr
    have hxω : x ≤ ωk k := le_mul_of_one_le_right hx0.le
      (one_le_pow₀ (one_le_sqrt.2 one_le_two))
    -- the maximum of the likelihood ratio over `𝒜`
    set S := ∑ i ∈ Finset.range n, X i ω with hS
    have hllr : ∀ t, n * ((t - θ) * (S / n) - cgf id 𝔪 t + cgf id 𝔪 θ) =
        (t - θ) * S - n * (cgf id 𝔪 t - cgf id 𝔪 θ) := fun t ↦ by field_simp; ring
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h₁₂.le)
      (f := fun t ↦ (t - θ) * (S / n) - cgf id 𝔪 t + cgf id 𝔪 θ) (by fun_prop)
    have hYt : ℓ + ωk k < n * ((t - θ) * (S / n) - cgf id 𝔪 t + cgf id 𝔪 θ) := by
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (hmax hlam) hn0.le)
      rw [hllr]
      linarith
    by_cases hti : t ∈ Ioo a₁ a₂
    · refine Or.inr (mem_iUnion.2 ⟨k, n, hj1, ?_, t, hti, fun t' ht' ↦ hmax ht', hYt⟩)
      rwa [← mul_assoc, ← pow_succ']
    · have hend : t = a₁ ∨ t = a₂ := by
        by_contra! hne
        exact hti ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
      rw [hllr] at hYt
      refine Or.inl ?_
      rcases hend with h | h
      · exact Or.inl ⟨n, by rw [← h]; linarith⟩
      · exact Or.inr ⟨n, by rw [← h]; linarith⟩
  have hEle : ∀ a ∈ Icc a₁ a₂, ℙ (E a) ≤ ENNReal.ofReal (exp (-(ℓ + x))) := fun a ha ↦
    measure_exists_lt_llr_le (interior_subset (hA ha)) (interior_subset (hA hθ)) hX hXind _
  have hBle : ℙ (⋃ k, B k) ≤ ENNReal.ofReal (exp 1 * (√(3 * r) * √ℓ) / m * exp (-ℓ) *
      (exp (-x) * (2 + 6.84 * r + 2 / log 2 * posLog (1 / x)))) := by
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_of_sum_range_le fun K ↦ ?_)
    have hterm : ∀ k, ℙ (B k) ≤ ENNReal.ofReal (exp 1 * (√(3 * r) * √ℓ) / m * exp (-ℓ) *
        ((1 + 2 * r * ωk k) * exp (-ωk k))) := fun k ↦ by
      have hω0 : 0 < ωk k := by positivity
      have hN : 0 < 2 ^ (k + 1) * ℓ := by positivity
      refine (measure_exists_interior_lt_llr_le h𝔪 h₁₂ hA hvm hvmA hvpA hθ hXm hX hXind hN
        (by linarith : 1 < ℓ + ωk k) hm (hmn.trans (measureReal_mono
          (Icc_subset_Icc le_rfl ?_)))).trans (ENNReal.ofReal_le_ofReal ?_)
      · -- `n_c ≤ n₁`
        have hn₁ : nc ≤ 2 ^ (k + 1) * ℓ / (ℓ + ωk k) := by
          rw [le_div_iff₀ (by positivity), mul_add]
          have h2N : 2 * ℓ ≤ 2 ^ (k + 1) * ℓ := by
            have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
            rw [pow_succ]; nlinarith
          have h1 : nc * ℓ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hnc1 hℓ0.le
          have h2 : nc * ωk k ≤ 2 ^ (k + 1) * ℓ / 2 :=
            calc nc * ωk k = nc * α * √(2 ^ (k + 1) * ℓ) := by rw [hωe]; ring
              _ ≤ √(2 ^ (k + 1) * ℓ) / 2 * √(2 ^ (k + 1) * ℓ) := by
                  gcongr
                  exact hncα.trans (by gcongr)
              _ = _ := by rw [div_mul_eq_mul_div, mul_self_sqrt hN.le]
          linarith
        gcongr
      · have h1 := sqrt_block_le hℓ hr hω0.le
        rw [neg_add, exp_add]
        calc _ ≤ exp 1 * (√(3 * r) * √ℓ * (1 + 2 * r * ωk k)) / m *
              (exp (-ℓ) * exp (-ωk k)) := by gcongr
          _ = _ := by ring
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact sum_blocks_exp_le hx0 hr0.le K
  have hp0 : 0 ≤ posLog (1 / x) := posLog_nonneg
  have hl2 : 0 < log 2 := log_pos one_lt_two
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), two_mul,
    ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  exact add_le_add ((measure_union_le _ _).trans (add_le_add (hEle a₁ ⟨le_rfl, h₁₂.le⟩)
    (hEle a₂ ⟨h₁₂.le, le_rfl⟩))) hBle

end Ranges

/-- [INC-P009, Lemma `lem:raised-crossing-kl`] Let `𝒜 = [a₁, a₂]` be compact, `ϑ ∈ (0, 1]`,
`θ⋆ ∈ 𝒜`, `g > 0` with `w = θ⋆ - g > a₁`, `ℓ ≥ 1`, and `X` i.i.d. of law `P_{θ⋆}`. The probability
that the restricted index at the raised level `ℓ + ϑ log₊(ℓ / n)` is below `w` at some `n ≥ 1`,
multiplied by `I(w, θ⋆)`, has the explicit bound of the frozen statement
`Incognita.Statements.P009.raised_crossing_kl`.

The paper's proof: a failure at the count `n` is in the restricted zone (Step 1), or in the Gaussian
zone with `n ≤ 2ℓ` (Step 2) or `n > 2ℓ` (Step 3), where the likelihood ratio maximised over `𝒜` has
its maximum at an end of `𝒜` (Step 3a) or inside (Steps 3b and 3c, by blocks). -/
theorem raised_crossing_kl (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1)
    {θs g : ℝ} (hθs : θs ∈ Set.Icc a₁ a₂) (hg : 0 < g) (hw : a₁ < θs - g) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id θs) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let w := θs - g
    let d := w - a₁
    let L := a₂ - a₁
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let r := vmax / vmin
    let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
    let CJ := Real.exp 1 / (Real.exp 1 - 1) *
      (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * L / vmin ^ (3 / 2 : ℝ))
    let cA := vmin * √(2 / vmax)
    let x := cA * g * ℓ
    let y := ℓ * g / d
    let Ca := r ^ 2 * CJ / 4 * √(vmax / 2)
    let Cc := vmax * L ^ 2 / 2
    let nc := min 1 (√r / (2 * L * √vmin))
    let mA := (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc 0 (min 1 (L * √(nc * vmin) / 2)))
    let Cb := r ^ 2 / 4 * (Real.exp 1 * √(3 * r) / mA) *
        (2 * (1 + 2 * r) / Real.log 2 + 3.1 + 22.1 * r) + r ^ 2 / 2
    ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θs)).toReal *
        ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧
          Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ (ℓ + ϑ * Real.posLog (ℓ / n)) n
            ((∑ i ∈ Finset.range n, X i ω) / n) < w} ≤
      ENNReal.ofReal (Real.exp (-ℓ) * ℓ ^ (-(3 / 2) : ℝ) *
        (Ca * (min (2 * x ^ 2) (2 * Real.Gamma (2 * ϑ + 2) * x ^ (-(2 * ϑ))) +
            2 * ℓ ^ (-ϑ) + 2 * x ^ 2 * Real.exp (-x)) +
          Cb * x ^ 2 * (1 + Real.posLog (1 / x)) * Real.exp (-x) +
          Cc * ℓ ^ (-(1 / 2) : ℝ) * y ^ 2 * Real.exp (-y))) := by
  intro ψ w d L vmin vmax r ρbar CJ cA x y Ca Cc nc mA Cb
  -- constants
  have hℓ0 : 0 < ℓ := by linarith
  have hwθ : w < θs := sub_lt_self _ hg
  have hgw : θs - w = g := sub_sub_cancel _ _
  have hwA : w ∈ Icc a₁ a₂ := ⟨hw.le, hwθ.le.trans hθs.2⟩
  have hd : 0 < d := sub_pos.2 hw
  have hL : 0 < L := sub_pos.2 h₁₂
  have hdL : d ≤ L := sub_le_sub_right hwA.2 _
  have hgL : g ≤ L := by simp only [L]; linarith [hθs.2, show a₁ < θs - g from hw]
  have hψc : ContinuousOn ψ (Icc a₁ a₂) :=
    ProbabilityTheory.analyticOnNhd_cgf.continuousOn.mono hA
  obtain ⟨hvm, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA
    (vm := vmin) (vp := vmax) rfl rfl
  have hmem := fun t ht ↦ iteratedDeriv_two_cgf_mem_Icc hA (vm := vmin) (vp := vmax) rfl rfl
    (t := t) ht
  have hvmp : vmin ≤ vmax := (hmem w hwA).1.trans (hmem w hwA).2
  have hvp : 0 < vmax := hvm.trans_le hvmp
  have hr1 : 1 ≤ r := (one_le_div hvm).2 hvmp
  have hr0 : 0 < r := by linarith
  have hCJ : 0 ≤ CJ := by
    have he : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hρ : 0 ≤ ρbar := Real.sSup_nonneg (by
      rintro _ ⟨t, -, rfl⟩
      exact integral_nonneg fun x ↦ by positivity)
    positivity
  have hx0 : 0 < x := by simp only [x, cA]; positivity
  have hnc : 0 < nc := lt_min one_pos (by positivity)
  have hu : 0 < min 1 (L * √(nc * vmin) / 2) := lt_min one_pos (by positivity)
  have hmA : 0 < mA :=
    TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero (EReal.coe_lt_coe_iff.2 hu)
      (by rw [EReal.preimage_coe_Ioo]; exact Ioo_subset_Icc_self)
  have hθsI := interior_subset (hA hθs)
  set α := g * vmin * √(2 * ℓ / vmax) with hα
  have hα0 : 0 < α := by positivity
  have hαx : α * √ℓ = x := scale_mul_sqrt hvp hℓ0
  have hncα : nc * α ≤ √(2 * ℓ) / 2 := by
    have e : √r / (2 * L * √vmin) * (L * vmin * √(2 * ℓ / vmax)) = √(2 * ℓ) / 2 := by
      simp only [r]
      rw [sqrt_div hvp.le, sqrt_div (by positivity)]
      have : 0 < √vmin := sqrt_pos.2 hvm
      have : 0 < √vmax := sqrt_pos.2 hvp
      field_simp
      exact (sq_sqrt hvm.le).symm
    rw [← e, hα]
    gcongr
    exact min_le_right _ _
  -- the events and their probabilities
  set LR : ℝ → ℕ → Ω → ℝ := fun a n ω ↦ (a - θs) * ∑ i ∈ Finset.range n, X i ω -
    n * (cgf id 𝔪 a - cgf id 𝔪 θs) with hLR
  have h1 : ℙ {ω | ∃ n : ℕ, ℓ + g * ℓ / d < LR a₁ n ω} ≤
      ENNReal.ofReal (exp (-(ℓ + g * ℓ / d))) :=
    measure_exists_lt_llr_le (interior_subset (hA ⟨le_rfl, h₁₂.le⟩)) hθsI hX hXind _
  have h2 := measure_small_counts_le h𝔪 h₁₂ hA (vm := vmin) (vp := vmax) (ρ := ρbar) (C := CJ)
    rfl rfl rfl rfl hCJ hw hwθ hθs.2 hℓ0 hϑ.le hX hXind
  have h3 := measure_large_counts_le h𝔪 h₁₂ hA hvm (fun t ht ↦ (hmem t ht).1)
    (fun t ht ↦ (hmem t ht).2) hθs hXm hX hXind hℓ hr1 hα0 hαx (min_le_left _ _) hncα hmA
    (measureReal_mono (Icc_subset_Icc le_rfl (min_le_right _ _)))
  rw [hgw] at h2
  have hI := (hquad w hwA θs hθs).2
  rw [hgw] at hI
  refine three_ranges_le hvm hvp hℓ hg hd hdL hCJ hmA hϑ hϑ₁ rfl ENNReal.toReal_nonneg hI
    ((measure_mono ?_).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3)))
  rintro ω ⟨n, hn, hnω⟩
  have h := llr_of_glrIndex_lt h𝔪 h₁₂ hA (vm := vmin) (vp := vmax) rfl rfl hw hwθ hθs.2 hℓ0
    (le_add_of_nonneg_right (mul_nonneg hϑ.le posLog_nonneg)) hX hXind hn hnω
  rw [hgw] at h
  rcases h with ⟨-, h⟩ | ⟨hz, h⟩
  · exact Or.inl (Or.inl ⟨n, h⟩)
  · rcases le_or_gt (n : ℝ) (2 * ℓ) with hn2 | hn2
    · exact Or.inl (Or.inr ⟨n, hn, hn2, hz, hnω⟩)
    · exact Or.inr ⟨n, hn2, h⟩

end Incognita.P009
