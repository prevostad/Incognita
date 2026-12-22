/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.CrossingTail

/-! # P009, `lem:ma3-normal`(i): the normal cost of a non-increasing boundary

Let `β` be positive and non-increasing on the counts `s ≥ 1`, `Δ > 0`, `α(s) = Δ √s - β_s`,
`k(z) = #{s ≥ 1 : α(s) < z}`, `β̂(z) = β_{max {k(z), 1}}` and `Z ∼ 𝒩(0, 1)`. The file proves:

* `le_ncard_iff_sub_lt`: `s ≤ k(z) ↔ α(s) < z` for `s ≥ 1`. The other lemmas take any
  `k : ℝ → ℕ` with this property;
* `tsum_cdf_eq_integral_count`: `∑_{s ≥ 1} Φ̄(α(s)) = E k(Z)`;
* `count_mul_le`: the penalty `(z + β̂(z))² / 2 - (Δ² / 2) k(z)` is non-negative;
* `normal_cost_add_penalty_le`: `(Δ² / 2) ∑_{s ≥ 1} Φ̄(α(s)) + E[penalty] ≤ 1/2 + E[β̂²] / 2`,
  shared by [INC-P009, Lemma `lem:ma3-normal`(i)], which drops the penalty, and by
  [INC-P009, Lemma `lem:normal-raised`], which needs it;
* `integral_level_sq_le`: `E[β̂²] ≤ β²_{max {k(-z₀), 1}} + β₁² Φ̄(z₀)`;
* `normal_cost_level`: the frozen statement of [INC-P009, Lemma `lem:ma3-normal`(i)].

Chebyshev's covariance inequality `E[Z β̂(Z)] ≤ 0` is here the pointwise inequality
`z β̂(z) ≤ z β̂(0)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability

open scoped ENNReal

namespace Incognita.P009

/-- The count `k(z) = #{s ≥ 1 : Δ √s - β_s < z}` of [INC-P009, Lemma `lem:ma3-normal`(i)] is the
largest `s ≥ 1` with `Δ √s - β_s < z` (or `0`): `s ≤ k(z)` if and only if `Δ √s - β_s < z`. -/
lemma le_ncard_iff_sub_lt {β : ℕ → ℝ} (hβmono : ∀ s s', 1 ≤ s → s ≤ s' → β s' ≤ β s) {Δ : ℝ}
    (hΔ : 0 < Δ) (z : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    s ≤ {s : ℕ | 1 ≤ s ∧ Δ * √(s : ℝ) - β s < z}.ncard ↔ Δ * √(s : ℝ) - β s < z := by
  set S := {s : ℕ | 1 ≤ s ∧ Δ * √(s : ℝ) - β s < z}
  have hdown : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ∈ S → i ∈ S := by
    intro i j hi hij hj
    refine ⟨hi, lt_of_le_of_lt ?_ hj.2⟩
    have h1 : √(i : ℝ) ≤ √(j : ℝ) := sqrt_le_sqrt (by exact_mod_cast hij)
    have h2 := hβmono i j hi hij
    nlinarith
  have hfin : S.Finite := by
    refine (Set.finite_Iic ⌈((z + β 1) / Δ) ^ 2⌉₊).subset fun j hj ↦ ?_
    have h1 : Δ * √(j : ℝ) < z + β 1 := by linarith [hj.2, hβmono 1 j le_rfl hj.1]
    have h2 : √(j : ℝ) < (z + β 1) / Δ := by rwa [lt_div_iff₀ hΔ, mul_comm]
    have h3 : (j : ℝ) ≤ ((z + β 1) / Δ) ^ 2 := by
      rw [← sq_sqrt (Nat.cast_nonneg (α := ℝ) j)]
      exact pow_le_pow_left₀ (sqrt_nonneg _) h2.le 2
    exact_mod_cast h3.trans (Nat.le_ceil _)
  constructor
  · intro h
    by_contra hlt
    have hsub : S ⊆ (Finset.Ico 1 s : Set ℕ) := fun j hj ↦ by
      rw [Finset.coe_Ico]
      refine ⟨hj.1, ?_⟩
      by_contra hsj
      exact hlt (hdown s j hs (not_lt.1 hsj) hj).2
    have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Nat.card_Ico] at this
    omega
  · intro h
    have hsub : (Finset.Icc 1 s : Set ℕ) ⊆ S := fun j hj ↦ by
      rw [Finset.coe_Icc] at hj
      exact hdown j s hj.1 hj.2 ⟨hs, h⟩
    have := Set.ncard_le_ncard hsub hfin
    rwa [Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel] at this

section Count

variable {β : ℕ → ℝ} {Δ : ℝ} {k : ℝ → ℕ}

/-- The count is non-decreasing. -/
lemma monotone_of_le_iff (hk : ∀ z, ∀ s, 1 ≤ s → (s ≤ k z ↔ Δ * √(s : ℝ) - β s < z)) :
    Monotone k := by
  intro z z' hz
  rcases Nat.eq_zero_or_pos (k z) with h | h
  · simp [h]
  · exact (hk z' _ h).2 (((hk z _ h).1 le_rfl).trans_le hz)

/-- `(Δ² / 2) k(z) ≤ (z + β̂(z))² / 2` with `β̂(z) = β_{max {k(z), 1}}` [INC-P009, proof of Lemma
`lem:ma3-normal`(i), Step 2]. -/
lemma count_mul_le (hΔ : 0 < Δ)
    (hk : ∀ z, ∀ s, 1 ≤ s → (s ≤ k z ↔ Δ * √(s : ℝ) - β s < z)) (z : ℝ) :
    0 ≤ (z + β (max (k z) 1)) ^ 2 / 2 - Δ ^ 2 / 2 * k z := by
  rcases Nat.eq_zero_or_pos (k z) with h | h
  · rw [h]; simp only [Nat.cast_zero, mul_zero, sub_zero]; positivity
  · rw [max_eq_left (Nat.succ_le_of_lt h)]
    have h1 := (hk z _ h).1 le_rfl
    have h2 : (Δ * √(k z : ℝ)) ^ 2 ≤ (z + β (k z)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)] at h2
    linarith

/-- `β̂(z) = β_{max {k(z), 1}}` is non-increasing in `z`. -/
lemma antitone_level (hβmono : ∀ s s', 1 ≤ s → s ≤ s' → β s' ≤ β s)
    (hk : ∀ z, ∀ s, 1 ≤ s → (s ≤ k z ↔ Δ * √(s : ℝ) - β s < z)) :
    Antitone fun z ↦ β (max (k z) 1) := fun _ _ hz ↦
  hβmono _ _ (le_max_right _ _) (max_le_max_right 1 (monotone_of_le_iff hk hz))

/-- `β̂` is bounded by `β₁`: any power of it is integrable for a finite measure. -/
lemma integrable_level_pow (hβ : ∀ s, 1 ≤ s → 0 < β s)
    (hβmono : ∀ s s', 1 ≤ s → s ≤ s' → β s' ≤ β s)
    (hk : ∀ z, ∀ s, 1 ≤ s → (s ≤ k z ↔ Δ * √(s : ℝ) - β s < z)) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (p : ℕ) : Integrable (fun z ↦ β (max (k z) 1) ^ p) ν := by
  refine Integrable.of_bound
    ((antitone_level hβmono hk).measurable.pow_const p).aestronglyMeasurable (β 1 ^ p)
    (ae_of_all _ fun z ↦ ?_)
  have h0 := (hβ _ (le_max_right (k z) 1)).le
  rw [norm_of_nonneg (pow_nonneg h0 p)]
  exact pow_le_pow_left₀ h0 (hβmono _ _ le_rfl (le_max_right _ _)) p

/-- `(z + β̂(z))²` is integrable under `𝒩(0, 1)`, and `E[(Z + β̂(Z))²] ≤ 1 + E[β̂(Z)²]`: the cross
term is non-positive [INC-P009, proof of Lemma `lem:ma3-normal`(i), Step 3]. -/
lemma integral_add_level_sq_le (hβ : ∀ s, 1 ≤ s → 0 < β s)
    (hβmono : ∀ s s', 1 ≤ s → s ≤ s' → β s' ≤ β s)
    (hk : ∀ z, ∀ s, 1 ≤ s → (s ≤ k z ↔ Δ * √(s : ℝ) - β s < z)) :
    Integrable (fun z ↦ (z + β (max (k z) 1)) ^ 2) (gaussianReal 0 1) ∧
      ∫ z, (z + β (max (k z) 1)) ^ 2 ∂gaussianReal 0 1 ≤
        1 + ∫ z, β (max (k z) 1) ^ 2 ∂gaussianReal 0 1 := by
  set h : ℝ → ℝ := fun z ↦ β (max (k z) 1)
  have hh2 : Integrable (fun z ↦ h z ^ 2) (gaussianReal 0 1) :=
    integrable_level_pow hβ hβmono hk _ 2
  have hz1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
    simpa using LMLExplore.integrable_sub_sq_gaussianReal (μ := 0) (v := 1) 0
  have hdom : Integrable (fun z ↦ z ^ 2 + 2 * h 0 * z + h z ^ 2) (gaussianReal 0 1) :=
    (hz2.add (hz1.const_mul _)).add hh2
  have hle : ∀ z, (z + h z) ^ 2 ≤ z ^ 2 + 2 * h 0 * z + h z ^ 2 := by
    intro z
    have : z * (h z - h 0) ≤ 0 := by
      rcases le_total 0 z with hz | hz
      · exact mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.2 (antitone_level hβmono hk hz))
      · exact mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.2 (antitone_level hβmono hk hz))
    nlinarith
  have hint : Integrable (fun z ↦ (z + h z) ^ 2) (gaussianReal 0 1) := by
    refine hdom.mono' ((measurable_id.add
      (antitone_level hβmono hk).measurable).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_of_nonneg (sq_nonneg _)]
    exact hle z
  refine ⟨hint, (integral_mono hint hdom hle).trans (le_of_eq ?_)⟩
  have hv := LMLExplore.integral_sub_sq_gaussianReal (μ := 0) (v := 1) 0
  simp only [sub_zero, NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at hv
  have h1 : ∫ z, (z ^ 2 + 2 * h 0 * z) ∂gaussianReal 0 1 = 1 := by
    rw [integral_add hz2 (hz1.const_mul _), integral_const_mul, integral_id_gaussianReal, hv]
    ring
  have h2 := integral_add (hz2.add (hz1.const_mul (2 * h 0))) hh2
  simp only [Pi.add_apply] at h2
  rw [h2, h1]

/-- **The exact form** [INC-P009, proof of Lemma `lem:ma3-normal`(i), Step 1]:
`∑_{s ≥ 1} Φ̄(α(s)) = E k(Z)`, with the summability of the series and the integrability of `k`. -/
lemma tsum_cdf_eq_integral_count (hβ : ∀ s, 1 ≤ s → 0 < β s)
    (hβmono : ∀ s s', 1 ≤ s → s ≤ s' → β s' ≤ β s) (hΔ : 0 < Δ)
    (hk : ∀ z, ∀ s, 1 ≤ s → (s ≤ k z ↔ Δ * √(s : ℝ) - β s < z)) :
    Integrable (fun z ↦ (k z : ℝ)) (gaussianReal 0 1) ∧
      Summable (fun s : ℕ ↦
        cdf (gaussianReal 0 1) (-(Δ * √((s + 1 : ℕ) : ℝ) - β (s + 1)))) ∧
      ∑' s : ℕ, cdf (gaussianReal 0 1) (-(Δ * √((s + 1 : ℕ) : ℝ) - β (s + 1))) =
        ∫ z, (k z : ℝ) ∂gaussianReal 0 1 := by
  have hkm : Measurable fun z ↦ (k z : ℝ) :=
    (Nat.mono_cast.comp (monotone_of_le_iff hk)).measurable
  have hkint : Integrable (fun z ↦ (k z : ℝ)) (gaussianReal 0 1) := by
    refine ((integral_add_level_sq_le hβ hβmono hk).1.div_const (Δ ^ 2)).mono'
      hkm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [norm_of_nonneg (Nat.cast_nonneg _), le_div_iff₀ (by positivity)]
    linarith [count_mul_le hΔ hk z]
  have hterm : ∀ s : ℕ, gaussianReal 0 1 {z | s + 1 ≤ k z} =
      ENNReal.ofReal (cdf (gaussianReal 0 1) (-(Δ * √((s + 1 : ℕ) : ℝ) - β (s + 1)))) := by
    intro s
    have hset : {z : ℝ | s + 1 ≤ k z} = Ioi (Δ * √((s + 1 : ℕ) : ℝ) - β (s + 1)) := by
      ext z; exact hk z _ (Nat.le_add_left 1 s)
    rw [hset, ← ofReal_measureReal (measure_ne_top _ _),
      measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
    simp
  have hcount : ∀ z, ∑' s : ℕ, {z | s + 1 ≤ k z}.indicator (1 : ℝ → ℝ≥0∞) z = k z := by
    intro z
    rw [tsum_eq_sum (s := Finset.range (k z)) fun s hs ↦ by
      simp only [Finset.mem_range, not_lt] at hs
      simp [Set.indicator_apply]; omega]
    rw [Finset.sum_congr rfl fun s hs ↦ show _ = (1 : ℝ≥0∞) by
      simp only [Finset.mem_range] at hs
      simp [Set.indicator_apply]; omega]
    simp
  have hsets : ∀ s : ℕ, MeasurableSet {z | s + 1 ≤ k z} := fun s ↦
    measurableSet_le measurable_const (monotone_of_le_iff hk).measurable
  have htotal : ∑' s : ℕ, ENNReal.ofReal
      (cdf (gaussianReal 0 1) (-(Δ * √((s + 1 : ℕ) : ℝ) - β (s + 1)))) =
        ENNReal.ofReal (∫ z, (k z : ℝ) ∂gaussianReal 0 1) := by
    calc _ = ∑' s : ℕ, ∫⁻ z, {z | s + 1 ≤ k z}.indicator 1 z ∂gaussianReal 0 1 := by
          congr 1; ext s; rw [lintegral_indicator_one (hsets s), hterm s]
      _ = ∫⁻ z, ∑' s : ℕ, {z | s + 1 ≤ k z}.indicator 1 z ∂gaussianReal 0 1 :=
          (lintegral_tsum fun s ↦ (measurable_one.indicator (hsets s)).aemeasurable).symm
      _ = _ := by
          rw [ofReal_integral_eq_lintegral_ofReal hkint (ae_of_all _ fun z ↦ Nat.cast_nonneg _)]
          simp_rw [hcount, ENNReal.ofReal_natCast]
  have hnn : ∀ s : ℕ, 0 ≤ cdf (gaussianReal 0 1) (-(Δ * √((s + 1 : ℕ) : ℝ) - β (s + 1))) :=
    fun s ↦ cdf_nonneg _ _
  have hsum : Summable (fun s : ℕ ↦
      cdf (gaussianReal 0 1) (-(Δ * √((s + 1 : ℕ) : ℝ) - β (s + 1)))) := by
    have hfin := ENNReal.summable_toReal (htotal.trans_ne ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (hnn _)] using hfin
  refine ⟨hkint, hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum] at htotal
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn)
    (integral_nonneg fun z ↦ Nat.cast_nonneg _)).1 htotal

/-- **The normal cost with its penalty** [INC-P009, proofs of Lemma `lem:ma3-normal`(i) and of
Lemma `lem:normal-raised`, Steps 1 to 3]: with `β̂(z) = β_{max {k(z), 1}}` and the penalty
`pen(z) = (z + β̂(z))² / 2 - (Δ² / 2) k(z) ≥ 0` (`count_mul_le`),
`(Δ² / 2) ∑_{s ≥ 1} Φ̄(α(s)) + E[pen(Z)] ≤ 1/2 + E[β̂(Z)²] / 2`; the penalty is integrable. -/
lemma normal_cost_add_penalty_le (hβ : ∀ s, 1 ≤ s → 0 < β s)
    (hβmono : ∀ s s', 1 ≤ s → s ≤ s' → β s' ≤ β s) (hΔ : 0 < Δ)
    (hk : ∀ z, ∀ s, 1 ≤ s → (s ≤ k z ↔ Δ * √(s : ℝ) - β s < z)) :
    Integrable (fun z ↦ (z + β (max (k z) 1)) ^ 2 / 2 - Δ ^ 2 / 2 * k z) (gaussianReal 0 1) ∧
      Δ ^ 2 / 2 * ∑' s : ℕ, cdf (gaussianReal 0 1) (-(Δ * √((s + 1 : ℕ) : ℝ) - β (s + 1))) +
          ∫ z, ((z + β (max (k z) 1)) ^ 2 / 2 - Δ ^ 2 / 2 * k z) ∂gaussianReal 0 1 ≤
        1 / 2 + 1 / 2 * ∫ z, β (max (k z) 1) ^ 2 ∂gaussianReal 0 1 := by
  obtain ⟨hkint, -, hsum⟩ := tsum_cdf_eq_integral_count hβ hβmono hΔ hk
  obtain ⟨hsq, hle⟩ := integral_add_level_sq_le hβ hβmono hk
  refine ⟨(hsq.div_const 2).sub (hkint.const_mul _), ?_⟩
  rw [hsum, integral_sub (hsq.div_const 2) (hkint.const_mul _), integral_div, integral_const_mul]
  linarith

/-- `E[β̂(Z)²] ≤ β²_{max {k(-z₀), 1}} + β₁² Φ̄(z₀)` [INC-P009, proof of Lemma `lem:ma3-normal`(i),
Step 4] (`z₀ ≥ 0` is not used). -/
lemma integral_level_sq_le (hβ : ∀ s, 1 ≤ s → 0 < β s)
    (hβmono : ∀ s s', 1 ≤ s → s ≤ s' → β s' ≤ β s)
    (hk : ∀ z, ∀ s, 1 ≤ s → (s ≤ k z ↔ Δ * √(s : ℝ) - β s < z)) (z₀ : ℝ) :
    ∫ z, β (max (k z) 1) ^ 2 ∂gaussianReal 0 1 ≤
      β (max (k (-z₀)) 1) ^ 2 + β 1 ^ 2 * cdf (gaussianReal 0 1) (-z₀) := by
  have hind : Integrable ((Iic (-z₀)).indicator fun _ ↦ β 1 ^ 2) (gaussianReal 0 1) :=
    (integrable_const _).indicator measurableSet_Iic
  calc ∫ z, β (max (k z) 1) ^ 2 ∂gaussianReal 0 1
      ≤ ∫ z, (β (max (k (-z₀)) 1) ^ 2 + (Iic (-z₀)).indicator (fun _ ↦ β 1 ^ 2) z)
          ∂gaussianReal 0 1 := by
        refine integral_mono (integrable_level_pow hβ hβmono hk _ 2)
          ((integrable_const _).add hind) fun z ↦ ?_
        have h0 := (hβ _ (le_max_right (k z) 1)).le
        by_cases hz : z ≤ -z₀
        · simp only [Set.indicator_of_mem (mem_Iic.2 hz)]
          have := pow_le_pow_left₀ h0 (hβmono _ _ le_rfl (le_max_right (k z) 1)) 2
          nlinarith [sq_nonneg (β (max (k (-z₀)) 1))]
        · simp only [Set.indicator_of_notMem (fun h ↦ hz (mem_Iic.1 h)), add_zero]
          exact pow_le_pow_left₀ h0 (antitone_level hβmono hk (not_le.1 hz).le) 2
    _ = _ := by
        rw [integral_add (integrable_const _) hind, integral_indicator_const _ measurableSet_Iic,
          cdf_eq_real]
        simp [mul_comm]

end Count

/-- [INC-P009, Lemma `lem:ma3-normal`(i)] Let `(β_s)_{s ≥ 1}` be positive and non-increasing,
`Δ > 0`, `α(s) = Δ √s - β_s`, `k(z) = #{s ≥ 1 : α(s) < z}` for `z ∈ ℝ`, and `Z ∼ 𝒩(0, 1)`. Then
`(Δ²/2) ∑_{s ≥ 1} Φ̄(α(s)) ≤ 1/2 + (1/2) E[β²_{max {k(Z), 1}}]`, and, for every `z₀ ≥ 0`,
`(Δ²/2) ∑_{s ≥ 1} Φ̄(α(s)) ≤ 1/2 + (1/2) β²_{max {k(-z₀), 1}} + (1/2) β₁² Φ̄(z₀)`. -/
theorem normal_cost_level (β : ℕ → ℝ) (hβ : ∀ s, 1 ≤ s → 0 < β s)
    (hβmono : ∀ s s', 1 ≤ s → s ≤ s' → β s' ≤ β s) {Δ : ℝ} (hΔ : 0 < Δ) :
    let Φbar : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x)
    let α : ℕ → ℝ := fun s ↦ Δ * √(s : ℝ) - β s
    let k : ℝ → ℕ := fun z ↦ {s : ℕ | 1 ≤ s ∧ α s < z}.ncard
    Summable (fun s : ℕ ↦ Φbar (α (s + 1))) ∧
      Δ ^ 2 / 2 * ∑' s : ℕ, Φbar (α (s + 1)) ≤
        1 / 2 + 1 / 2 * ∫ z, β (max (k z) 1) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 ∧
      ∀ z₀ : ℝ, 0 ≤ z₀ →
        Δ ^ 2 / 2 * ∑' s : ℕ, Φbar (α (s + 1)) ≤
          1 / 2 + 1 / 2 * β (max (k (-z₀)) 1) ^ 2 + 1 / 2 * β 1 ^ 2 * Φbar z₀ := by
  intro Φbar α k
  have hk : ∀ z, ∀ s, 1 ≤ s → (s ≤ k z ↔ Δ * √(s : ℝ) - β s < z) :=
    fun z _ hs ↦ le_ncard_iff_sub_lt hβmono hΔ z hs
  have hle := (normal_cost_add_penalty_le hβ hβmono hΔ hk).2
  have hpen : 0 ≤ ∫ z, ((z + β (max (k z) 1)) ^ 2 / 2 - Δ ^ 2 / 2 * k z) ∂gaussianReal 0 1 :=
    integral_nonneg fun z ↦ count_mul_le hΔ hk z
  have h1 : Δ ^ 2 / 2 * ∑' s : ℕ, Φbar (α (s + 1)) ≤
      1 / 2 + 1 / 2 * ∫ z, β (max (k z) 1) ^ 2 ∂gaussianReal 0 1 := by
    simp only [Φbar, α]
    linarith
  refine ⟨(tsum_cdf_eq_integral_count hβ hβmono hΔ hk).2.1, h1, fun z₀ _ ↦ h1.trans ?_⟩
  have h2 := integral_level_sq_le hβ hβmono hk z₀
  simp only [Φbar]
  linarith

end Incognita.P009
