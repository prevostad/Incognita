/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # P003, lem:kl-neg: negative part of the log-likelihood ratio

Proof of [INC-P003, lem:kl-neg], following the paper's proof: with `r := dP/dQ`,
`∫ (log r)⁻ dP = ∫ r (log r)⁻ dQ ≤ sup_{x ≥ 0} (-x log x) = 1/e`. Then the negative part has a
finite integral, so `log r` is `P`-integrable exactly when its positive part has a finite integral,
and the difference of the two integrals is `∫ llr dP = KL(P, Q)` (or `∞ = KL(P, Q)` otherwise).

## Main statements

* `kl_neg`: the frozen statement.
* `mul_ofReal_max_neg_log_le`: the pointwise bound `r · max (-log r) 0 ≤ e⁻¹` for finite `r ≥ 0`.
-/

@[expose] public section

open MeasureTheory InformationTheory Real

open scoped ENNReal

namespace Incognita.P003

/-- The pointwise bound of [INC-P003, proof of lem:kl-neg]: for a finite `r ∈ [0, ∞)`,
`r · (log r)⁻ ≤ e⁻¹`, since `-x log x ≤ e⁻¹` for every `x ≥ 0`. -/
lemma mul_ofReal_max_neg_log_le {r : ℝ≥0∞} (hr : r ≠ ∞) :
    r * ENNReal.ofReal (max (-log r.toReal) 0) ≤ ENNReal.ofReal (exp (-1)) := by
  rw [← ENNReal.ofReal_toReal hr, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  set x := r.toReal with hx_def
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  rcases le_total (-log x) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact (exp_pos _).le
  · rw [max_eq_left h]
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact (exp_pos _).le
    · have := mul_exp_neg_le_exp_neg_one (-log x)
      rwa [neg_neg, exp_log h0, mul_comm] at this

/-- The positive and negative parts of a real number add up to its norm in `[0, ∞]`. -/
lemma ofReal_max_add_ofReal_max_neg (y : ℝ) :
    ENNReal.ofReal (max y 0) + ENNReal.ofReal (max (-y) 0) = ‖y‖ₑ := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
  congr 1
  rcases le_total y 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]

/-- [INC-P003, lem:kl-neg] For probability measures `P ≪ Q`, the negative part of the
log-likelihood ratio has `P`-integral at most `1 / e`, is bounded by the `P`-integral of the
positive part, and the difference of the two integrals equals `klDiv P Q` in `[0, ∞]`. -/
theorem kl_neg {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    ∫⁻ x, ENNReal.ofReal (max (-llr P Q x) 0) ∂P ≤ ENNReal.ofReal (1 / Real.exp 1) ∧
      ∫⁻ x, ENNReal.ofReal (max (-llr P Q x) 0) ∂P ≤
        ∫⁻ x, ENNReal.ofReal (max (llr P Q x) 0) ∂P ∧
      (∫⁻ x, ENNReal.ofReal (max (llr P Q x) 0) ∂P) -
        (∫⁻ x, ENNReal.ofReal (max (-llr P Q x) 0) ∂P) = klDiv P Q := by
  set A := ∫⁻ x, ENNReal.ofReal (max (llr P Q x) 0) ∂P with hA_def
  set B := ∫⁻ x, ENNReal.ofReal (max (-llr P Q x) 0) ∂P with hB_def
  have hmeas := measurable_llr P Q
  -- The negative part: change of measure to `Q` and the pointwise bound.
  have hB : B ≤ ENNReal.ofReal (1 / Real.exp 1) := by
    have hm : Measurable fun x ↦ ENNReal.ofReal (max (-llr P Q x) 0) :=
      (hmeas.neg.max measurable_const).ennreal_ofReal
    rw [hB_def, ← lintegral_rnDeriv_mul hPQ hm.aemeasurable]
    calc ∫⁻ x, P.rnDeriv Q x * ENNReal.ofReal (max (-llr P Q x) 0) ∂Q
        ≤ ∫⁻ _, ENNReal.ofReal (exp (-1)) ∂Q := by
          refine lintegral_mono_ae ?_
          filter_upwards [Measure.rnDeriv_lt_top P Q] with x hx
          exact mul_ofReal_max_neg_log_le hx.ne
      _ = ENNReal.ofReal (1 / Real.exp 1) := by
          rw [lintegral_const, measure_univ, mul_one, exp_neg, one_div]
  have hB_top : B ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB
  have hAB : A + B = ∫⁻ x, ‖llr P Q x‖ₑ ∂P := by
    rw [hA_def, hB_def, ← lintegral_add_left (hmeas.max measurable_const).ennreal_ofReal]
    simp_rw [ofReal_max_add_ofReal_max_neg]
  by_cases hint : Integrable (llr P Q) P
  · -- Integrable case: `∫ llr dP = A - B ≥ 0` and `klDiv P Q = ofReal (∫ llr dP)`.
    have hA_top : A ≠ ∞ := by
      refine ne_top_of_le_ne_top hint.2.ne ?_
      rw [← hAB]
      exact le_self_add
    have hint_eq : ∫ x, llr P Q x ∂P = A.toReal - B.toReal := by
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, hA_def, hB_def]
      congr 2 <;> refine lintegral_congr fun x ↦ ?_
      · rcases le_total (llr P Q x) 0 with h | h
        · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
        · rw [max_eq_left h]
      · rcases le_total (llr P Q x) 0 with h | h
        · rw [max_eq_left (neg_nonneg.mpr h)]
        · rw [max_eq_right (neg_nonpos.mpr h), ENNReal.ofReal_zero,
            ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    have hkl : klDiv P Q = ENNReal.ofReal (∫ x, llr P Q x ∂P) := by
      rw [klDiv_of_ac_of_integrable hPQ hint]
      simp
    have hnonneg : 0 ≤ ∫ x, llr P Q x ∂P := by
      simpa using integral_llr_add_sub_measure_univ_nonneg hPQ hint
    have hle : B ≤ A := by
      rw [← ENNReal.toReal_le_toReal hB_top hA_top]
      linarith
    refine ⟨hB, hle, ?_⟩
    rw [hkl, hint_eq, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA_top,
      ENNReal.ofReal_toReal hB_top]
  · -- Non-integrable case: `A = ∞` and `klDiv P Q = ∞`.
    have hA_top : A = ∞ := by
      by_contra hA
      refine hint ⟨hmeas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, ← hAB]
      exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hA, lt_top_iff_ne_top.mpr hB_top⟩
    refine ⟨hB, hA_top ▸ le_top, ?_⟩
    rw [hA_top, klDiv_of_not_integrable hint, ENNReal.top_sub hB_top]

end Incognita.P003
