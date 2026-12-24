/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
public import TauCeti.InformationTheory.KullbackLeibler.Convex

/-! # Strict convexity of the relative entropy in its second argument

For a probability measure `P`, the map `Q ↦ KL(P ‖ Q)` is convex, but not strictly: `KL(P ‖ Q)` does
not see the part of `Q` singular with respect to `P`. The equality case at the midpoint says that
the two measures agree on a set of full `P`-measure. Tau Ceti's
`TauCeti.klDiv_smul_add_smul_lt` is the strict convexity in the first argument.

## Main statement

* `Incognita.exists_restrict_eq_of_klDiv_add_klDiv_le`: if
  `KL(P ‖ Q₁) + KL(P ‖ Q₂) ≤ 2 KL(P ‖ (Q₁ + Q₂) / 2)`, both finite, then `Q₁` and `Q₂` coincide on a
  measurable set of full `P`-measure.
-/

public section

open MeasureTheory InformationTheory Real

open scoped ENNReal NNReal

namespace Incognita

variable {α : Type*} {mα : MeasurableSpace α} {P Q₁ Q₂ : Measure α}

/-- **Equality case of the convexity in the second argument.** If the relative entropy of `P` to
the midpoint of two probability measures `Q₁`, `Q₂` is not below the mean of the two relative
entropies, both finite, then `Q₁` and `Q₂` coincide on a measurable set of full `P`-measure. -/
lemma exists_restrict_eq_of_klDiv_add_klDiv_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q₂] (h₁ : klDiv P Q₁ ≠ ∞) (h₂ : klDiv P Q₂ ≠ ∞)
    (h : klDiv P Q₁ + klDiv P Q₂ ≤ 2 * klDiv P ((2⁻¹ : ℝ≥0) • Q₁ + (2⁻¹ : ℝ≥0) • Q₂)) :
    ∃ A, MeasurableSet A ∧ P Aᶜ = 0 ∧ Q₁.restrict A = Q₂.restrict A := by
  have hab : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ two_ne_zero]
  have hξle := TauCeti.klDiv_smul_add_smul_smul_add_smul_le (μ₁ := P) (μ₂ := P)
    (ν₁ := Q₁) (ν₂ := Q₂) 2⁻¹ 2⁻¹
  rw [← add_smul, hab, one_smul] at hξle
  set ξ : Measure α := (2⁻¹ : ℝ≥0) • Q₁ + (2⁻¹ : ℝ≥0) • Q₂ with hξ
  have : IsProbabilityMeasure ξ := ⟨by
    simp only [hξ, add_apply, smul_apply, measure_univ, ← add_smul, hab, one_smul]⟩
  have hξtop : klDiv P ξ ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hξle
  obtain ⟨hac₁, hint₁⟩ := klDiv_ne_top_iff.1 h₁
  obtain ⟨hac₂, hint₂⟩ := klDiv_ne_top_iff.1 h₂
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hξtop
  have h2 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  have hQ₁ : Q₁ ≪ ξ := (Measure.absolutelyContinuous_smul h2).add_right _
  have hQ₂ : Q₂ ≪ ξ := (Measure.absolutelyContinuous_smul h2).add_right' _
  -- the two densities with respect to the midpoint add up to `2`
  have hsum : ∀ᵐ x ∂ξ, (Q₁.rnDeriv ξ x).toReal + (Q₂.rnDeriv ξ x).toReal = 2 := by
    filter_upwards [ξ.rnDeriv_self, Measure.rnDeriv_add' ((2⁻¹ : ℝ≥0) • Q₁) ((2⁻¹ : ℝ≥0) • Q₂) ξ,
      Measure.rnDeriv_smul_left' Q₁ ξ 2⁻¹, Measure.rnDeriv_smul_left' Q₂ ξ 2⁻¹,
      Q₁.rnDeriv_lt_top ξ, Q₂.rnDeriv_lt_top ξ] with x h3 h4 h5 h6 h7 h8
    rw [← hξ, h3, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply, ENNReal.smul_def,
      ENNReal.smul_def, smul_eq_mul, smul_eq_mul, ← mul_add] at h4
    have h9 := congrArg ENNReal.toReal h4
    rw [ENNReal.toReal_mul, ENNReal.toReal_add h7.ne h8.ne] at h9
    norm_num at h9
    linarith
  -- so the sum of their logarithms is nonpositive, and zero only if both are `1`
  have hlog : ∀ᵐ x ∂P, llr Q₁ ξ x + llr Q₂ ξ x ≤ 0 ∧
      (llr Q₁ ξ x + llr Q₂ ξ x = 0 → Q₁.rnDeriv ξ x = 1 ∧ Q₂.rnDeriv ξ x = 1) := by
    filter_upwards [hac.ae_le hsum, hac₁.ae_le (Measure.rnDeriv_pos hQ₁),
      hac₂.ae_le (Measure.rnDeriv_pos hQ₂), hac.ae_le (Q₁.rnDeriv_lt_top ξ),
      hac.ae_le (Q₂.rnDeriv_lt_top ξ)] with x h3 h4 h5 h6 h7
    have h8 := ENNReal.toReal_pos h4.ne' h6.ne
    have h9 := ENNReal.toReal_pos h5.ne' h7.ne
    have hl₁ := log_le_sub_one_of_pos h8
    have hl₂ := log_le_sub_one_of_pos h9
    simp only [llr_def]
    refine ⟨by linarith, fun h0 ↦ ?_⟩
    have h10 : (Q₁.rnDeriv ξ x).toReal = 1 := by
      by_contra hne
      linarith [log_lt_sub_one_of_pos h8 hne]
    exact ⟨(ENNReal.toReal_eq_one_iff _).1 h10, (ENNReal.toReal_eq_one_iff _).1 (by linarith)⟩
  have hchain₁ := TauCeti.llr_add_llr hac₁ hac
  have hchain₂ := TauCeti.llr_add_llr hac₂ hac
  have hzero : ∀ᵐ x ∂P, llr Q₁ ξ x + llr Q₂ ξ x = 0 := by
    have heq : (fun x ↦ -(llr Q₁ ξ x + llr Q₂ ξ x)) =ᵐ[P]
        fun x ↦ llr P Q₁ x + llr P Q₂ x - 2 * llr P ξ x := by
      filter_upwards [hchain₁, hchain₂] with x h3 h4
      simp only [Pi.add_apply] at h3 h4
      linarith
    have hi : Integrable (fun x ↦ llr P Q₁ x + llr P Q₂ x - 2 * llr P ξ x) P :=
      (hint₁.add hint₂).sub (hint.const_mul 2)
    have hle : ∫ x, -(llr Q₁ ξ x + llr Q₂ ξ x) ∂P ≤ 0 := by
      have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hξtop) h
      rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, toReal_klDiv_of_measure_eq hac₁ (by simp),
        toReal_klDiv_of_measure_eq hac₂ (by simp), toReal_klDiv_of_measure_eq hac (by simp),
        ENNReal.toReal_ofNat] at h'
      have h5 : ∫ x, (llr P Q₁ x + llr P Q₂ x) ∂P = ∫ x, llr P Q₁ x ∂P + ∫ x, llr P Q₂ x ∂P :=
        integral_add hint₁ hint₂
      rw [integral_congr_ae heq, integral_sub (by exact hint₁.add hint₂) (hint.const_mul 2), h5,
        integral_const_mul]
      linarith
    have hnn : 0 ≤ᵐ[P] fun x ↦ -(llr Q₁ ξ x + llr Q₂ ξ x) := hlog.mono fun x hx ↦
      neg_nonneg.2 hx.1
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (hi.congr heq.symm)).1
      (le_antisymm hle (integral_nonneg_of_ae hnn))] with x hx
    exact neg_eq_zero.1 hx
  -- the set where both densities are `1`
  have hA : MeasurableSet ({x | Q₁.rnDeriv ξ x = 1} ∩ {x | Q₂.rnDeriv ξ x = 1}) :=
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  refine ⟨_, hA, ?_, ?_⟩
  · exact ae_iff.1 (by filter_upwards [hlog, hzero] with x h3 h4 using h3.2 h4)
  · have key : ∀ {Q' : Measure α} [IsProbabilityMeasure Q'], Q' ≪ ξ → ∀ {A : Set α},
        MeasurableSet A → (∀ x ∈ A, Q'.rnDeriv ξ x = 1) → Q'.restrict A = ξ.restrict A := by
      intro Q' _ hQ' A hA h1
      ext s hs
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
        ← Measure.setLIntegral_rnDeriv hQ', setLIntegral_congr_fun (hs.inter hA)
        fun x hx ↦ h1 x hx.2, setLIntegral_one]
    exact (key hQ₁ hA fun x hx ↦ hx.1).trans (key hQ₂ hA fun x hx ↦ hx.2).symm

end Incognita
