/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForTauCeti.Probability.BrownianMotion.Martingale
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-! # The quartic martingale `W⁴ - 6 t W² + 3 t²` of a filtered Brownian motion

For a pre-Brownian motion `W` relative to a filtration `ℱ` (Tau Ceti's
`IsFilteredPreBrownianReal`), the process `W_t⁴ - 6 t W_t² + 3 t²` (the fourth Hermite polynomial
in `W_t` with variance `t`) is a martingale. As for `W` and `W² - t`
(`Incognita/ForTauCeti/Probability/BrownianMotion/Martingale.lean`), it follows from the
independence of the increment `D = W_t - W_s` and `ℱ_s` and from the moments of its law
`N(0, t - s)`: `E D = E D³ = 0`, `E D² = t - s`, `E D⁴ = 3 (t - s)²`.

## Main statements

* `TauCeti.Probability.IsFilteredPreBrownianReal.setIntegral_quartic_eq`: the martingale identity
  on the sets of `ℱ_s`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.martingale_quartic`: the martingale.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- The integrable `ℱ_s`-measurable variables are uncorrelated with the centred polynomials of the
increment `W_t - W_s`: `E[Y g(W_t - W_s)] = 0` when `E g(W_t - W_s) = 0`, and the product is
integrable. -/
lemma integrable_and_integral_mul_comp_sub_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    {s t : ℝ≥0} (hst : s ≤ t) {Y : Ω → ℝ} (hY : Measurable[ℱ s] Y) (hYi : Integrable Y P)
    {g : ℝ → ℝ} (hg : Measurable g) (hgi : Integrable (fun ω ↦ g (W t ω - W s ω)) P)
    (hg0 : ∫ ω, g (W t ω - W s ω) ∂P = 0) :
    Integrable (fun ω ↦ Y ω * g (W t ω - W s ω)) P ∧
      ∫ ω, Y ω * g (W t ω - W s ω) ∂P = 0 := by
  have hind : Y ⟂ᵢ[P] (fun ω ↦ g (W t ω - W s ω)) := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (hW.indep_sub hst).symm
      hY.comap_le) ?_
    exact (hg.comp (comap_measurable (W t - W s))).comap_le
  refine ⟨hind.integrable_mul hYi hgi, ?_⟩
  rw [hW.integral_mul_comp_sub hst hY hg, hg0, mul_zero]

/-- The martingale property of `W⁴ - 6 t W² + 3 t²` on the sets of `ℱ_s`. -/
lemma setIntegral_quartic_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (W t ω ^ 4 - 6 * t * W t ω ^ 2 + 3 * (t : ℝ) ^ 2) ∂P =
      ∫ ω in A, (W s ω ^ 4 - 6 * s * W s ω ^ 2 + 3 * (s : ℝ) ^ 2) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hA' := ℱ.le s A hA
  have hlaw := hW.toIsPreBrownianReal.hasLaw_sub_of_le hst
  set v : ℝ≥0 := t - s with hv
  have hvr : (v : ℝ) = t - s := NNReal.coe_sub hst
  have hpow : ∀ (r : ℝ≥0) (k : ℕ), Integrable (fun ω ↦ W r ω ^ k) P := fun r k ↦
    (hW.toIsPreBrownianReal.memLp_pow_eval r k (p := 1) (by simp)).integrable le_rfl
  have hD : ∀ k : ℕ, Integrable (fun ω ↦ (W t ω - W s ω) ^ k) P := fun k ↦
    hlaw.integrable_comp (integrable_pow_gaussianReal 0 v k)
  have hDm : ∀ k : ℕ, ∫ ω, (W t ω - W s ω) ^ k ∂P = ∫ x, x ^ k ∂gaussianReal 0 v := fun k ↦
    hlaw.integral_comp (f := fun x : ℝ ↦ x ^ k) (by fun_prop)
  have hm1 : ∫ x, x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  have hm2 : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
    rw [integral_sq_gaussianReal]
    simp
  have hm3 : ∫ x, x ^ 3 ∂gaussianReal 0 v = 0 := by
    have h := centralMoment_id_two_mul_add_one_gaussianReal (0 : ℝ) v 1
    simpa [centralMoment, integral_id_gaussianReal] using h
  have hm4 : ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
    simpa using integral_sub_pow_four_gaussianReal (0 : ℝ) v
  have hXs : ∀ k : ℕ, Measurable[ℱ s] fun ω ↦ W s ω ^ k := fun k ↦ (hW.adapted s).pow_const k
  -- the four terms of `N_t - N_s` on `A`
  obtain ⟨i1, e1⟩ := hW.integrable_and_integral_mul_comp_sub_eq_zero hst
    (Y := A.indicator fun ω ↦ 4 * W s ω ^ 3 - 12 * t * W s ω)
    ((((hXs 3).const_mul 4).sub ((hW.adapted s).const_mul (12 * t))).indicator hA)
    ((((hpow s 3).const_mul 4).sub
      ((hW.toIsPreBrownianReal.integrable_eval s).const_mul (12 * t))).indicator hA')
    (g := fun x ↦ x) measurable_id ((hD 1).congr (ae_of_all _ fun ω ↦ by simp))
    (by rw [show (fun ω ↦ W t ω - W s ω) = fun ω ↦ (W t ω - W s ω) ^ 1 by simp, hDm 1]
        simp [hm1])
  obtain ⟨i2, e2⟩ := hW.integrable_and_integral_mul_comp_sub_eq_zero hst
    (Y := A.indicator fun ω ↦ 6 * W s ω ^ 2) (((hXs 2).const_mul 6).indicator hA)
    (((hpow s 2).const_mul 6).indicator hA') (g := fun x ↦ x ^ 2 - v) (by fun_prop)
    ((hD 2).sub (integrable_const _))
    (by rw [integral_sub (hD 2) (integrable_const _), hDm 2, hm2]; simp)
  obtain ⟨i3, e3⟩ := hW.integrable_and_integral_mul_comp_sub_eq_zero hst
    (Y := A.indicator fun ω ↦ 4 * W s ω) (((hW.adapted s).const_mul 4).indicator hA)
    (((hW.toIsPreBrownianReal.integrable_eval s).const_mul 4).indicator hA')
    (g := fun x ↦ x ^ 3) (by fun_prop) (hD 3) (by rw [hDm 3, hm3])
  obtain ⟨i4, e4⟩ := hW.integrable_and_integral_mul_comp_sub_eq_zero hst
    (Y := A.indicator fun _ ↦ 1) (measurable_const.indicator hA)
    ((integrable_const _).indicator hA')
    (g := fun x ↦ x ^ 4 - 6 * t * x ^ 2 + 3 * (t : ℝ) ^ 2 - 3 * (s : ℝ) ^ 2) (by fun_prop)
    ((((hD 4).sub ((hD 2).const_mul (6 * t))).add (integrable_const _)).sub
      (integrable_const _))
    (by
      rw [integral_sub _ (integrable_const _), integral_add _ (integrable_const _),
        integral_sub (hD 4) ((hD 2).const_mul _), integral_const_mul, hDm 4, hDm 2, hm4, hm2,
        hvr]
      · simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        ring
      · exact (hD 4).sub ((hD 2).const_mul _)
      · exact ((hD 4).sub ((hD 2).const_mul _)).add (integrable_const _))
  have hNt : Integrable (fun ω ↦ W t ω ^ 4 - 6 * t * W t ω ^ 2 + 3 * (t : ℝ) ^ 2) P :=
    ((hpow t 4).sub ((hpow t 2).const_mul _)).add (integrable_const _)
  have hNs : Integrable (fun ω ↦ W s ω ^ 4 - 6 * s * W s ω ^ 2 + 3 * (s : ℝ) ^ 2) P :=
    ((hpow s 4).sub ((hpow s 2).const_mul _)).add (integrable_const _)
  have hdiff : ∫ ω in A, (W t ω ^ 4 - 6 * t * W t ω ^ 2 + 3 * (t : ℝ) ^ 2) ∂P -
      ∫ ω in A, (W s ω ^ 4 - 6 * s * W s ω ^ 2 + 3 * (s : ℝ) ^ 2) ∂P = 0 := by
    rw [← integral_sub hNt.integrableOn hNs.integrableOn, ← integral_indicator hA']
    calc _ = ∫ ω, ((A.indicator (fun ω ↦ 4 * W s ω ^ 3 - 12 * t * W s ω) ω *
            (W t ω - W s ω) + A.indicator (fun ω ↦ 6 * W s ω ^ 2) ω *
              ((W t ω - W s ω) ^ 2 - v)) +
          (A.indicator (fun ω ↦ 4 * W s ω) ω * (W t ω - W s ω) ^ 3 +
            A.indicator (fun _ ↦ (1 : ℝ)) ω * ((W t ω - W s ω) ^ 4 -
              6 * t * (W t ω - W s ω) ^ 2 + 3 * (t : ℝ) ^ 2 - 3 * (s : ℝ) ^ 2))) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          by_cases hω : ω ∈ A
          · simp only [Set.indicator_of_mem hω, hvr]
            ring
          · simp [Set.indicator_of_notMem hω]
      _ = 0 := by
          rw [integral_add (i1.fun_add i2) (i3.fun_add i4), integral_add i1 i2, integral_add i3 i4,
            e1, e2, e3, e4]
          simp
  linarith

/-- The process `W_t⁴ - 6 t W_t² + 3 t²` of a filtered pre-Brownian motion is a martingale. -/
lemma martingale_quartic (hW : IsFilteredPreBrownianReal ℱ W P) :
    Martingale (fun t ω ↦ W t ω ^ 4 - 6 * t * W t ω ^ 2 + 3 * (t : ℝ) ^ 2) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hpow : ∀ (r : ℝ≥0) (k : ℕ), Integrable (fun ω ↦ W r ω ^ k) P := fun r k ↦
    (hW.toIsPreBrownianReal.memLp_pow_eval r k (p := 1) (by simp)).integrable le_rfl
  have hm : ∀ r : ℝ≥0,
      Measurable[ℱ r] fun ω ↦ W r ω ^ 4 - 6 * r * W r ω ^ 2 + 3 * (r : ℝ) ^ 2 := fun r ↦
    (((hW.adapted r).pow_const 4).sub (((hW.adapted r).pow_const 2).const_mul _)).add
      measurable_const
  have hint : ∀ r : ℝ≥0,
      Integrable (fun ω ↦ W r ω ^ 4 - 6 * r * W r ω ^ 2 + 3 * (r : ℝ) ^ 2) P := fun r ↦
    ((hpow r 4).sub ((hpow r 2).const_mul _)).add (integrable_const _)
  refine ⟨fun r ↦ (hm r).stronglyMeasurable, fun s t hst ↦ ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun A _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ (hW.setIntegral_quartic_eq hst hA).symm)
    (hm s).stronglyMeasurable.aestronglyMeasurable).symm

end TauCeti.Probability.IsFilteredPreBrownianReal
