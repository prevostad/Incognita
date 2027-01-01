/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.MeasureTheory.Integral.LintegralSq
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-! # Continuity of the relative entropy between exponential tilts

Let `μ` be a finite measure and `f_t ≥ 0` a family of functions, continuous in the parameter `t` at
almost every point. If `∫ e^{4 f_t} dμ` is bounded, then the relative entropy of `μ.tilted f_s` to
`μ.tilted f_t` is finite and continuous in `(s, t)`. No function dominates the family: the singular
points of `f_t` may move with `t`. Vitali's theorem replaces dominated convergence.

## Main statements

* `MeasureTheory.continuous_lintegral_of_lintegral_sq_le`: an integral with a parameter is
  continuous under a bound on the second moments.
* `InformationTheory.klDiv_tilted_tilted`: the relative entropy between two tilts.
* `InformationTheory.continuous_klDiv_tilted`. -/

@[expose] public section

open MeasureTheory Filter Real

open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω Θ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Vitali's theorem with a parameter.** On a finite measure, if `t ↦ G t x` is continuous at each
`t` for almost every `x`, and if `∫⁻ (G t)² ≤ C < ∞` for every `t`, then `t ↦ ∫⁻ G t` is
continuous. -/
lemma continuous_lintegral_of_lintegral_sq_le [IsFiniteMeasure μ] [TopologicalSpace Θ]
    [FirstCountableTopology Θ] {G : Θ → Ω → ℝ≥0∞} (hG : ∀ t, Measurable (G t))
    (hc : ∀ t, ∀ᵐ x ∂μ, ContinuousAt (fun s ↦ G s x) t) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hsq : ∀ t, ∫⁻ x, G t x ^ 2 ∂μ ≤ C) : Continuous fun t ↦ ∫⁻ x, G t x ∂μ := by
  refine continuous_iff_seqContinuous.2 fun u t hu ↦ ?_
  set N := toMeasurable μ {x | ¬ ContinuousAt (fun s ↦ G s x) t} with hN
  have hNm : MeasurableSet Nᶜ := (measurableSet_toMeasurable _ _).compl
  have hN0 : ∀ᵐ x ∂μ, x ∈ Nᶜ := by
    have h : μ N = 0 := (measure_toMeasurable _).trans (ae_iff.1 (hc t))
    exact measure_eq_zero_iff_ae_notMem.1 h
  have hind (s : Θ) : ∫⁻ x, Nᶜ.indicator (G s) x ∂μ = ∫⁻ x, G s x ∂μ := by
    rw [lintegral_indicator hNm, Measure.restrict_eq_self_of_ae_mem hN0]
  have h := tendsto_lintegral_of_lintegral_sq_le (μ := μ) (g := fun n ↦ Nᶜ.indicator (G (u n)))
    (f := Nᶜ.indicator (G t)) (fun n ↦ (hG _).indicator hNm) (fun x ↦ ?_) hC fun n ↦ ?_
  · simpa only [hind, Function.comp_def] using h
  · by_cases hx : x ∈ Nᶜ
    · simp only [Set.indicator_of_mem hx]
      have hx' : ContinuousAt (fun s ↦ G s x) t := by
        by_contra hcon
        exact hx (subset_toMeasurable _ _ hcon)
      exact hx'.tendsto.comp hu
    · simp [Set.indicator_of_notMem hx]
  · refine (lintegral_mono fun x ↦ ?_).trans (hsq (u n))
    gcongr
    exact Set.indicator_le_self _ _ x

end MeasureTheory

namespace InformationTheory

variable {Ω Θ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The relative entropy between two exponential tilts** of the same measure. -/
lemma klDiv_tilted_tilted [IsFiniteMeasure μ] [NeZero μ] {f g : Ω → ℝ}
    (hf : Integrable (fun x ↦ exp (f x)) μ) (hg : Integrable (fun x ↦ exp (g x)) μ)
    (hff : Integrable (fun x ↦ exp (f x) * f x) μ) (hfg : Integrable (fun x ↦ exp (f x) * g x) μ) :
    klDiv (μ.tilted f) (μ.tilted g) ≠ ∞ ∧
      klDiv (μ.tilted f) (μ.tilted g) = ENNReal.ofReal
        ((∫ x, exp (f x) * f x ∂μ - ∫ x, exp (f x) * g x ∂μ) / ∫ x, exp (f x) ∂μ -
          log (∫ x, exp (f x) ∂μ) + log (∫ x, exp (g x) ∂μ)) := by
  have hPf := isProbabilityMeasure_tilted hf
  have hPg := isProbabilityMeasure_tilted hg
  have hac : μ ≪ μ.tilted g := absolutelyContinuous_tilted hg
  have hfm : AEMeasurable f μ := aemeasurable_of_aemeasurable_exp hf.1.aemeasurable
  have hllr : llr (μ.tilted f) (μ.tilted g) =ᵐ[μ.tilted f]
      fun x ↦ f x - g x + (log (∫ x, exp (g x) ∂μ) - log (∫ x, exp (f x) ∂μ)) := by
    refine (tilted_absolutelyContinuous μ f).ae_eq ?_
    filter_upwards [llr_tilted_left hac hf (hfm.mono_ac (tilted_absolutelyContinuous μ g)),
      llr_tilted_right (Measure.AbsolutelyContinuous.refl μ) hg, llr_self μ] with x h1 h2 h3
    rw [h1, h2, h3, Pi.zero_apply]
    ring
  have hif : Integrable f (μ.tilted f) := (integrable_tilted_iff hf f).2 hff
  have hig : Integrable g (μ.tilted f) := (integrable_tilted_iff hf g).2 hfg
  have hint : Integrable (llr (μ.tilted f) (μ.tilted g)) (μ.tilted f) :=
    (integrable_congr hllr).2 ((hif.sub hig).add (integrable_const _))
  have hacc := (tilted_absolutelyContinuous μ f).trans hac
  refine ⟨klDiv_ne_top hacc hint, ?_⟩
  have hE (h : Ω → ℝ) : ∫ x, h x ∂(μ.tilted f) = (∫ x, exp (f x) * h x ∂μ) / ∫ x, exp (f x) ∂μ := by
    rw [integral_tilted, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [smul_eq_mul]; ring)
  rw [klDiv_of_ac_of_integrable hacc hint, integral_congr_ae hllr,
    integral_add (f := fun x ↦ f x - g x) (hif.sub hig) (integrable_const _),
    integral_sub hif hig, hE, hE]
  congr 1
  simp only [probReal_univ, integral_const, smul_eq_mul]
  ring

/-- **Continuity of the relative entropy between exponential tilts.** Let `f_t ≥ 0` be continuous in
`t` at almost every point, and let `∫ e^{4 f_t} dμ ≤ C < ∞` for every `t`. Then `e^{f_t}` is
integrable, and the relative entropy of `μ.tilted f_s` to `μ.tilted f_t` is finite and continuous in
`(s, t)`. -/
lemma continuous_klDiv_tilted [IsFiniteMeasure μ] [NeZero μ] [TopologicalSpace Θ]
    [FirstCountableTopology Θ] {f : Θ → Ω → ℝ} (hf : ∀ t, Measurable (f t))
    (hf0 : ∀ t, ∀ᵐ x ∂μ, 0 ≤ f t x) (hc : ∀ t, ∀ᵐ x ∂μ, ContinuousAt (fun s ↦ f s x) t)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hexp : ∀ t, ∫⁻ x, ENNReal.ofReal (exp (4 * f t x)) ∂μ ≤ C) :
    (∀ t, Integrable (fun x ↦ exp (f t x)) μ) ∧
      (∀ s t, klDiv (μ.tilted (f s)) (μ.tilted (f t)) ≠ ∞) ∧
      Continuous fun p : Θ × Θ ↦ klDiv (μ.tilted (f p.1)) (μ.tilted (f p.2)) := by
  have h4 (y : ℝ) : exp (4 * y) = (exp y ^ 2) ^ 2 := by
    rw [← pow_mul, ← exp_natCast_mul]
    norm_num
  -- the second moments of `e^{f_s}` and of `e^{f_s} f_t`
  have hsq1 (t : Θ) : ∫⁻ x, ENNReal.ofReal (exp (f t x)) ^ 2 ∂μ ≤ μ Set.univ + C := by
    refine (lintegral_mono (g := fun x ↦ 1 + ENNReal.ofReal (exp (4 * f t x))) fun x ↦ ?_).trans ?_
    · simp only
      rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (exp_pos _).le, h4]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (exp (f t x) ^ 2 - 1)])
    · rw [lintegral_add_left measurable_const, lintegral_one]
      gcongr
      exact hexp t
  have hsq2 (p : Θ × Θ) :
      ∫⁻ x, ENNReal.ofReal (exp (f p.1 x) * f p.2 x) ^ 2 ∂μ ≤ C + C := by
    refine (lintegral_mono (g := fun x ↦ ENNReal.ofReal (exp (4 * f p.1 x)) +
      ENNReal.ofReal (exp (4 * f p.2 x))) fun x ↦ ?_).trans ?_
    · have h1 : exp (f p.1 x) * f p.2 x ≤ exp (f p.1 x) * exp (f p.2 x) := by
        gcongr
        linarith [add_one_le_exp (f p.2 x)]
      refine (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal h1) 2).trans ?_
      simp only
      rw [← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, h4, h4, mul_pow]
      exact ENNReal.ofReal_le_ofReal (by
        nlinarith [sq_nonneg (exp (f p.1 x) ^ 2 - exp (f p.2 x) ^ 2),
          sq_nonneg (exp (f p.1 x) ^ 2), sq_nonneg (exp (f p.2 x) ^ 2)])
    · rw [lintegral_add_left ((hf p.1).const_mul 4).exp.ennreal_ofReal]
      exact add_le_add (hexp _) (hexp _)
  have hm1 (t : Θ) : Measurable fun x ↦ exp (f t x) := (hf t).exp
  have hm2 (p : Θ × Θ) : Measurable fun x ↦ exp (f p.1 x) * f p.2 x := (hm1 p.1).mul (hf p.2)
  have hC1 : μ Set.univ + C ≠ ∞ := by finiteness
  have hC2 : C + C ≠ ∞ := by finiteness
  -- a second moment bounds the integral
  have hfin {g : Ω → ℝ≥0∞} (hg : ∫⁻ x, g x ^ 2 ∂μ ≠ ∞) : ∫⁻ x, g x ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := μ Set.univ + ∫⁻ x, g x ^ 2 ∂μ) (by finiteness) ?_
    rw [← lintegral_one, ← lintegral_add_left measurable_const]
    refine lintegral_mono fun x ↦ ?_
    rcases le_total (g x) 1 with h | h
    · exact h.trans le_self_add
    · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
  have hn1 (t : Θ) : 0 ≤ᵐ[μ] fun x ↦ exp (f t x) := ae_of_all _ fun x ↦ (exp_pos _).le
  have hn2 (p : Θ × Θ) : 0 ≤ᵐ[μ] fun x ↦ exp (f p.1 x) * f p.2 x := by
    filter_upwards [hf0 p.2] with x hx using mul_nonneg (exp_pos _).le hx
  have hi1 (t : Θ) : Integrable (fun x ↦ exp (f t x)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hm1 t).aestronglyMeasurable (hn1 t)).1
      (hfin (ne_top_of_le_ne_top hC1 (hsq1 t)))
  have hi2 (p : Θ × Θ) : Integrable (fun x ↦ exp (f p.1 x) * f p.2 x) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hm2 p).aestronglyMeasurable (hn2 p)).1
      (hfin (ne_top_of_le_ne_top hC2 (hsq2 p)))
  -- the two integrals are continuous
  have hZ : Continuous fun t ↦ ∫ x, exp (f t x) ∂μ := by
    have h := continuous_lintegral_of_lintegral_sq_le (μ := μ)
      (G := fun t x ↦ ENNReal.ofReal (exp (f t x))) (fun t ↦ (hm1 t).ennreal_ofReal)
      (fun t ↦ (hc t).mono fun x hx ↦
        ENNReal.continuous_ofReal.continuousAt.comp (continuous_exp.continuousAt.comp hx)) hC1 hsq1
    simp_rw [integral_eq_lintegral_of_nonneg_ae (hn1 _) (hm1 _).aestronglyMeasurable]
    exact ENNReal.continuousOn_toReal.comp_continuous h
      fun t ↦ hfin (ne_top_of_le_ne_top hC1 (hsq1 t))
  have hN : Continuous fun p : Θ × Θ ↦ ∫ x, exp (f p.1 x) * f p.2 x ∂μ := by
    have h := continuous_lintegral_of_lintegral_sq_le (μ := μ)
      (G := fun (p : Θ × Θ) x ↦ ENNReal.ofReal (exp (f p.1 x) * f p.2 x))
      (fun p ↦ (hm2 p).ennreal_ofReal) (fun p ↦ ?_) hC2 hsq2
    · simp_rw [integral_eq_lintegral_of_nonneg_ae (hn2 _) (hm2 _).aestronglyMeasurable]
      exact ENNReal.continuousOn_toReal.comp_continuous h
        fun p ↦ hfin (ne_top_of_le_ne_top hC2 (hsq2 p))
    · filter_upwards [hc p.1, hc p.2] with x h1 h2
      have h1' : ContinuousAt (fun q : Θ × Θ ↦ f q.1 x) p := h1.comp continuousAt_fst
      have h2' : ContinuousAt (fun q : Θ × Θ ↦ f q.2 x) p := h2.comp continuousAt_snd
      exact ENNReal.continuous_ofReal.continuousAt.comp
        ((continuous_exp.continuousAt.comp h1').mul h2')
  have hZ0 (t : Θ) : ∫ x, exp (f t x) ∂μ ≠ 0 := (integral_exp_pos (hi1 t)).ne'
  have hkl (s t : Θ) := klDiv_tilted_tilted (hi1 s) (hi1 t) (hi2 (s, s)) (hi2 (s, t))
  refine ⟨hi1, fun s t ↦ (hkl s t).1, ?_⟩
  simp_rw [(hkl _ _).2]
  have hZ1 := hZ.comp (continuous_fst (X := Θ) (Y := Θ))
  have hZ2 := hZ.comp (continuous_snd (X := Θ) (Y := Θ))
  have hN1 := hN.comp ((continuous_fst (X := Θ) (Y := Θ)).prodMk continuous_fst)
  exact ENNReal.continuous_ofReal.comp ((((hN1.sub hN).div hZ1 fun p ↦ hZ0 p.1).sub
    (hZ1.log fun p ↦ hZ0 p.1)).add (hZ2.log fun p ↦ hZ0 p.2))

end InformationTheory
