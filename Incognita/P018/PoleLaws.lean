/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.TiltedContinuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # P018, `prop:literal`: source laws whose density has a moving pole

For `t ∈ [0, 1] ∪ {2}`, let `ν_t` be the law on `[0, 1]` of density proportional to
`|x - t|^{-1/8}`. For `t ∈ [0, 1]` the density has a pole at `t`, so the density of `ν_2` with
respect to `ν_t` has a continuous version, which is `0` at `t`. The divergences between these laws
are nevertheless continuous.

The paper takes the uniform law under `θ` and the densities `1/2 + 1 / (2 A_u |x - u|^{1/2})` under
`ϑ_u`. One formula for all the laws makes them exponential tilts of the uniform law, and the
exponent `1/8` gives second moments to all the integrands.

## Main statements

* `exists_lintegral_pole_le`: the integrals of `|x - t|^{-1/2}` are bounded.
* `exists_pole_laws`: the laws `ν_t` and their properties. -/

@[expose] public section

open MeasureTheory InformationTheory Filter

open scoped ENNReal Topology

namespace Incognita.P018

/-- The integrals over `[0, 1]` of `(|x - t| / 2)^{-1/2}`, for `t ∈ [0, 2]`, have a common bound. -/
lemma exists_lintegral_pole_le : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 2,
    ∫⁻ x in Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (4 * (-(1 / 8) * Real.log (|x - t| / 2)))) ≤ C := by
  let h : ℝ → ℝ := fun y ↦ Real.exp (4 * (-(1 / 8) * Real.log (|y| / 2)))
  have hm : Measurable h := by fun_prop
  refine ⟨∫⁻ y in Set.Icc (-2 : ℝ) 1, ENNReal.ofReal (h y), ?_, fun t ht ↦ ?_⟩
  · have hloc : LocallyIntegrable h := by
      refine locallyIntegrable_of_norm_le_rpow (C := Real.exp (1 / 2 * Real.log 2)) (α := 1 / 2)
        (by simp) (by norm_num) ?_ hm.aestronglyMeasurable
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with y hy
      have hy' : 0 < |y| := abs_pos.2 hy
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, Real.rpow_def_of_pos hy',
        ← Real.exp_add, Real.exp_le_exp, Real.log_div hy'.ne' two_ne_zero]
      linarith
    exact (hloc.integrableOn_isCompact isCompact_Icc).lintegral_lt_top.ne
  · rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_sub_right_eq_self ((Set.Icc (-2 : ℝ) 1).indicator fun y ↦ ENNReal.ofReal (h y)) t]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem (by constructor <;> linarith [hx.1, hx.2, ht.1, ht.2])]
    · rw [Set.indicator_of_notMem hx]
      exact zero_le

/-- [INC-P018, proof of Proposition `prop:literal`, Steps 1 and 2] **The source laws.** They are
laws on `[0, 1]`, with finite and continuous divergences. The density of `ν_2` with respect to `ν_t`
has a version continuous on `[0, 1]`, and every such version is `0` at `t` if `t ∈ [0, 1]`. -/
lemma exists_pole_laws {S : Set ℝ} (hS : S = Set.Icc 0 1 ∪ {2}) {θ : S} (hθ : (θ : ℝ) = 2) :
    ∃ ν : S → Measure ℝ, (∀ t, IsProbabilityMeasure (ν t)) ∧
      (∀ t, ∀ᵐ x ∂(ν t), x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ s t, klDiv (ν s) (ν t) ≠ ∞) ∧
      (Continuous fun p : S × S ↦ klDiv (ν p.1) (ν p.2)) ∧
      (∀ t, ∃ q : ℝ → ℝ≥0∞, ContinuousOn q (Set.Icc 0 1) ∧ q =ᵐ[ν t] (ν θ).rnDeriv (ν t)) ∧
      ∀ t : S, (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 → ∀ q : ℝ → ℝ≥0∞, ContinuousOn q (Set.Icc 0 1) →
        q =ᵐ[ν t] (ν θ).rnDeriv (ν t) → q t = 0 := by
  have hS2 (t : S) : (t : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
    rcases hS.subset t.property with h | h
    · exact ⟨h.1, h.2.trans one_le_two⟩
    · rw [Set.mem_singleton_iff.1 h]
      norm_num
  obtain ⟨C, hC, hCle⟩ := exists_lintegral_pole_le
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  have hμ : NeZero μ := ⟨by simp [μ, Measure.restrict_eq_zero]⟩
  have hμI : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  let f : S → ℝ → ℝ := fun t x ↦ -(1 / 8) * Real.log (|x - t| / 2)
  have hf (t : S) : Measurable (f t) := by fun_prop
  have hne (t : S) : ∀ᵐ x : ℝ ∂μ, x ≠ t := ae_restrict_of_ae (Measure.ae_ne volume (t : ℝ))
  have hf0 (t : S) : ∀ᵐ x ∂μ, 0 ≤ f t x := by
    filter_upwards [hμI] with x hx
    have h1 : |x - t| / 2 ≤ 1 := by
      have : |x - t| ≤ 2 := abs_le.2 ⟨by linarith [hx.1, (hS2 t).2], by linarith [hx.2, (hS2 t).1]⟩
      linarith
    have := Real.log_nonpos (by positivity) h1
    simp only [f]
    linarith
  have hfc (t : S) : ∀ᵐ x ∂μ, ContinuousAt (fun s ↦ f s x) t := by
    filter_upwards [hne t] with x hx
    have h : |x - t| / 2 ≠ 0 := by
      have := sub_ne_zero.2 hx
      positivity
    exact continuousAt_const.mul (ContinuousAt.log (by fun_prop) h)
  obtain ⟨hint, hfin, hcont⟩ := continuous_klDiv_tilted (μ := μ) hf hf0 hfc hC
    fun t ↦ hCle t (hS2 t)
  have hP (t : S) := isProbabilityMeasure_tilted (hint t)
  have hac (t : S) : μ ≪ μ.tilted (f t) := absolutelyContinuous_tilted (hint t)
  have hZ (t : S) : 0 < ∫ x, Real.exp (f t x) ∂μ := integral_exp_pos (hint t)
  -- the continuous version
  let q₀ : S → ℝ → ℝ≥0∞ := fun t x ↦ ENNReal.ofReal
    (Real.exp (f θ x) / (∫ x, Real.exp (f θ x) ∂μ) *
      ((|x - t| / 2) ^ (1 / 8 : ℝ) * ∫ x, Real.exp (f t x) ∂μ))
  have hq₀c (t : S) : ContinuousOn (q₀ t) (Set.Icc 0 1) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    have h1 : ContinuousOn (f θ) (Set.Icc 0 1) := by
      refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun x hx ↦ ?_)
      have : x - θ ≠ 0 := by rw [hθ]; linarith [hx.2]
      positivity
    refine (h1.rexp.div_const _).mul (ContinuousOn.mul_const ?_ _)
    exact ContinuousOn.rpow_const (by fun_prop) fun x _ ↦ .inr (by norm_num)
  have hq₀ (t : S) : q₀ t =ᵐ[μ] (μ.tilted (f θ)).rnDeriv (μ.tilted (f t)) := by
    filter_upwards [(hac t).ae_le (rnDeriv_tilted_left μ (f := f θ) (ν := μ.tilted (f t))
      (hf θ).aemeasurable), rnDeriv_tilted_right μ μ (hint t), Measure.rnDeriv_self μ, hne t]
      with x h1 h2 h3 h4
    have h5 : 0 < |x - t| / 2 := by
      have := sub_ne_zero.2 h4
      positivity
    rw [h1, h2, h3, mul_one, ← ENNReal.ofReal_mul (by positivity)]
    simp only [q₀]
    rw [Real.rpow_def_of_pos h5]
    congr 4
    simp only [f]
    ring
  refine ⟨fun t ↦ μ.tilted (f t), hP, fun t ↦ (tilted_absolutelyContinuous μ _).ae_le hμI, hfin,
    hcont, fun t ↦ ⟨q₀ t, hq₀c t, (tilted_absolutelyContinuous μ _).ae_eq (hq₀ t)⟩,
    fun t ht q hq hqe ↦ ?_⟩
  have h := Measure.eqOn_Icc_of_ae_eq (μ := volume) zero_ne_one
    (((hac t).ae_eq hqe).trans (hq₀ t).symm) hq (hq₀c t) ht
  rw [h]
  simp [q₀]

end Incognita.P018
