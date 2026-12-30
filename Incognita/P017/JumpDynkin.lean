/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.SpiderLaw
public import TauCeti.Probability.Distributions.Gaussian.Moments

/-! # Dynkin's formula for a second derivative with a jump

For a linear combination `M = ∑_l c_l χ_l` of the rewards of a limit policy:

* `integral_dynkin_of_tendsto`: the formula of `Incognita.P017.integral_dynkin`, for a second
  derivative that is a bounded limit of Lipschitz functions;
* `integral_one_sub_cos_pos_part`: the case of `1 - cos(u M⁺)`.

With them, two lemmas that identify a law: `eq_exp_of_eq_one_add_mul_integral` (a linear equation)
and `integral_eq_sqrt_of_integral_cos` (the mean of `|𝒩(0, v)|` from its cosine transform).

These are steps of the proof of [INC-P017, Lemma `lem:spider`(iv)], in
`Incognita.P017.SpiderPayoff`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Dynkin

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Measure (Omega α)}

/-- **Dynkin's formula for a limit of Lipschitz functions**: `integral_dynkin` between `0` and `r`,
for a function `g` that is the pointwise limit of uniformly bounded Lipschitz functions, for example
a function with a jump. -/
lemma integral_dynkin_of_tendsto [Nontrivial α] (hR : IsLimitPolicy α R) (c : α → ℝ)
    {g : ℝ → ℝ} {gs : ℕ → ℝ → ℝ} {C : ℝ} {K : ℕ → ℝ} (hb : ∀ n x, |gs n x| ≤ C)
    (hL : ∀ n x y, |gs n x - gs n y| ≤ K n * |x - y|)
    (hlim : ∀ x, Tendsto (fun n ↦ gs n x) atTop (𝓝 (g x))) (r : I) :
    Integrable (fun p : Omega α ↦ ∑ l, c l ^ 2 *
        ∫ s in Set.Ioc 0 r, g (∑ k, c k * p.1 s k) ∂clockMeasure p.2 l) R ∧
      ∫ p, (∫ t in (0 : ℝ)..(∑ l, c l * p.1 r l), (∑ l, c l * p.1 r l - t) * g t) ∂R =
        (∫ p, ∑ l, c l ^ 2 *
          ∫ s in Set.Ioc 0 r, g (∑ k, c k * p.1 s k) ∂clockMeasure p.2 l ∂R) / 2 := by
  have := hR.isProbabilityMeasure
  let M : I → Omega α → ℝ := fun s p ↦ ∑ l, c l * p.1 s l
  have hgc : ∀ n, Continuous (gs n) := fun n ↦ (LipschitzWith.of_dist_le' (hL n)).continuous
  let Φ : ℕ → ℝ → ℝ := fun n x ↦ ∫ t in (0 : ℝ)..x, (x - t) * gs n t
  have hD := fun n ↦ integral_dynkin hR c (M := M) (fun _ _ ↦ rfl) (K := max C (K n))
    (fun x ↦ (hb n x).trans (le_max_left _ _))
    (fun x y ↦ (hL n x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
    (Φ := Φ n) (fun _ ↦ rfl) (unitInterval.nonneg' (t := r))
  have hΦ : ∀ x, Tendsto (fun n ↦ Φ n x) atTop (𝓝 (∫ t in (0 : ℝ)..x, (x - t) * g t)) := fun x ↦
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t ↦ |x - t| * C)
      (Eventually.of_forall fun n ↦ (by have := hgc n; fun_prop :
        Continuous fun t ↦ (x - t) * gs n t).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun t _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb n t) (norm_nonneg _))
      ((by fun_prop : Continuous fun t ↦ |x - t| * C).intervalIntegrable _ _)
      (ae_of_all _ fun t _ ↦ (hlim t).const_mul _)
  set F : ℕ → Omega α → ℝ := fun n p ↦
    ∑ l, c l ^ 2 * ∫ s in Set.Ioc 0 r, gs n (M s p - M 0 p) ∂clockMeasure p.2 l
  have hF : ∀ᵐ p ∂R, Tendsto (fun n ↦ F n p) atTop (𝓝 (∑ l, c l ^ 2 *
      ∫ s in Set.Ioc 0 r, g (∑ k, c k * p.1 s k) ∂clockMeasure p.2 l)) ∧
        ∀ n, ‖F n p‖ ≤ ∑ l, c l ^ 2 * C := by
    filter_upwards [hR.ae_mem] with p hp
    have hfin : ∀ l, IsFiniteMeasure (clockMeasure p.2 l) := fun l ↦
      ⟨by rw [clockMeasure_univ hp.2]; exact ENNReal.ofReal_lt_top⟩
    have h0 : M 0 p = 0 := by simp [M, hp.1]
    have hc : ∀ n, Continuous fun s ↦ gs n (M s p) := fun n ↦
      (hgc n).comp (by simp only [M]; fun_prop)
    simp only [F, h0, sub_zero]
    refine ⟨tendsto_finsetSum _ fun l _ ↦ Tendsto.const_mul _ <|
      tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun n ↦ (hc n).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ ae_of_all _ fun s ↦ hb n _) (ae_of_all _ fun s ↦ hlim _),
      fun n ↦ norm_sum_le_of_le _ fun l _ ↦ ?_⟩
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((norm_setIntegral_le_of_norm_le_const (C := C)
      (measure_lt_top _ _) fun s _ ↦ hb n _).trans (mul_le_of_le_one_right
        ((abs_nonneg _).trans (hb 0 0)) ?_)) (sq_nonneg _)
    rw [measureReal_def, clockMeasure_Ioc (hp.2.1 l), hp.2.2.1, Pi.zero_apply, sub_zero,
      ENNReal.toReal_ofReal (mem_Icc_of_mem_allocations α hp.2 r l).1]
    exact (mem_Icc_of_mem_allocations α hp.2 r l).2
  have hFlim := tendsto_integral_of_dominated_convergence _
    (fun n ↦ (hD n).1.aestronglyMeasurable) (integrable_const (μ := R) (∑ l, c l ^ 2 * C))
    (fun n ↦ hF.mono fun p h ↦ h.2 n) (hF.mono fun p h ↦ h.1)
  refine ⟨(integrable_const (μ := R) (∑ l, c l ^ 2 * C)).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hD n).1.aestronglyMeasurable)
      (hF.mono fun p h ↦ h.1))
    (hF.mono fun p h ↦ le_of_tendsto' h.1.norm h.2), ?_⟩
  have hM2 : ∀ s, MemLp (M s) 2 R := memLp_linear hR c
  have hΦlim := tendsto_integral_of_dominated_convergence (fun p ↦ C * (M r p - M 0 p) ^ 2)
    (fun n ↦ (hD n).2.1.aestronglyMeasurable) (((hM2 r).sub (hM2 0)).integrable_sq.const_mul C)
    (fun n ↦ ae_of_all _ fun p ↦ abs_integral_sub_mul_le (hb n) _)
    (ae_of_all _ fun p ↦ hΦ (M r p - M 0 p))
  have h := tendsto_nhds_unique hΦlim
    ((hFlim.div_const 2).congr fun n ↦ (hD n).2.2.symm)
  rw [← h]
  refine integral_congr_ae (hR.ae_mem.mono fun p hp ↦ ?_)
  simp only [M, hp.1, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]

/-- Dynkin's formula for `Φ(x) = 1 - cos(u x⁺)`: its second derivative `u² cos(u x)`, `x > 0`, has a
jump at `0`. -/
lemma integral_one_sub_cos_pos_part [Nontrivial α] (hR : IsLimitPolicy α R) (c : α → ℝ) (u : ℝ)
    (r : I) :
    Integrable (fun p : Omega α ↦ ∑ l, c l ^ 2 * ∫ s in Set.Ioc 0 r,
        (if 0 < ∑ k, c k * p.1 s k then u ^ 2 * Real.cos (u * ∑ k, c k * p.1 s k) else 0)
          ∂clockMeasure p.2 l) R ∧
      ∫ p, (1 - Real.cos (u * max (∑ l, c l * p.1 r l) 0)) ∂R =
        (∫ p, ∑ l, c l ^ 2 * ∫ s in Set.Ioc 0 r,
          (if 0 < ∑ k, c k * p.1 s k then u ^ 2 * Real.cos (u * ∑ k, c k * p.1 s k) else 0)
            ∂clockMeasure p.2 l ∂R) / 2 := by
  let g : ℝ → ℝ := fun x ↦ if 0 < x then u ^ 2 * Real.cos (u * x) else 0
  let e : ℕ → ℝ → ℝ := fun n x ↦ max 0 (min 1 (n * x))
  have he : ∀ n x, |e n x| ≤ 1 := fun n x ↦ by
    rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)
  have heL : ∀ n x y, |e n x - e n y| ≤ n * |x - y| := fun n x y ↦ by
    simp only [e]
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← mul_sub, abs_mul, Nat.abs_cast]
  have hcos : ∀ x, |u ^ 2 * Real.cos (u * x)| ≤ u ^ 2 := fun x ↦ by
    rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
    exact mul_le_of_le_one_right (sq_nonneg u) (Real.abs_cos_le_one _)
  have h := integral_dynkin_of_tendsto hR c (g := g)
    (gs := fun n x ↦ u ^ 2 * Real.cos (u * x) * e n x) (C := u ^ 2)
    (K := fun n ↦ u ^ 2 * |u| + u ^ 2 * n) (fun n x ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (he n x)).trans (hcos x)) (fun n x y ↦ by
      rw [show u ^ 2 * Real.cos (u * x) * e n x - u ^ 2 * Real.cos (u * y) * e n y =
        u ^ 2 * (Real.cos (u * x) - Real.cos (u * y)) * e n x +
          u ^ 2 * Real.cos (u * y) * (e n x - e n y) by ring, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (he n x)).trans ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg u), mul_assoc, ← abs_mul, mul_sub]
        exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (sq_nonneg u)
      · rw [abs_mul, mul_assoc]
        exact mul_le_mul (hcos y) (heL n x y) (abs_nonneg _) (sq_nonneg u)) (fun x ↦ by
      by_cases hx : 0 < x
      · obtain ⟨n₀, hn₀⟩ := exists_nat_ge (1 / x)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n₀] with n hn
        have h1 : 1 ≤ n * x := (div_le_iff₀ hx).1 (hn₀.trans (by exact_mod_cast hn))
        simp [g, e, hx, min_eq_left h1]
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have h1 : (n : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (not_lt.1 hx)
        simp [g, e, hx, min_eq_right (h1.trans zero_le_one), max_eq_left h1]) r
  refine ⟨h.1, (integral_congr_ae (ae_of_all _ fun p ↦ ?_)).trans h.2⟩
  generalize ∑ l, c l * p.1 r l = x
  rcases le_total x 0 with hx | hx
  · rw [intervalIntegral.integral_zero_ae (ae_of_all _ fun y hy ↦ ?_)]
    · simp [hx]
    · rw [Set.uIoc_of_ge hx] at hy; simp [g, not_lt.2 hy.2]
  · rw [intervalIntegral.integral_congr_ae (g := fun y ↦ (x - y) * (u ^ 2 * Real.cos (u * y)))
      (ae_of_all _ fun y hy ↦ by rw [Set.uIoc_of_le hx] at hy; simp [g, hy.1]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ (x - y) * (u * Real.sin (u * y)) - Real.cos (u * y)) (fun y _ ↦ ?_)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    · simp [hx]; ring
    · have h1 := (hasDerivAt_id' y).const_mul u
      refine ((((hasDerivAt_id' y).const_sub x).mul (h1.sin.const_mul u)).sub h1.cos).congr_deriv ?_
      ring

end Dynkin

/-- The equation `D(r) = 1 + c ∫_0^r D(s) ds` has only the solution `e^{c r}`. -/
lemma eq_exp_of_eq_one_add_mul_integral {D : I → ℝ} (hD : Continuous D) {c : ℝ}
    (h : ∀ r, D r = 1 + c * ∫ s in Set.Ioc 0 r, D s) (r : I) : D r = Real.exp (c * r) := by
  have he : Continuous fun s : I ↦ Real.exp (c * s) := by fun_prop
  have hi : ∀ {f : I → ℝ} (r : I), Continuous f → IntegrableOn f (Set.Ioc 0 r) := fun r hf ↦
    (hf.integrableOn_Icc (a := 0) (b := r)).mono_set Set.Ioc_subset_Icc_self
  refine sub_eq_zero.1 (eq_zero_of_eq_mul_integral (hD.sub he) (c := c) (fun r ↦ ?_) r)
  simp only [Pi.sub_apply]
  rw [integral_sub (hi r hD) (hi r he), setIntegral_Ioc_unitInterval fun x ↦ Real.exp (c * x),
    mul_sub, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ Real.exp (c * x)) (fun x _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id' x).const_mul c).exp)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), h r]
  simp
  ring

/-- A nonnegative variable `X` with `E cos(t X) = e^{-v t² / 2}` for all `t` is the absolute value
of a Gaussian variable of variance `v`; its mean is `√(2 v / π)`. -/
lemma integral_eq_sqrt_of_integral_cos {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hX0 : ∀ p, 0 ≤ X p)
    (hXi : Integrable X P) {v : ℝ≥0}
    (h : ∀ t, ∫ p, Real.cos (t * X p) ∂P = Real.exp (-(v * t ^ 2 / 2))) :
    ∫ p, X p ∂P = √(2 * v / Real.pi) := by
  have hX' : Measurable fun p ↦ -X p := hX.neg
  have hν : P.map X + P.map (fun p ↦ -X p) = (2 : ℝ≥0) • gaussianReal 0 v := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hi : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I)) μ := fun μ _ ↦
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    have hi' : ∀ {Y : Ω → ℝ}, Measurable Y →
        Integrable (fun p ↦ Complex.exp (t * Y p * Complex.I)) P := fun hY ↦
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun p ↦ by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    have h2 : charFun ((2 : ℝ≥0) • gaussianReal 0 v) t = 2 * charFun (gaussianReal 0 v) t := by
      rw [charFun_apply_real, charFun_apply_real, integral_smul_nnreal_measure]
      simp [NNReal.smul_def]
    rw [h2, charFun_gaussianReal, charFun_apply_real,
      integral_add_measure (hi _) (hi _), integral_map hX.aemeasurable (by fun_prop),
      integral_map hX'.aemeasurable (by fun_prop), ← integral_add (hi' hX) (hi' hX')]
    rw [integral_congr_ae (g := fun p ↦ ((2 * Real.cos (t * X p) : ℝ) : ℂ)) (ae_of_all _ fun p ↦ by
      push_cast
      rw [Complex.exp_mul_I, Complex.exp_mul_I, mul_neg, Complex.cos_neg, Complex.sin_neg]
      ring), integral_complex_ofReal, integral_const_mul, h]
    push_cast
    congr 2
    ring
  have hi : ∀ {Y : Ω → ℝ}, Measurable Y → Integrable Y P →
      Integrable (fun x : ℝ ↦ |x|) (P.map Y) := fun hY hYi ↦
    (integrable_map_measure (by fun_prop) hY.aemeasurable).2 hYi.abs
  have h1 := congrArg (fun μ ↦ ∫ x, |x| ∂μ) hν
  simp only [integral_add_measure (hi hX hXi) (hi hX' hXi.neg),
    integral_smul_nnreal_measure, TauCeti.Probability.integral_abs_gaussianReal] at h1
  rw [integral_map hX.aemeasurable (by fun_prop), integral_map hX'.aemeasurable (by fun_prop)]
    at h1
  simp only [abs_neg, abs_of_nonneg (hX0 _), NNReal.smul_def, smul_eq_mul, NNReal.coe_ofNat] at h1
  linarith

end Incognita.P017
