/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Probability.Moments.Variance

/-! # P001: truncation of a reward with a finite third moment

* `exists_truncated_pair`: a centred law `ν` with third absolute moment at most `C` is the law of
  the second coordinate of a pair `(z, x)` with `z` centred, `|z| ≤ 3q`, `Var z ≥ 1/q²`,
  `|Var z - Var x| ≤ (2C + 1)/q` and `Var (x - z) ≤ (C + 1)/q`.

It lets Skorokhod's embedding, which needs a positive variance and a fourth moment, serve in the
proof of `thm:u-transfer`(ii) [INC-P001, Step 2] for rewards with finite third moments, whose
variances may be `0` (`Incognita/P001/RewardMarks.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace Incognita.P001

/-- **Truncation and noise.** Let `ν` be a centred law on `ℝ` with a finite variance and
`E|X|³ ≤ C`, and `q ≥ 1`. Then `ν` is the law of the second coordinate of a pair `(z, x)`, where `z`
is centred, `|z| ≤ 3q`, `Var z ≥ 1/q²`, `|Var z - Var x| ≤ (2C + 1)/q`, and `x - z` is centred with
`Var (x - z) ≤ (C + 1)/q`: `z = x 1{|x| ≤ q} - E[X 1{|X| ≤ q}] ± 1/q`, with a fair sign
independent of `x`. -/
lemma exists_truncated_pair {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (hm : ∫ x, x ∂ν = 0) {C : ℝ} (hC : 0 ≤ C)
    (h3 : ∫⁻ x, ENNReal.ofReal (|x| ^ 3) ∂ν ≤ ENNReal.ofReal C) {q : ℝ} (hq : 1 ≤ q) :
    ∃ J : Measure (ℝ × ℝ), IsProbabilityMeasure J ∧ J.map Prod.snd = ν ∧
      (∀ᵐ p ∂J, |p.1| ≤ 3 * q) ∧ ∫ p, p.1 ∂J = 0 ∧ q⁻¹ ^ 2 ≤ Var[Prod.fst; J] ∧
      |Var[Prod.fst; J] - Var[id; ν]| ≤ (2 * C + 1) / q ∧ MemLp (fun p ↦ p.2 - p.1) 2 J ∧
      ∫ p, (p.2 - p.1) ∂J = 0 ∧ Var[fun p ↦ p.2 - p.1; J] ≤ (C + 1) / q := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hq1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have hqi : 0 < q⁻¹ := inv_pos.2 hq0
  -- the fair sign
  obtain ⟨r, hr, hrb, hr0, hr1⟩ : ∃ r : Measure ℝ, IsProbabilityMeasure r ∧ (∀ᵐ g ∂r, |g| ≤ 1) ∧
      ∫ g, g ∂r = 0 ∧ Var[id; r] = 1 := by
    have hp : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (1 : ℝ) + Measure.dirac (-1))) :=
      ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
    have h0 : ∫ g : ℝ, g ∂((2⁻¹ : ℝ≥0∞) • (Measure.dirac (1 : ℝ) + Measure.dirac (-1))) = 0 := by
      rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
        (integrable_dirac (by simp))]
      simp
    refine ⟨_, hp, ?_, h0, ?_⟩
    · refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨?_, ?_⟩) _ <;> simp [ae_dirac_eq]
    · rw [variance_of_integral_eq_zero measurable_id.aemeasurable h0, integral_smul_measure,
        integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
      norm_num [one_add_one_eq_two]
  have hrL : MemLp id 2 r := MemLp.of_bound measurable_id.aestronglyMeasurable 1 hrb
  -- the truncation
  set τ : ℝ → ℝ := fun x ↦ if |x| ≤ q then x else 0 with hτ
  have hτm : Measurable τ :=
    Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id
      measurable_const
  have hτb : ∀ x, |τ x| ≤ q := fun x ↦ by
    simp only [hτ]
    split_ifs with h
    exacts [h, by simpa using hq0.le]
  have hτL : MemLp τ 2 ν := MemLp.of_bound hτm.aestronglyMeasurable q
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hτb x))
  have hxL : MemLp (fun x : ℝ ↦ x) 2 ν := hν
  have hδL : MemLp (fun x ↦ x - τ x) 2 ν := hxL.sub hτL
  set b := ∫ x, τ x ∂ν with hb
  have hbq : |b| ≤ q := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ fun x ↦
      (Real.norm_eq_abs _).trans_le (hτb x))
  have hδi : ∫ x, (x - τ x) ∂ν = -b := by
    rw [integral_sub (hxL.integrable one_le_two) (hτL.integrable one_le_two), hm, zero_sub]
  -- the part that is cut off
  set A := ∫ x, (x - τ x) ^ 2 ∂ν with hA
  have hAC : A ≤ C / q := by
    rw [hA, integral_eq_lintegral_of_nonneg_ae (f := fun x ↦ (x - τ x) ^ 2)
      (ae_of_all _ fun x ↦ sq_nonneg _) ((measurable_id.sub hτm).pow_const 2).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc ∫⁻ x, ENNReal.ofReal ((x - τ x) ^ 2) ∂ν
        ≤ ∫⁻ x, ENNReal.ofReal q⁻¹ * ENNReal.ofReal (|x| ^ 3) ∂ν := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_mul hqi.le]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hτ]
          split_ifs with h
          · simpa using by positivity
          · rw [sub_zero, ← sq_abs, inv_mul_eq_div, le_div_iff₀ hq0, pow_succ |x| 2]
            exact mul_le_mul_of_nonneg_left (not_le.1 h).le (by positivity)
      _ ≤ ENNReal.ofReal q⁻¹ * ENNReal.ofReal C := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
      _ = ENNReal.ofReal (C / q) := by rw [← ENNReal.ofReal_mul hqi.le, inv_mul_eq_div]
  have hVδ : Var[fun x ↦ x - τ x; ν] = A - b ^ 2 := by
    rw [variance_eq_sub hδL, hδi, neg_sq]
    rfl
  have hbA : b ^ 2 ≤ A := by linarith [variance_nonneg (fun x ↦ x - τ x) ν]
  have hVτ : Var[τ; ν] = Var[id; ν] - A - b ^ 2 := by
    have h1 : ∫ x, x ^ 2 ∂ν = ∫ x, τ x ^ 2 ∂ν + A := by
      rw [hA, ← integral_add hτL.integrable_sq hδL.integrable_sq]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [hτ]
      split_ifs <;> ring
    rw [variance_eq_sub hτL, variance_of_integral_eq_zero measurable_id.aemeasurable hm]
    simp only [Pi.pow_apply, id, h1, ← hb]
    ring
  -- the pair
  have hgL : MemLp (fun g : ℝ ↦ q⁻¹ * g) 2 r := hrL.const_mul q⁻¹
  have hgn : MemLp (fun g : ℝ ↦ -(q⁻¹ * g)) 2 r := hgL.neg
  have hVg : Var[fun g : ℝ ↦ q⁻¹ * g; r] = q⁻¹ ^ 2 := by
    rw [variance_const_mul, show Var[fun g : ℝ ↦ g; r] = 1 from hr1, mul_one]
  have hgi : ∫ g, q⁻¹ * g ∂r = 0 := by rw [integral_const_mul, hr0, mul_zero]
  have hzL : MemLp (fun x ↦ τ x - b) 2 ν := hτL.sub (memLp_const b)
  have hdL : MemLp (fun x ↦ (x - τ x) + b) 2 ν := hδL.add (memLp_const b)
  set F : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((τ p.1 - b) + q⁻¹ * p.2, p.1) with hF
  have hFm : Measurable F := by fun_prop
  have hFd : (fun p : ℝ × ℝ ↦ p.2 - p.1) ∘ F =
      fun p ↦ ((p.1 - τ p.1) + b) + -(q⁻¹ * p.2) := by
    funext p
    simp only [Function.comp_apply, hF]
    ring
  have hFdL : MemLp ((fun p : ℝ × ℝ ↦ p.2 - p.1) ∘ F) 2 (ν.prod r) := by
    rw [hFd]
    exact (hdL.comp_fst r).add (hgn.comp_snd ν)
  have hdm : Measurable fun p : ℝ × ℝ ↦ p.2 - p.1 := by fun_prop
  have hV1 : Var[Prod.fst; (ν.prod r).map F] = Var[id; ν] - A - b ^ 2 + q⁻¹ ^ 2 := by
    rw [variance_map measurable_fst.aemeasurable hFm.aemeasurable, ← hVτ, ← hVg,
      ← variance_sub_const hτm.aestronglyMeasurable b, ← variance_add_prod hzL hgL]
    rfl
  have hq2 : q⁻¹ ^ 2 ≤ q⁻¹ := by nlinarith
  refine ⟨(ν.prod r).map F, (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).2 inferInstance,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_snd hFm]
    exact measurePreserving_fst.map_eq
  · rw [ae_map_iff hFm.aemeasurable (measurableSet_le measurable_fst.abs measurable_const)]
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hrb] with p hp
    have h1 : |q⁻¹ * p.2| ≤ q := by
      rw [abs_mul, abs_of_pos hqi]
      nlinarith [abs_nonneg p.2]
    calc |τ p.1 - b + q⁻¹ * p.2| ≤ |τ p.1| + |b| + |q⁻¹ * p.2| :=
          (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ 3 * q := by linarith [hτb p.1]
  · rw [integral_map hFm.aemeasurable measurable_fst.aestronglyMeasurable]
    simp only [hF]
    rw [integral_add ((hzL.comp_fst r).integrable one_le_two)
      ((hgL.comp_snd ν).integrable one_le_two), integral_fun_fst (fun x ↦ τ x - b),
      integral_fun_snd (fun g : ℝ ↦ q⁻¹ * g), hgi,
      integral_sub (hτL.integrable one_le_two) (integrable_const b)]
    simp [← hb]
  · rw [hV1]
    linarith [variance_nonneg τ ν]
  · rw [hV1, show Var[id; ν] - A - b ^ 2 + q⁻¹ ^ 2 - Var[id; ν] = q⁻¹ ^ 2 - (A + b ^ 2) by ring,
      show (2 * C + 1) / q = 2 * (C / q) + q⁻¹ by ring, abs_le]
    constructor <;> nlinarith [sq_nonneg b, div_nonneg hC hq0.le]
  · exact (memLp_map_measure_iff hdm.aestronglyMeasurable hFm.aemeasurable).2 hFdL
  · rw [integral_map hFm.aemeasurable hdm.aestronglyMeasurable]
    refine (congrArg (fun f ↦ ∫ p, f p ∂(ν.prod r)) hFd).trans ?_
    rw [integral_add ((hdL.comp_fst r).integrable one_le_two)
      ((hgn.comp_snd ν).integrable one_le_two), integral_fun_fst (fun x ↦ (x - τ x) + b),
      integral_fun_snd (fun g : ℝ ↦ -(q⁻¹ * g)), integral_neg, hgi,
      integral_add (hδL.integrable one_le_two) (integrable_const b), hδi]
    simp
  · rw [variance_map hdm.aemeasurable hFm.aemeasurable, hFd, variance_add_prod hdL hgn,
      variance_add_const hδL.aestronglyMeasurable, hVδ,
      show Var[fun g : ℝ ↦ -(q⁻¹ * g); r] = q⁻¹ ^ 2 by rw [variance_fun_neg, hVg],
      show (C + 1) / q = C / q + q⁻¹ by ring]
    linarith [sq_nonneg b]

end Incognita.P001
