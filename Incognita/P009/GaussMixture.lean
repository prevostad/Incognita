/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmReduction
public import Incognita.P009.Crossing
public import LMLExplore.Probability.Martingale.Ville.Basic
public import TauCeti.Probability.Independence.CondExp

/-! # P009, `lem:2a-gauss-mixture`: the Gaussian mixture martingale

[INC-P009, Lemma `lem:2a-gauss-mixture`]: for a random walk `B_n = ∑_{i < n} ξ_i` with independent
`𝒩(0, 1)` steps and `ϱ > 0`, `M_n = √(ϱ / (n + ϱ)) exp(B_n² / (2 (n + ϱ)))` is a positive
martingale for the natural filtration of `(B_n)`, with `M_0 = 1`, and
`P(∃ n, M_n ≥ e^y) ≤ e^{-y}` (`gauss_mixture_martingale`).

The paper writes `M_n` as the mixture over `η ∼ 𝒩(0, 1/ϱ)` of the exponential martingales
`exp(η B_n - η² n / 2)`. The proof here checks the martingale property directly: given the walk up
to `n`, the step `ξ_n` is independent with the law `𝒩(0, 1)` (Tau Ceti's
`condExp_comp_prodMk_ae_eq_integral_of_indep`), and the Gaussian integral
`∫ √(ϱ / (s + 1)) exp((b + x)² / (2 (s + 1))) d𝒩(0, 1)(x) = √(ϱ / s) exp(b² / (2 s))`
(`integral_mixture_step`, from P001's `lintegral_ofReal_exp_quadratic`) is the same computation as
the paper's mixture. The tail is Ville's inequality (LMLExplore's
`Supermartingale.measure_exists_le_le`); `y ≥ 0` is not used.
-/

@[expose] public section

open MeasureTheory Real

open ProbabilityTheory (gaussianReal gaussianPDF gaussianPDFReal measurable_gaussianPDF
  gaussianReal_of_var_ne_zero iIndepFun_iff_iIndep indep_iSup_of_disjoint
  indep_of_indep_of_le_right Indep)

open scoped ENNReal NNReal

namespace Incognita.P009

/-- A Gaussian integral against `𝒩(0, v)`, `v > 0`: with `A = a + 1/(2v) > 0`,
`∫⁻ e^{-a x² + b x + c} d𝒩(0, v)(x) = (2πv)^{-1/2} √(π/A) e^{b²/(4A) + c}`. -/
lemma lintegral_ofReal_exp_quadratic_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ}
    (ha : 0 < a + 1 / (2 * v)) (b c : ℝ) :
    ∫⁻ x, ENNReal.ofReal (exp (-a * x ^ 2 + b * x + c)) ∂gaussianReal 0 v =
      ENNReal.ofReal ((√(2 * π * v))⁻¹ *
        (√(π / (a + 1 / (2 * v))) * exp (b ^ 2 / (4 * (a + 1 / (2 * v))) + c))) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [gaussianReal_of_var_ne_zero 0 hv, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF 0 v) (by fun_prop)]
  have hpt : ∀ x : ℝ,
      (gaussianPDF 0 v * fun x ↦ ENNReal.ofReal (exp (-a * x ^ 2 + b * x + c))) x =
        ENNReal.ofReal ((√(2 * π * v))⁻¹) *
          ENNReal.ofReal (exp (-(a + 1 / (2 * v)) * x ^ 2 + b * x + c)) := by
    intro x
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← exp_add]
    congr 3
    field_simp
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul _ (by fun_prop), Incognita.P001.lintegral_ofReal_exp_quadratic ha,
    ← ENNReal.ofReal_mul (by positivity)]

/-- The step of the Gaussian mixture: for `s > 0`, `ϱ > 0` and every `b`,
`∫ √(ϱ / (s + 1)) exp((b + x)² / (2 (s + 1))) d𝒩(0, 1)(x) = √(ϱ / s) exp(b² / (2 s))`. -/
lemma integral_mixture_step {ϱ s : ℝ} (hϱ : 0 < ϱ) (hs : 0 < s) (b : ℝ) :
    ∫ x, √(ϱ / (s + 1)) * exp ((b + x) ^ 2 / (2 * (s + 1))) ∂gaussianReal 0 1 =
      √(ϱ / s) * exp (b ^ 2 / (2 * s)) := by
  have hs1 : 0 < s + 1 := by linarith
  have hs0 : s ≠ 0 := hs.ne'
  have hA : 0 < -(1 / (2 * (s + 1))) + 1 / (2 * ((1 : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_one]
    have : 1 / (2 * (s + 1)) < 1 / (2 * 1) := by
      apply one_div_lt_one_div_of_lt <;> linarith
    linarith
  have hpt : ∀ x : ℝ, √(ϱ / (s + 1)) * exp ((b + x) ^ 2 / (2 * (s + 1))) =
      √(ϱ / (s + 1)) * exp (-(-(1 / (2 * (s + 1)))) * x ^ 2 + b / (s + 1) * x +
        b ^ 2 / (2 * (s + 1))) := by
    intro x
    congr 2
    field_simp
    ring
  have hnn : ∀ x : ℝ, 0 ≤ √(ϱ / (s + 1)) * exp ((b + x) ^ 2 / (2 * (s + 1))) :=
    fun x ↦ by positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) (by fun_prop)]
  simp_rw [hpt, ENNReal.ofReal_mul (sqrt_nonneg _)]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_ofReal_exp_quadratic_gaussianReal
    one_ne_zero hA, ← ENNReal.ofReal_mul (sqrt_nonneg _), ENNReal.toReal_ofReal (by positivity)]
  simp only [NNReal.coe_one, mul_one]
  -- the exponent and the square roots
  have hA' : -(1 / (2 * (s + 1))) + 1 / 2 = s / (2 * (s + 1)) := by
    field_simp
    ring
  rw [hA']
  have hexp : (b / (s + 1)) ^ 2 / (4 * (s / (2 * (s + 1)))) + b ^ 2 / (2 * (s + 1)) =
      b ^ 2 / (2 * s) := by
    field_simp
    ring
  have hsq : √(ϱ / (s + 1)) * ((√(2 * π))⁻¹ * √(π / (s / (2 * (s + 1))))) =
      √(ϱ / s) := by
    rw [← sqrt_inv, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [hexp, ← hsq]
  ring

/-- `x ↦ √(ϱ / (n + ϱ)) exp(x² / (2 (n + ϱ)))` is integrable against `𝒩(0, n)`, for `n ≥ 1` and
`ϱ > 0`. -/
lemma integrable_mixture_gaussianReal {ϱ : ℝ} (hϱ : 0 < ϱ) {n : ℕ} (hn : n ≠ 0) :
    Integrable (fun x ↦ √(ϱ / (n + ϱ)) * exp (x ^ 2 / (2 * (n + ϱ)))) (gaussianReal 0 n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hv : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  have hA : 0 < -(1 / (2 * (n + ϱ))) + 1 / (2 * ((n : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_natCast]
    have : 1 / (2 * ((n : ℝ) + ϱ)) < 1 / (2 * n) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  refine ⟨Continuous.aestronglyMeasurable (by fun_prop),
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ by positivity)).2 ?_⟩
  have hpt : ∀ x : ℝ, √(ϱ / (n + ϱ)) * exp (x ^ 2 / (2 * (n + ϱ))) =
      √(ϱ / (n + ϱ)) * exp (-(-(1 / (2 * (n + ϱ)))) * x ^ 2 + 0 * x + 0) := by
    intro x
    congr 2
    ring
  simp_rw [hpt, ENNReal.ofReal_mul (sqrt_nonneg _)]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_ofReal_exp_quadratic_gaussianReal hv hA]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **[INC-P009, Lemma `lem:2a-gauss-mixture`]** Let `(B_n)_{n ≥ 0}` be a random walk with
`𝒩(0, 1)` steps, `B_0 = 0`, and `ϱ > 0`. Then `M_n = √(ϱ / (n + ϱ)) exp(B_n² / (2 (n + ϱ)))` is a
positive martingale for the natural filtration of the walk, with `M_0 = 1`, and
`P(∃ n ≥ 0 : M_n ≥ e^y) ≤ e^{-y}` for every `y ≥ 0` (`y ≥ 0` is not used).

The martingale property is checked step by step: given the walk up to `n`, `ξ_n` is independent
with the law `𝒩(0, 1)`, and `integral_mixture_step` integrates it out (the paper's mixture over
`η ∼ 𝒩(0, 1/ϱ)` is the same Gaussian computation). The tail is Ville's inequality. -/
theorem gauss_mixture_martingale {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    let M : ℕ → Ω → ℝ := fun n ω ↦
      √(ϱ / (n + ϱ)) * Real.exp ((∑ i ∈ Finset.range n, ξ i ω) ^ 2 / (2 * (n + ϱ)))
    (∀ n ω, 0 < M n ω) ∧ (∀ ω, M 0 ω = 1) ∧
      MeasureTheory.Martingale M
        (MeasureTheory.Filtration.natural (fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω)
          fun n ↦ (Finset.measurable_sum (Finset.range n) fun i _ ↦ hξm i).stronglyMeasurable)
        ℙ ∧
      ∀ y : ℝ, 0 ≤ y → ℙ {ω | ∃ n, Real.exp y ≤ M n ω} ≤ ENNReal.ofReal (Real.exp (-y)) := by
  intro M
  have hpos : ∀ n ω, 0 < M n ω := fun n ω ↦ mul_pos (sqrt_pos.2 (by positivity)) (exp_pos _)
  have hM0 : ∀ ω, M 0 ω = 1 := fun ω ↦ by simp [M, hϱ.ne']
  set ℱ := Filtration.natural (fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω)
    (fun n ↦ (Finset.measurable_sum (Finset.range n) fun i _ ↦ hξm i).stronglyMeasurable) with hℱ
  have hadapt : ∀ n, Measurable[ℱ n] (fun ω ↦ ∑ i ∈ Finset.range n, ξ i ω) := fun n ↦
    (Filtration.stronglyAdapted_natural
      (fun n ↦ (Finset.measurable_sum (Finset.range n) fun i _ ↦ hξm i).stronglyMeasurable)
      n).measurable
  -- the step `ξ n` is independent of the walk up to `n`
  have hindep : ∀ n, Indep (MeasurableSpace.comap (ξ n) inferInstance) (ℱ n) ℙ := by
    intro n
    have hi := (iIndepFun_iff_iIndep _ ξ ℙ).1 hξind
    have h := indep_iSup_of_disjoint (fun i ↦ (hξm i).comap_le) hi
      (S := {n}) (T := {k | k < n}) (Set.disjoint_singleton_left.2 (lt_irrefl n))
    rw [iSup_singleton] at h
    refine indep_of_indep_of_le_right h ?_
    refine iSup₂_le fun j hj ↦ Measurable.comap_le ?_
    refine Finset.measurable_sum _ fun i hi ↦ Measurable.of_comap_le ?_
    exact le_iSup₂ (f := fun k (_ : k ∈ {k | k < n}) ↦ MeasurableSpace.comap (ξ k) inferInstance)
      i (show i < n from lt_of_lt_of_le (Finset.mem_range.1 hi) hj)
  have hint : ∀ n, Integrable (M n) ℙ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show M 0 = fun _ ↦ 1 from funext hM0]
      exact integrable_const 1
    · have hlaw := hasLaw_sum_gaussian hξind hξ (Finset.range n)
      rw [Finset.card_range] at hlaw
      exact hlaw.integrable_comp (integrable_mixture_gaussianReal hϱ hn.ne')
  have hmart : Martingale M ℱ ℙ := by
    refine martingale_nat (fun n ↦ ?_) hint (fun n ↦ ?_)
    · exact (show Continuous fun b : ℝ ↦ √(ϱ / (n + ϱ)) * exp (b ^ 2 / (2 * (n + ϱ))) by
        fun_prop).comp_stronglyMeasurable (hadapt n).stronglyMeasurable
    · set f : ℝ × ℝ → ℝ := fun p ↦
        √(ϱ / ((n + 1 : ℕ) + ϱ)) * exp ((p.1 + p.2) ^ 2 / (2 * ((n + 1 : ℕ) + ϱ))) with hf
      have hMs : M (n + 1) = fun ω ↦ f (∑ i ∈ Finset.range n, ξ i ω, ξ n ω) := by
        funext ω
        simp only [M, hf, Finset.sum_range_succ]
      have hstep := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le n)
        (hadapt n) (hξm n) (hindep n) (f := f)
        (Continuous.stronglyMeasurable (by fun_prop)) (hMs ▸ hint (n + 1))
      rw [hMs]
      refine (hstep.trans (ae_of_all _ fun ω ↦ ?_)).symm
      rw [(hξ n).map_eq]
      have h := integral_mixture_step hϱ (show 0 < (n : ℝ) + ϱ by positivity)
        (∑ i ∈ Finset.range n, ξ i ω)
      have hc : (((n + 1 : ℕ) : ℝ) + ϱ) = (n + ϱ) + 1 := by push_cast; ring
      simp only [hf, hc]
      exact h
  refine ⟨hpos, hM0, hmart, fun y _ ↦ ?_⟩
  have h := hmart.supermartingale.measure_exists_le_le
    (fun n ↦ ae_of_all _ fun ω ↦ (hpos n ω).le) (exp_pos y)
  have h1 : ∫ ω, M 0 ω ∂ℙ = 1 := by simp [hM0]
  rwa [h1, one_div, ← exp_neg] at h

end Incognita.P009
