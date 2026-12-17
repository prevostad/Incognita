/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import TauCeti.Probability.Moments.Determinacy

/-! # A finite measure on `ℝ^ι` is determined by its Laplace transform

Tau Ceti's `TauCeti.Measure.ext_of_mgf` is the determinacy of a finite measure on `ℝ` by its
moment-generating function. Its multivariate form, for finite measures on `ι → ℝ` (`ι` finite)
whose Laplace transform `l ↦ ∫ exp(∑ᵢ lᵢ xᵢ)` is finite everywhere, follows by the Cramér–Wold
device: the images by the linear forms have the same moment-generating functions, hence the same
characteristic functions (`MeasureTheory.Measure.ext_of_charFunDual`).

## Main statements

* `TauCeti.Measure.ext_of_lintegral_exp_sum`: two finite measures on `ι → ℝ` with the same finite
  Laplace transform are equal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

section Single

variable [DecidableEq ι]

/-- A linear form on `ι → ℝ` is `x ↦ ∑ᵢ xᵢ L(eᵢ)`. -/
lemma strongDual_apply_eq_sum (L : StrongDual ℝ (ι → ℝ)) (x : ι → ℝ) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  classical
  have h := (L : (ι → ℝ) →L[ℝ] ℝ).toLinearMap.pi_apply_eq_sum_univ x
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- The integral of `exp(t L(x))` against a measure with a finite Laplace transform, as a lintegral
of the Laplace transform at `t L(eᵢ)`. -/
lemma integral_exp_strongDual_eq {μ : Measure (ι → ℝ)} (L : StrongDual ℝ (ι → ℝ)) (t : ℝ) :
    ∫ x, Real.exp (t * L x) ∂μ =
      (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, (t * L (Pi.single i 1)) * x i)) ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (by fun_prop)]
  congr 2
  funext x
  rw [strongDual_apply_eq_sum, Finset.mul_sum]
  simp_rw [mul_assoc]

end Single

/-- **Determinacy by the Laplace transform**: two finite measures on `ι → ℝ` (`ι` finite) whose
Laplace transforms `l ↦ ∫⁻ exp(∑ᵢ lᵢ xᵢ)` agree and are finite everywhere are equal. The
Cramér–Wold device on `TauCeti.Measure.ext_of_mgf`. -/
theorem Measure.ext_of_lintegral_exp_sum {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hfin : ∀ l : ι → ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, l i * x i)) ∂μ ≠ ∞)
    (h : ∀ l : ι → ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, l i * x i)) ∂μ =
      ∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, l i * x i)) ∂ν) :
    μ = ν := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  congr 1
  have hL : Measurable L := L.continuous.measurable
  have hmgf : ∀ (ρ : Measure (ι → ℝ)) (t : ℝ), mgf id (ρ.map L) t =
      (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, (t * L (Pi.single i 1)) * x i)) ∂ρ).toReal := by
    intro ρ t
    rw [mgf, integral_map hL.aemeasurable (by fun_prop)]
    exact integral_exp_strongDual_eq L t
  refine Measure.ext_of_mgf ?_ (Eventually.of_forall fun t ↦ by rw [hmgf, hmgf, h])
  have huniv : integrableExpSet id (μ.map L) = Set.univ := by
    refine Set.eq_univ_of_forall fun t ↦ ?_
    change Integrable (fun x ↦ Real.exp (t * id x)) (μ.map L)
    rw [integrable_map_measure (by fun_prop) hL.aemeasurable]
    have hi := integrable_toReal_of_lintegral_ne_top
      (μ := μ) (f := fun x ↦ ENNReal.ofReal (Real.exp (∑ i, (t * L (Pi.single i 1)) * x i)))
      (Measurable.ennreal_ofReal (Real.measurable_exp.comp (Finset.measurable_sum _
        fun i _ ↦ (measurable_pi_apply i).const_mul _))).aemeasurable (hfin _)
    refine hi.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, id, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [strongDual_apply_eq_sum, Finset.mul_sum]
    simp_rw [mul_assoc]
  rw [huniv, interior_univ]
  exact Set.mem_univ _

end TauCeti
