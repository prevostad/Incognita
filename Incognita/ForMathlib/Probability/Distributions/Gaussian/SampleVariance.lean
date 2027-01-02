/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # Independence of the sample mean and of the sample variance of Gaussian variables

`ProbabilityTheory.iIndepFun.indepFun_sum_sum_sub_sq_gaussianReal` (Fisher): the sum of independent
variables of law `𝒩(μ, v)` is independent of the sum of their squared deviations from their mean. It
has the name and the statement of the theorem of LMLExplore, which the pinned version lacks. -/

public section

open MeasureTheory Finset

open scoped NNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {P : Measure Ω} {X : ι → Ω → ℝ}
  {μ : ℝ} {v : ℝ≥0}

-- upstream: LMLExplore ProbabilityTheory.iIndepFun.indepFun_sum_sum_sub_sq_gaussianReal
/-- **Independence of the sample mean and of the sample variance** (Fisher): for independent
variables of law `𝒩(μ, v)`, the sum of the variables is independent of the sum of the squared
deviations from their mean. The sum and the deviations are jointly Gaussian and uncorrelated. -/
theorem iIndepFun.indepFun_sum_sum_sub_sq_gaussianReal (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal μ v) P) :
    IndepFun (fun ω ↦ ∑ i, X i ω)
      (fun ω ↦ ∑ i, (X i ω - (∑ j, X j ω) / Fintype.card ι) ^ 2) P := by
  classical
  have := hX.isProbabilityMeasure
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using indepFun_const_left (μ := P) (0 : ℝ) fun _ ↦ (0 : ℝ)
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hG (i : ι) : HasGaussianLaw (X i) P := (hlaw i).hasGaussianLaw
  have hY := hX.hasGaussianLaw hG
  have h2 (i : ι) : MemLp (X i) 2 P := (hG i).memLp_two
  have hcov (i j : ι) : cov[X i, X j; P] = if i = j then (v : ℝ) else 0 := by
    split_ifs with h
    · subst h
      rw [covariance_self (h2 i).aestronglyMeasurable.aemeasurable, (hlaw i).variance_eq]
      exact variance_id_gaussianReal
    · exact (hX.indepFun h).covariance_eq_zero (h2 i) (h2 j)
  have hsum : MemLp (fun ω ↦ ∑ j, X j ω) 2 P := memLp_finsetSum _ fun i _ ↦ h2 i
  have hcs (j : ι) : cov[fun ω ↦ ∑ i, X i ω, X j; P] = v := by
    rw [covariance_fun_sum_left h2 (h2 j)]
    simp [hcov]
  let L : (ι → ℝ) →L[ℝ] (Unit → ℝ) × (ι → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ (fun _ ↦ ∑ i, y i, fun i ↦ y i - (∑ j, y j) / Fintype.card ι)
      map_add' := fun y z ↦ by
        ext <;> simp [sum_add_distrib]; ring
      map_smul' := fun c y ↦ by
        ext <;> simp [← mul_sum]; ring }
  have hpair : IndepFun (fun ω (_ : Unit) ↦ ∑ i, X i ω)
      (fun ω i ↦ X i ω - (∑ j, X j ω) / Fintype.card ι) P := by
    refine HasGaussianLaw.indepFun_of_covariance_eval
      (X := fun (_ : Unit) ω ↦ ∑ i, X i ω)
      (Y := fun i ω ↦ X i ω - (∑ j, X j ω) / Fintype.card ι) (hY.map L) fun _ j ↦ ?_
    simp_rw [div_eq_mul_inv]
    rw [covariance_fun_sub_right hsum (h2 j) (hsum.mul_const _), hcs, covariance_mul_const_right,
      covariance_fun_sum_right h2 hsum]
    simp only [hcs, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  exact hpair.comp (φ := fun f : Unit → ℝ ↦ f ()) (ψ := fun z : ι → ℝ ↦ ∑ i, z i ^ 2)
    (by fun_prop) (by fun_prop)

end ProbabilityTheory
