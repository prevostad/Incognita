/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.ValueBounds
public import Incognita.StochasticBandits.PosteriorStatesChecks
public import TauCeti.Probability.Moments.Determinacy

/-! # P017, `lem:flat`: the likelihood when the average of the means is unknown

The proofs of the frozen statements `Incognita.Statements.P017.flat_mean`, `flat_likelihood` and
`flat_martingale` [INC-P017, Lemma `lem:flat`].

The order is not that of the paper, for convenience. The paper integrates the instance `g + c𝟙` over
`c` in two ways. Here (ii) comes first: for an event `A ∈ 𝒥_u`, the invariance `𝒯_c Q = Q`
[INC-P017, Lemma `lem:scaling`(iii)] at `g = 0` gives the moment generating function of `X̄(u)` on
`A`, which is `Q(A) e^{t² / (2u)}` (`setLIntegral_exp_empiricalMean`), and this determines the law.
Then (i) follows from (ii), since
`ℓ_g(u) = Λ_g(u) exp(u ḡ X̄(u) - u ḡ² / 2)` with `ḡ = u⁻¹ ∑_k τ_k(u) g_k`, which is
`𝒥_u`-measurable (`likelihoodAt_eq_invariantLikelihood_mul`).

## Main statements

* `Incognita.P017.flat_mean` [INC-P017, Lemma `lem:flat`(ii)].
* `Incognita.P017.flat_likelihood` [INC-P017, Lemma `lem:flat`(i), first claim].
* `Incognita.P017.flat_martingale` [INC-P017, Lemma `lem:flat`(i), other claims].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Helpers

variable {α : Type*} [Fintype α]

/-- `X̄(u)` is measurable. -/
lemma measurable_empiricalMean (u : I) : Measurable (empiricalMean (α := α) u) :=
  Continuous.measurable (by unfold empiricalMean; fun_prop)

/-- `ℓ_g(u) = Λ_g(u) exp(u ḡ X̄(u) - u ḡ² / 2)`, with `ḡ = u⁻¹ ∑_k τ_k(u) g_k`. -/
lemma likelihoodAt_eq_invariantLikelihood_mul (u : I) (g : α → ℝ) (ω : Omega α) :
    likelihoodAt g u ω = invariantLikelihood g u ω *
      Real.exp ((∑ k, ω.2 u k * g k) * empiricalMean u ω -
        (u : ℝ)⁻¹ * (∑ k, ω.2 u k * g k) ^ 2 / 2) := by
  rw [likelihoodAt, invariantLikelihood, ← Real.exp_add]
  congr 1
  have h1 : ∑ k, g k * (ω.1 u k - ω.2 u k * empiricalMean u ω) =
      ∑ k, g k * ω.1 u k - (∑ k, ω.2 u k * g k) * empiricalMean u ω := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : ∑ k, g k ^ 2 * ω.2 u k = ∑ k, ω.2 u k * g k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [h1, h2]
  ring

/-- On the clocks, the likelihood of the instance `c 𝟙` at time `u` is
`exp(c u X̄(u) - c² u / 2)`. -/
lemma likelihoodAt_const {u : I} (hu : 0 < u) {ω : Omega α} (hω : ω.2 ∈ allocations α) (c : ℝ) :
    likelihoodAt (fun _ ↦ c) u ω = Real.exp (c * u * empiricalMean u ω - c ^ 2 * u / 2) := by
  have hu' : (u : ℝ) ≠ 0 := (unitInterval.coe_pos.2 hu).ne'
  rw [likelihoodAt, ← Finset.mul_sum, ← Finset.mul_sum, hω.2.2 u, empiricalMean]
  congr 2
  field_simp

variable [Nontrivial α] [DecidableEq α] {Q : Measure (Omega α)}

/-- The moment generating function of `X̄(u)` on an invariant event `A ∈ 𝒥_u`, for an invariant
policy: `E_Q[e^{t X̄(u)} 1_A] = Q(A) e^{t² / (2u)}`. -/
lemma setLIntegral_exp_empiricalMean (hQ : IsInvariantPolicy α Q) {u : I} (hu : 0 < u)
    {A : Set (Omega α)} (hA : MeasurableSet[invariantFiltration α u] A) (t : ℝ) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (t * empiricalMean u ω)) ∂Q =
      Q A * ENNReal.ofReal (Real.exp ((u : ℝ)⁻¹ * t ^ 2 / 2)) := by
  have hu' : (u : ℝ) ≠ 0 := (unitInterval.coe_pos.2 hu).ne'
  have hAm : MeasurableSet A := (invariantFiltration α).le u _ hA
  have h := ((scaling_translate hu).2 Q (t * (u : ℝ)⁻¹) hQ.isLimitPolicy).2 (hQ.translate_eq _) 0
    (A.indicator 1) (measurable_const.indicator hA.1)
  have hl : ∫⁻ ω, ENNReal.ofReal (likelihoodAt (0 + fun _ : α ↦ t * (u : ℝ)⁻¹) u ω) *
      A.indicator 1 ω ∂Q = ENNReal.ofReal (Real.exp (-((u : ℝ)⁻¹ * t ^ 2 / 2))) *
        ∫⁻ ω in A, ENNReal.ofReal (Real.exp (t * empiricalMean u ω)) ∂Q := by
    have hm : Measurable fun ω : Omega α ↦ ENNReal.ofReal (Real.exp (t * empiricalMean u ω)) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp ((measurable_empiricalMean u).const_mul t))
    rw [← lintegral_indicator hAm, ← lintegral_const_mul _ (hm.indicator hAm)]
    refine lintegral_congr_ae (hQ.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_)
    by_cases h : ω ∈ A
    · simp only [Set.indicator_of_mem h, Pi.one_apply, mul_one, zero_add,
        likelihoodAt_const hu hω.2]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      field_simp
      ring
    · simp [Set.indicator_of_notMem h]
  have hr : ∫⁻ ω, ENNReal.ofReal (likelihoodAt (0 : α → ℝ) u ω) *
      A.indicator 1 (shiftMap α (t * (u : ℝ)⁻¹) ω) ∂Q = Q A := by
    rw [← lintegral_indicator_one hAm]
    refine lintegral_congr_ae (hQ.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_)
    have h1 : likelihoodAt (0 : α → ℝ) u ω = 1 := by simp [likelihoodAt]
    have h2 := hA.2 (t * (u : ℝ)⁻¹) ω hω.1 hω.2
    by_cases h : ω ∈ A
    · simp [h1, h, h2.2 h]
    · simp [h1, h, mt h2.1 h]
  rw [hl, hr] at h
  rw [← h, mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- On an invariant event `A ∈ 𝒥_u`, the law of `X̄(u)` is `Q(A) · 𝒩(0, 1/u)`. -/
lemma map_restrict_empiricalMean (hQ : IsInvariantPolicy α Q) {u : I} (hu : 0 < u)
    {A : Set (Omega α)} (hA : MeasurableSet[invariantFiltration α u] A) :
    (Q.restrict A).map (empiricalMean u) =
      Q A • gaussianReal 0 (Real.toNNReal (1 / (u : ℝ))) := by
  have := hQ.isLimitPolicy.isProbabilityMeasure
  have hX := measurable_empiricalMean (α := α) u
  have hv : ((Real.toNNReal (1 / (u : ℝ)) : ℝ≥0) : ℝ) = (u : ℝ)⁻¹ := by
    rw [Real.coe_toNNReal _ (one_div_nonneg.2 (unitInterval.nonneg u)), one_div]
  have hint : integrableExpSet id (Q A • gaussianReal 0 (Real.toNNReal (1 / (u : ℝ)))) =
      Set.univ :=
    Set.eq_univ_of_forall fun t ↦
      (integrable_exp_mul_gaussianReal t).smul_measure (measure_ne_top Q A)
  refine (TauCeti.Measure.ext_of_mgf (by rw [hint, interior_univ]; trivial)
    (Filter.Eventually.of_forall fun t ↦ ?_)).symm
  rw [mgf_id_map hX.aemeasurable, mgf_smul_measure, mgf_id_gaussianReal, hv, mgf,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      (Real.measurable_exp.comp (hX.const_mul t)).aestronglyMeasurable,
    setLIntegral_exp_empiricalMean hQ hu hA, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  simp

end Helpers

/-- [INC-P017, Lemma `lem:flat`(ii)] Let `Q ∈ 𝒲^inv` and `u ∈ (0, 1]`. Under `Q`, `X̄(u)` is
independent of `𝒥_u`, with law `𝒩(0, 1/u)`. -/
theorem flat_mean
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsInvariantPolicy α Q)
    {u : unitInterval} (hu : 0 < u) :
    ProbabilityTheory.Indep
        (MeasurableSpace.comap
          (Incognita.StochasticBandits.LimitGame.empiricalMean (α := α) u) inferInstance)
        (Incognita.StochasticBandits.LimitGame.invariantFiltration α u) Q ∧
      Q.map (Incognita.StochasticBandits.LimitGame.empiricalMean u) =
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 / (u : ℝ))) := by
  have := hQ.isLimitPolicy.isProbabilityMeasure
  have hlaw : Q.map (empiricalMean u) = gaussianReal 0 (Real.toNNReal (1 / (u : ℝ))) := by
    simpa using map_restrict_empiricalMean hQ hu MeasurableSet.univ
  refine ⟨(Indep_iff _ _ _).2 ?_, hlaw⟩
  rintro _ A ⟨B, hB, rfl⟩ hA
  have hX := measurable_empiricalMean (α := α) u
  rw [← Measure.map_apply hX hB, hlaw, ← Measure.restrict_apply (hX hB),
    ← Measure.map_apply hX hB, map_restrict_empiricalMean hQ hu hA, smul_apply,
    smul_eq_mul, mul_comm]

/-- [INC-P017, Lemma `lem:flat`(i), first claim] Let `Q ∈ 𝒲^inv` and `u ∈ (0, 1]`. For every
`g ∈ ℝ^K` and every `𝒥_u`-measurable `φ ≥ 0`, `E_Q[ℓ_g(u) φ] = E_Q[Λ_g(u) φ]`. -/
theorem flat_likelihood
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsInvariantPolicy α Q)
    {u : unitInterval} (hu : 0 < u) (g : α → ℝ)
    {φ : Incognita.StochasticBandits.LimitGame.Omega α → ENNReal}
    (hφ : @Measurable _ _ (Incognita.StochasticBandits.LimitGame.invariantFiltration α u) _ φ) :
    ∫⁻ ω, ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.likelihoodAt g u ω) * φ ω ∂Q =
      ∫⁻ ω, ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.invariantLikelihood g u ω) *
        φ ω ∂Q := by
  have := hQ.isLimitPolicy.isProbabilityMeasure
  obtain ⟨hind, hlaw⟩ := flat_mean hQ hu
  have hX := measurable_empiricalMean (α := α) u
  have hv : ((Real.toNNReal (1 / (u : ℝ)) : ℝ≥0) : ℝ) = (u : ℝ)⁻¹ := by
    rw [Real.coe_toNNReal _ (one_div_nonneg.2 (unitInterval.nonneg u)), one_div]
  -- the pair `(∑_k τ_k(u) g_k, Λ_g(u) φ)` is `𝒥_u`-measurable, so independent of `X̄(u)`
  set Y : Omega α → ℝ × ℝ≥0∞ := fun ω ↦
    (∑ k, ω.2 u k * g k, ENNReal.ofReal (invariantLikelihood g u ω) * φ ω)
  have hYJ : Measurable[invariantFiltration α u] Y :=
    (Finset.measurable_fun_sum _ fun k _ ↦
      (measurable_clock_invariantFiltration u k).mul_const _).prodMk
      ((ENNReal.measurable_ofReal.comp
        (measurable_invariantLikelihood_invariantFiltration g u)).mul hφ)
  have hY : Measurable Y := hYJ.mono ((invariantFiltration α).le u) le_rfl
  have hXY : IndepFun (empiricalMean u) Y Q :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right hind hYJ.comap_le)
  have hF : Measurable fun p : ℝ × ℝ × ℝ≥0∞ ↦
      p.2.2 * ENNReal.ofReal (Real.exp (p.2.1 * p.1 - (u : ℝ)⁻¹ * p.2.1 ^ 2 / 2)) := by
    fun_prop
  -- the Gaussian integral
  have hone : ∀ G : ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (G * x - (u : ℝ)⁻¹ * G ^ 2 / 2))
      ∂gaussianReal 0 (Real.toNNReal (1 / (u : ℝ))) = 1 := fun G ↦ by
    have h1 := congrFun (mgf_id_gaussianReal (μ := 0) (v := Real.toNNReal (1 / (u : ℝ)))) G
    simp only [Real.exp_sub]
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_mul_gaussianReal G).div_const _)
      (Filter.Eventually.of_forall fun _ ↦ by positivity), integral_div]
    simp only [mgf, id] at h1
    rw [h1, hv, zero_mul, zero_add, div_self (Real.exp_ne_zero _), ENNReal.ofReal_one]
  calc ∫⁻ ω, ENNReal.ofReal (likelihoodAt g u ω) * φ ω ∂Q
      = ∫⁻ ω, (fun p : ℝ × ℝ × ℝ≥0∞ ↦ p.2.2 * ENNReal.ofReal
          (Real.exp (p.2.1 * p.1 - (u : ℝ)⁻¹ * p.2.1 ^ 2 / 2))) (empiricalMean u ω, Y ω) ∂Q := by
        refine lintegral_congr fun ω ↦ ?_
        rw [likelihoodAt_eq_invariantLikelihood_mul,
          ENNReal.ofReal_mul (p := invariantLikelihood g u ω) (Real.exp_nonneg _), mul_right_comm]
    _ = ∫⁻ p, p.2.2 * ENNReal.ofReal (Real.exp (p.2.1 * p.1 - (u : ℝ)⁻¹ * p.2.1 ^ 2 / 2))
          ∂(gaussianReal 0 (Real.toNNReal (1 / (u : ℝ)))).prod (Q.map Y) := by
        rw [← hlaw, ← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY,
          lintegral_map hF (hX.prodMk hY)]
    _ = ∫⁻ y, y.2 ∂Q.map Y := by
        rw [lintegral_prod_symm' _ hF]
        refine lintegral_congr fun y ↦ ?_
        exact (lintegral_const_mul y.2 (by fun_prop)).trans
          ((congrArg (y.2 * ·) (hone y.1)).trans (mul_one _))
    _ = _ := lintegral_map measurable_snd hY

section Martingale

variable {α : Type*} [Fintype α]

/-- `Λ_{g + c𝟙}(u) = Λ_g(u)` on the clocks. -/
lemma invariantLikelihood_add_const {u : I} (hu : 0 < u) {ω : Omega α}
    (hω : ω.2 ∈ allocations α) (g : α → ℝ) (c : ℝ) :
    invariantLikelihood (g + fun _ ↦ c) u ω = invariantLikelihood g u ω := by
  have hu' : (u : ℝ) ≠ 0 := (unitInterval.coe_pos.2 hu).ne'
  have hy : ∑ k, (ω.1 u k - ω.2 u k * empiricalMean u ω) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hω.2.2 u, empiricalMean]
    field_simp
    ring
  have h1 : ∑ k, (g k + c) * (ω.1 u k - ω.2 u k * empiricalMean u ω) =
      ∑ k, g k * (ω.1 u k - ω.2 u k * empiricalMean u ω) := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hy, mul_zero, add_zero]
  have h2 : ∑ k, ω.2 u k * (g k + c) = ∑ k, ω.2 u k * g k + u * c := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hω.2.2 u]
  have h3 : ∑ k, ω.2 u k * (g k + c) ^ 2 =
      ∑ k, ω.2 u k * g k ^ 2 + 2 * c * ∑ k, ω.2 u k * g k + u * c ^ 2 := by
    rw [← hω.2.2 u, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [invariantLikelihood, Pi.add_apply, h1, h2, h3]
  congr 3
  field_simp
  ring

/-- `Λ_g(u)² ≤ e^{|g|²} Λ_{2g}(u)` on the clocks. -/
lemma invariantLikelihood_sq_le {u : I} {ω : Omega α} (hω : ω.2 ∈ allocations α) (g : α → ℝ) :
    invariantLikelihood g u ω ^ 2 ≤
      Real.exp (∑ k, g k ^ 2) * invariantLikelihood (fun k ↦ 2 * g k) u ω := by
  have h1 : ∑ k, 2 * g k * (ω.1 u k - ω.2 u k * empiricalMean u ω) =
      2 * ∑ k, g k * (ω.1 u k - ω.2 u k * empiricalMean u ω) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : ∑ k, ω.2 u k * (2 * g k) = 2 * ∑ k, ω.2 u k * g k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h3 : ∑ k, ω.2 u k * (2 * g k) ^ 2 = 4 * ∑ k, ω.2 u k * g k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h4 : ∑ k, ω.2 u k * g k ^ 2 ≤ ∑ k, g k ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_left (sq_nonneg _) ?_
    have hnn : ∀ j, 0 ≤ ω.2 u j := fun j ↦ by
      simpa [hω.2.1] using hω.1 j (unitInterval.nonneg' (t := u))
    exact (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)).trans
      ((hω.2.2 u).trans_le (unitInterval.le_one u))
  have h5 : 0 ≤ (u : ℝ)⁻¹ * (∑ k, ω.2 u k * g k) ^ 2 :=
    mul_nonneg (inv_nonneg.2 (unitInterval.nonneg u)) (sq_nonneg _)
  rw [invariantLikelihood, invariantLikelihood, ← Real.exp_natCast_mul, ← Real.exp_add,
    Real.exp_le_exp, h1, h2, h3]
  push_cast
  linarith

variable [Nontrivial α] [DecidableEq α] {Q : Measure (Omega α)}

/-- `E_Q[Λ_g(u)] = 1` for an invariant policy. -/
lemma lintegral_invariantLikelihood (hQ : IsInvariantPolicy α Q) (g : α → ℝ) {u : I}
    (hu : 0 < u) : ∫⁻ ω, ENNReal.ofReal (invariantLikelihood g u ω) ∂Q = 1 := by
  have h := flat_likelihood hQ hu g (φ := fun _ ↦ 1) measurable_const
  simp only [mul_one] at h
  rw [← h, lintegral_likelihoodAt_unit hQ.isLimitPolicy]

/-- For `u ≤ v` and `A ∈ 𝒥_u`, `E_Q[Λ_g(v) 1_A] = E_Q[Λ_g(u) 1_A]`: the likelihood `ℓ_g` is a
martingale and `𝒥_u ⊆ 𝒥_v`. -/
lemma setLIntegral_invariantLikelihood (hQ : IsInvariantPolicy α Q) (g : α → ℝ) {u v : I}
    (hu : 0 < u) (huv : u ≤ v) {A : Set (Omega α)}
    (hA : MeasurableSet[invariantFiltration α u] A) :
    ∫⁻ ω in A, ENNReal.ofReal (invariantLikelihood g v ω) ∂Q =
      ∫⁻ ω in A, ENNReal.ofReal (invariantLikelihood g u ω) ∂Q := by
  have key : ∀ w : I, u ≤ w → ∫⁻ ω in A, ENNReal.ofReal (invariantLikelihood g w ω) ∂Q =
      ∫⁻ ω, ENNReal.ofReal (likelihood α g ω) * A.indicator 1 ω ∂Q := fun w hw ↦ by
    have hAw := (invariantFiltration α).mono hw _ hA
    have h1 : Measurable[filtration α w] (A.indicator (1 : Omega α → ℝ≥0∞)) :=
      measurable_const.indicator hAw.1
    have h2 : Measurable[invariantFiltration α w] (A.indicator (1 : Omega α → ℝ≥0∞)) :=
      measurable_const.indicator hAw
    rw [lintegral_likelihood_mul hQ.isLimitPolicy g w h1, flat_likelihood hQ (hu.trans_le hw) g h2,
      ← lintegral_indicator ((invariantFiltration α).le w _ hAw)]
    exact lintegral_congr fun ω ↦ by by_cases h : ω ∈ A <;> simp [h]
  rw [key v huv, key u le_rfl]

end Martingale

/-- [INC-P017, Lemma `lem:flat`(i), the sentences "Consequently…" and "Moreover…"] Let `Q ∈ 𝒲^inv`
and `g ∈ ℝ^K`. Then `(Λ_g(u))_{u ∈ (0, 1]}` is a continuous `𝒥`-martingale under `Q` with mean `1`.
Moreover `E_Q[Λ_g(u)²] ≤ e^{|g|²}` for `u ∈ (0, 1]`, and `Λ_{g + c𝟙} = Λ_g` for `c ∈ ℝ`. -/
theorem flat_martingale
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsInvariantPolicy α Q) (g : α → ℝ) :
    (∀ u : unitInterval, 0 < u →
      @MeasureTheory.StronglyMeasurable _ _ _
          (Incognita.StochasticBandits.LimitGame.invariantFiltration α u)
          (Incognita.StochasticBandits.LimitGame.invariantLikelihood g u) ∧
        MeasureTheory.Integrable
          (Incognita.StochasticBandits.LimitGame.invariantLikelihood g u) Q ∧
        ∫ ω, Incognita.StochasticBandits.LimitGame.invariantLikelihood g u ω ∂Q = 1 ∧
        ∀ v : unitInterval, u ≤ v →
          MeasureTheory.condExp (Incognita.StochasticBandits.LimitGame.invariantFiltration α u) Q
              (Incognita.StochasticBandits.LimitGame.invariantLikelihood g v) =ᵐ[Q]
            Incognita.StochasticBandits.LimitGame.invariantLikelihood g u) ∧
    (∀ ω : Incognita.StochasticBandits.LimitGame.Omega α, ContinuousOn
      (fun u ↦ Incognita.StochasticBandits.LimitGame.invariantLikelihood g u ω) (Set.Ioi 0)) ∧
    (∀ u : unitInterval, 0 < u →
      ∫⁻ ω, ENNReal.ofReal
          (Incognita.StochasticBandits.LimitGame.invariantLikelihood g u ω) ^ 2 ∂Q ≤
        ENNReal.ofReal (Real.exp (∑ k, g k ^ 2))) ∧
    ∀ (c : ℝ) (u : unitInterval), 0 < u →
      ∀ ω : Incognita.StochasticBandits.LimitGame.Omega α,
        ω.2 ∈ Incognita.StochasticBandits.LimitGame.allocations α →
        Incognita.StochasticBandits.LimitGame.invariantLikelihood (g + fun _ ↦ c) u ω =
          Incognita.StochasticBandits.LimitGame.invariantLikelihood g u ω := by
  have := hQ.isLimitPolicy.isProbabilityMeasure
  have hle := fun u ↦ (invariantFiltration α).le u
  have hmJ := fun u ↦ measurable_invariantLikelihood_invariantFiltration g u
  have hm := fun u ↦ (hmJ u).mono (hle u) le_rfl
  have hnn : ∀ u, 0 ≤ᵐ[Q] invariantLikelihood g u := fun u ↦
    Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  have hint : ∀ u, 0 < u → Integrable (invariantLikelihood g u) Q := fun u hu ↦
    ⟨(hm u).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (hnn u), lintegral_invariantLikelihood hQ g hu]
      exact ENNReal.one_lt_top⟩
  refine ⟨fun u hu ↦ ⟨(hmJ u).stronglyMeasurable, hint u hu, ?_, fun v huv ↦ ?_⟩, fun ω ↦ ?_,
    fun u hu ↦ ?_, fun c u hu ω hω ↦ invariantLikelihood_add_const hu hω g c⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (hnn u) (hm u).aestronglyMeasurable,
      lintegral_invariantLikelihood hQ g hu, ENNReal.toReal_one]
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (hle u) (hint v (hu.trans_le huv))
      (fun _ _ _ ↦ (hint u hu).integrableOn) (fun A hA _ ↦ ?_)
      (hmJ u).stronglyMeasurable.aestronglyMeasurable).symm
    rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (hnn u))
        (hm u).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (hnn v))
        (hm v).aestronglyMeasurable,
      setLIntegral_invariantLikelihood hQ g hu huv hA]
  · have hinv : ContinuousOn (fun u : I ↦ (u : ℝ)⁻¹) (Set.Ioi 0) :=
      continuous_subtypeVal.continuousOn.inv₀ fun u hu ↦ (unitInterval.coe_pos.2 hu).ne'
    unfold invariantLikelihood empiricalMean
    fun_prop
  · calc ∫⁻ ω, ENNReal.ofReal (invariantLikelihood g u ω) ^ 2 ∂Q
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, g k ^ 2)) *
            ENNReal.ofReal (invariantLikelihood (fun k ↦ 2 * g k) u ω) ∂Q := by
          refine lintegral_mono_ae (hQ.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_)
          rw [← ENNReal.ofReal_pow (p := invariantLikelihood g u ω) (Real.exp_nonneg _),
            ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (invariantLikelihood_sq_le hω.2 g)
      _ = _ := by
          have h2 : Measurable fun ω ↦ ENNReal.ofReal (invariantLikelihood (fun k ↦ 2 * g k) u ω) :=
            ENNReal.measurable_ofReal.comp
              ((measurable_invariantLikelihood_invariantFiltration _ u).mono (hle u) le_rfl)
          rw [lintegral_const_mul _ h2, lintegral_invariantLikelihood hQ _ hu, mul_one]

end Incognita.P017
