/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.ScalingCompact
public import LMLExplore.MeasureTheory.Measure.WithDensity

/-! # P017, `lem:scaling`(iii): the change of unit is continuous and exchanges the translations

The proof of the frozen statement `Incognita.Statements.P017.scaling_translate` [INC-P017, Lemma
`lem:scaling`(iii)]. The two identities use that the density `ℓ_{-c𝟙}(1)` of `𝒯_c Q` can be replaced
by `ℓ_{-c𝟙}(t)` against the `𝓕_t`-measurable functions, since the likelihood is a martingale
[INC-P001, Lemma `lem:g-like`]: `lintegral_likelihood_mul`, from
`Incognita.P001.trim_withDensity_likelihood`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Helpers

variable {α : Type*} [Fintype α]

/-- The likelihood at time `t` is `𝓕_t`-measurable. -/
lemma measurable_ofReal_likelihoodAt (h : α → ℝ) (t : I) :
    Measurable[filtration α t] fun ω : Omega α ↦ ENNReal.ofReal (likelihoodAt h t ω) :=
  ENNReal.measurable_ofReal.comp (stronglyMeasurable_comp_coord (g := fun p ↦
    Real.exp (∑ k, h k * p.1 k - (∑ k, h k ^ 2 * p.2 k) / 2)) (by fun_prop) t).measurable

/-- `E_Q[ℓ_h(1) G] = E_Q[ℓ_h(t) G]` for a limit policy `Q` and an `𝓕_t`-measurable `G ≥ 0`. -/
lemma lintegral_likelihood_mul [Nontrivial α] [DecidableEq α] {Q : Measure (Omega α)}
    (hQ : IsLimitPolicy α Q) (h : α → ℝ) (t : I) {G : Omega α → ℝ≥0∞}
    (hG : Measurable[filtration α t] G) :
    ∫⁻ ω, ENNReal.ofReal (likelihood α h ω) * G ω ∂Q =
      ∫⁻ ω, ENNReal.ofReal (likelihoodAt h t ω) * G ω ∂Q := by
  have hle := (filtration α).le t
  simp_rw [mul_comm _ (G _)]
  exact lintegral_mul_eq_lintegral_mul_of_forall_setLIntegral_eq hle
    (Incognita.P001.measurable_ofReal_likelihood h).aemeasurable
    ((measurable_ofReal_likelihoodAt h t).mono hle le_rfl).aemeasurable
    ((withDensity_trim_eq_withDensity_trim_iff hle).1
      (Incognita.P001.trim_withDensity_likelihood hQ h t)) hG

/-- The change of unit `t` of a path on `[0, 1]` reads the path up to time `t`. -/
lemma measurable_rescaleMap_unitDilation (t : I) :
    Measurable[filtration α t] (rescaleMap (α := α) (t : ℝ) (unitDilation t)) := by
  have hc : ∀ s : I, Measurable[filtration α t] fun ω : Omega α ↦
      (ω.1 (unitDilation t s), ω.2 (unitDilation t s)) := fun s ↦
    ((Filtration.stronglyAdapted_natural
      (fun r ↦ (measurable_coord α r).stronglyMeasurable) _).measurable).mono
      ((filtration α).mono (mul_le_of_le_one_right' unitInterval.le_one')) le_rfl
  have h1 : Measurable fun p : (α → ℝ) × (α → ℝ) ↦ (√(t : ℝ))⁻¹ • p.1 := by fun_prop
  have h2 : Measurable fun p : (α → ℝ) × (α → ℝ) ↦ (t : ℝ)⁻¹ • p.2 := by fun_prop
  refine Measurable.prodMk ?_ ?_
  · exact (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (filtration α t) _).2
      fun s ↦ h1.comp (hc s)
  · exact (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (filtration α t) _).2
      fun s ↦ h2.comp (hc s)

omit [Fintype α] in
/-- The change of unit `t` maps `x + c a` to `t^{-1/2} x + c √t t⁻¹ a`. -/
lemma rescaleMap_shiftMap {t : I} (ht : 0 < t) (c : ℝ) (ω : Omega α) :
    rescaleMap (t : ℝ) (unitDilation t) (shiftMap α c ω) =
      shiftMap α (c * √(t : ℝ)) (rescaleMap (t : ℝ) (unitDilation t) ω) := by
  have ht' : 0 < (t : ℝ) := unitInterval.coe_pos.2 ht
  have hs : (√(t : ℝ))⁻¹ = √(t : ℝ) * (t : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
  refine Prod.ext ?_ rfl
  ext s k
  simp only [rescaleMap, shiftMap, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
    ContinuousMap.add_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [hs]
  ring

/-- The likelihood at time `1` of the rescaled path, in the instance `-c √t 𝟙`, is the likelihood at
time `t` of the path, in the instance `-c 𝟙`. -/
lemma likelihood_rescaleMap {t : I} (ht : 0 < t) (c : ℝ) (ω : Omega α) :
    likelihood α (fun _ ↦ -(c * √(t : ℝ))) (rescaleMap (t : ℝ) (unitDilation t) ω) =
      likelihoodAt (fun _ ↦ -c) t ω := by
  have ht' : 0 < (t : ℝ) := unitInterval.coe_pos.2 ht
  have hs : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.2 ht').ne'
  have h1 : unitDilation t 1 = t := by simp [unitDilation]
  simp only [likelihood, likelihoodAt, rescaleMap, ContinuousMap.smul_apply,
    ContinuousMap.comp_apply, Pi.smul_apply, smul_eq_mul, h1, neg_sq, mul_pow, Real.sq_sqrt ht'.le]
  refine congrArg Real.exp (congrArg₂ _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    (congrArg (· / 2) (Finset.sum_congr rfl fun k _ ↦ ?_))) <;> field_simp

/-- `ℓ_{-c𝟙}(t) · (ℓ_{g + c𝟙}(t) ∘ Φ_c) = ℓ_g(t)`. -/
lemma likelihoodAt_mul_likelihoodAt_shiftMap (g : α → ℝ) (c : ℝ) (t : I) (ω : Omega α) :
    ENNReal.ofReal (likelihoodAt (fun _ ↦ -c) t ω) *
        ENNReal.ofReal (likelihoodAt (g + fun _ ↦ c) t (shiftMap α c ω)) =
      ENNReal.ofReal (likelihoodAt g t ω) := by
  simp only [likelihoodAt]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  simp only [shiftMap, ContinuousMap.add_apply, ContinuousMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end Helpers

/-- [INC-P017, Lemma `lem:scaling`(iii)] Let `t ∈ (0, 1]`. On `𝒲`, the map `Q ↦ Q^{[t]}` is weakly
continuous, and `(𝒯_c Q)^{[t]} = 𝒯_{c√t} Q^{[t]}` for every `c ∈ ℝ`. If `𝒯_c Q = Q`, then
`E_Q[ℓ_{g + c𝟙}(t) ψ] = E_Q[ℓ_g(t) ψ ∘ Φ_c]` for every `g ∈ ℝ^K` and every `𝓕_t`-measurable
`ψ ≥ 0`. -/
theorem scaling_translate
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {t : unitInterval} (ht : 0 < t) :
    (∃ R : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α) →
        MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α),
      (∀ Q, (R Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)) =
        Incognita.StochasticBandits.LimitGame.rescaleUnit α t Q) ∧
      ContinuousOn R {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
        (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))}) ∧
    ∀ (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)) (c : ℝ),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      Incognita.StochasticBandits.LimitGame.rescaleUnit α t
          (Incognita.StochasticBandits.LimitGame.translate α c Q) =
        Incognita.StochasticBandits.LimitGame.translate α (c * Real.sqrt (t : ℝ))
          (Incognita.StochasticBandits.LimitGame.rescaleUnit α t Q) ∧
      (Incognita.StochasticBandits.LimitGame.translate α c Q = Q →
        ∀ (g : α → ℝ) (ψ : Incognita.StochasticBandits.LimitGame.Omega α → ENNReal),
          @Measurable _ _ (Incognita.StochasticBandits.LimitGame.filtration α t) _ ψ →
          ∫⁻ ω, ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.likelihoodAt
              (g + fun _ ↦ c) t ω) * ψ ω ∂Q =
            ∫⁻ ω, ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.likelihoodAt g t ω) *
              ψ (Incognita.StochasticBandits.LimitGame.shiftMap α c ω) ∂Q) := by
  have hle := (filtration α).le t
  have hR := measurable_rescaleMap (α := α) (t : ℝ) (unitDilation t)
  refine ⟨⟨fun Q ↦ Q.map (rescaleMap (t : ℝ) (unitDilation t)), fun Q ↦ rfl,
    (ProbabilityMeasure.continuous_map (continuous_rescaleMap _ _)).continuousOn⟩,
    fun Q c hQ ↦ ⟨?_, fun hc g ψ hψ ↦ ?_⟩⟩
  · ext B hB
    have hS := measurable_shiftMap α (c * √(t : ℝ))
    -- the event `{Φ_{c√t}(ω^{[t]}) ∈ B}` is in `𝓕_t`
    set A : Set (Omega α) := rescaleMap (t : ℝ) (unitDilation t) ⁻¹'
      (shiftMap α (c * √(t : ℝ)) ⁻¹' B) with hA
    have hAm : MeasurableSet[filtration α t] A := measurable_rescaleMap_unitDilation t (hS hB)
    have hAc : shiftMap α c ⁻¹' (rescaleMap (t : ℝ) (unitDilation t) ⁻¹' B) = A := by
      ext ω
      simp only [hA, Set.mem_preimage, rescaleMap_shiftMap ht]
    have hG : Measurable[filtration α t] (A.indicator (1 : Omega α → ℝ≥0∞)) :=
      measurable_const.indicator hAm
    calc rescaleUnit α t (translate α c Q) B
        = ∫⁻ ω, ENNReal.ofReal (likelihood α (fun _ ↦ -c) ω) * A.indicator 1 ω ∂Q := by
          rw [rescaleUnit, Measure.map_apply hR hB,
            Incognita.P001.translate_apply c Q (hR hB), hAc]
          exact lintegral_congr fun ω ↦ by by_cases h : ω ∈ A <;> simp [h]
      _ = ∫⁻ ω, ENNReal.ofReal (likelihoodAt (fun _ ↦ -c) t ω) * A.indicator 1 ω ∂Q :=
          lintegral_likelihood_mul hQ _ t hG
      _ = translate α (c * √(t : ℝ)) (rescaleUnit α t Q) B := by
          rw [Incognita.P001.translate_apply _ _ hB, rescaleUnit, lintegral_map
            ((Incognita.P001.measurable_ofReal_likelihood _).indicator (hS hB)) hR]
          refine lintegral_congr fun ω ↦ ?_
          rw [← likelihood_rescaleMap ht]
          by_cases h : rescaleMap (t : ℝ) (unitDilation t) ω ∈ shiftMap α (c * √(t : ℝ)) ⁻¹' B
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ω ∈ A from h), Pi.one_apply,
              mul_one]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show ω ∉ A from h), mul_zero]
  · have hS := measurable_shiftMap α c
    have hSt : Measurable[filtration α t, filtration α t] (shiftMap α c) := fun A hA ↦
      measurableSet_preimage_of_coord
        (fun r hr ↦ Incognita.P001.measurable_coord_shiftMap c r t hr) hA
    have hF : Measurable[filtration α t] fun ω : Omega α ↦
        ENNReal.ofReal (likelihoodAt (g + fun _ ↦ c) t ω) * ψ ω :=
      (measurable_ofReal_likelihoodAt _ t).mul hψ
    have hFS := hF.comp hSt
    conv_lhs => rw [← hc, translate]
    rw [lintegral_map (hF.mono hle le_rfl) hS]
    refine (lintegral_withDensity_eq_lintegral_mul Q
      (Incognita.P001.measurable_ofReal_likelihood _) (hFS.mono hle le_rfl)).trans
      ((lintegral_likelihood_mul hQ _ t hFS).trans (lintegral_congr fun ω ↦ ?_))
    rw [Function.comp_apply, ← mul_assoc, likelihoodAt_mul_likelihoodAt_shiftMap]

end Incognita.P017
