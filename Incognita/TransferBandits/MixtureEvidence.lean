/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.ExchangeRate
public import Incognita.TransferBandits.EvidenceSchedule

/-! # The prior evidence of arbitrary prior data, for a finite class

The prior evidence of [INC-P018, thm:finite (ii)] (paper `P018-structured-prior-data`): when the
set `Θ` of the parameters is finite, any prior data give against each `ϑ` the logarithm of the mean,
over the parameters `ϑ'`, of the likelihood ratios of `ϑ'` to `ϑ`.

## Conventions

* The likelihood ratios are the exponentials of `priorLogRatio` [INC-P016, prop:general], in
  `[0, ∞]`, with the value `∞` on the singular part. The ratio of `ϑ` to itself is `1` at every
  value of the prior data, as in the paper.

## Main definitions and statements

* `mixtureEvidence P z ϑ`; `isPriorEvidence_mixtureEvidence`: it is a prior evidence.
-/

@[expose] public section

open MeasureTheory Incognita.P016

open scoped ENNReal

namespace Incognita.TransferBandits

variable {Θ 𝒵 : Type*} [Fintype Θ] [MeasurableSpace 𝒵]

open Classical in
/-- The **mixture evidence** `𝔾(ϑ) = log (|Θ|⁻¹ ∑_{ϑ'} (dP_{ϑ'}/dP_ϑ)(z))` against `ϑ` of the value
`z` of prior data of law `P ϑ` under `ϑ`, for a finite `Θ` [INC-P018, thm:finite (ii)]. The
densities are `∞` on the singular part, and that of `P ϑ` with respect to itself is `1`. -/
noncomputable def mixtureEvidence (P : Θ → Measure 𝒵) (z : 𝒵) (ϑ : Θ) : EReal :=
  ENNReal.log ((Fintype.card Θ : ℝ≥0∞)⁻¹ *
    ∑ ϑ', if ϑ' = ϑ then 1 else EReal.exp (priorLogRatio (P ϑ') (P ϑ) z))

omit [Fintype Θ] in
/-- The likelihood ratio of `P` to `P'` has an integral of at most `1` under `P'`. -/
lemma lintegral_exp_priorLogRatio_le (P P' : Measure 𝒵) [IsProbabilityMeasure P] :
    ∫⁻ z, EReal.exp (priorLogRatio P P' z) ∂P' ≤ 1 := by
  have h0 := (Measure.mutuallySingular_singularPart P P').measure_compl_nullSet
  calc ∫⁻ z, EReal.exp (priorLogRatio P P' z) ∂P' = ∫⁻ z, P.rnDeriv P' z ∂P' := by
        refine lintegral_congr_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
        simp only [priorLogRatio, Set.notMem_compl_iff.1 hz, ite_true, ENNReal.exp_log]
    _ ≤ P Set.univ := Measure.lintegral_rnDeriv_le
    _ = 1 := measure_univ

/-- The mixture evidence is a prior evidence [INC-P018, thm:finite (ii)]. -/
lemma isPriorEvidence_mixtureEvidence (P : Θ → Measure 𝒵) [∀ ϑ, IsProbabilityMeasure (P ϑ)] :
    IsPriorEvidence P (mixtureEvidence P) := by
  classical
  have hm (ϑ ϑ' : Θ) : Measurable fun z ↦
      if ϑ' = ϑ then 1 else EReal.exp (priorLogRatio (P ϑ') (P ϑ) z) := by
    split_ifs
    · exact measurable_const
    · exact EReal.measurable_exp.comp (measurable_priorLogRatio _ _)
  refine ⟨fun ϑ ↦ ENNReal.measurable_log.comp
    ((Finset.measurable_sum _ fun ϑ' _ ↦ hm ϑ ϑ').const_mul _), fun ϑ ↦ ?_, fun z ↦ ?_,
    Or.inl inferInstance⟩
  · have hcard : (Fintype.card Θ : ℝ≥0∞) ≠ 0 := by
      have : Nonempty Θ := ⟨ϑ⟩
      exact_mod_cast Fintype.card_ne_zero
    simp only [mixtureEvidence, ENNReal.exp_log]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun ϑ' _ ↦ hm ϑ ϑ'),
      lintegral_finsetSum _ fun ϑ' _ ↦ hm ϑ ϑ']
    calc (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ ϑ', ∫⁻ z,
          (if ϑ' = ϑ then 1 else EReal.exp (priorLogRatio (P ϑ') (P ϑ) z)) ∂(P ϑ)
        ≤ (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ _ϑ' : Θ, 1 := by
          gcongr with ϑ'
          split_ifs
          · simp
          · exact lintegral_exp_priorLogRatio_le _ _
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_one]
          exact ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _)
  · refine ne_bot_of_le_ne_bot (b := ENNReal.log (Fintype.card Θ : ℝ≥0∞)⁻¹) (by simp)
      (le_iInf fun ϑ ↦ ENNReal.log_monotone (le_mul_of_one_le_right zero_le ?_))
    exact (by simp : (1 : ℝ≥0∞) ≤ if ϑ = ϑ then 1 else _).trans (Finset.single_le_sum
      (f := fun ϑ' ↦ if ϑ' = ϑ then 1 else EReal.exp (priorLogRatio (P ϑ') (P ϑ) z))
      (fun _ _ ↦ zero_le) (Finset.mem_univ ϑ))

end Incognita.TransferBandits
