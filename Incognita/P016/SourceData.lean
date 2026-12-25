/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.StackChangeOfMeasure
public import Incognita.TransferBandits.Consistency
public import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # P016, lem:source-lr: the likelihood ratio of the source data

Proof of `Incognita.Statements.P016.source_likelihood_ratio` [INC-P016, Lemma `lem:source-lr`], from
the density of the law of the source data [INC-P003, lem:source-law]
(`sourceLaw_eq_withDensity_prod`): the logarithm of the product density is the sum of the
logarithms in `EReal` (`ENNReal.log_prod`), without hypotheses on the factors.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P016

/-- The logarithm of a product over the values of the source data, for functions `r j` of the values
of the stack `j`. -/
lemma log_prod_sourceData {ι : Type*} [Fintype ι] {N : SourceSpace ι → ι → ℕ}
    (r : ι → ℝ → ℝ≥0∞) (ω : SourceSpace ι) :
    ENNReal.log (∏ j, ∏ i ∈ Finset.range ((sourceData N ω).1 j), r j ((sourceData N ω).2 j i)) =
      ∑ j, ∑ i ∈ Finset.range (N ω j), ENNReal.log (r j (ω.2 j i)) := by
  rw [ENNReal.log_prod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.log_prod]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [sourceData] at hi ⊢
  rw [ite_eq_left (Finset.mem_range.1 hi)]

/-- [INC-P016, Lemma `lem:source-lr`] For a size rule, the log-likelihood ratio of the source data
is the sum of those of the samples received. The supports of the laws in `[0, 1]` and the instance
`MeasurableSingletonClass ι` of the frozen statement are not used. -/
@[nolint unusedArguments]
theorem source_likelihood_ratio {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ν' νt' : Kernel ι ℝ} (hν' : ν' ∈ unitBandits ι)
    (hνt' : νt' ∈ unitBandits ι) (hac : ∀ j, ν' j ≪ νt' j) {N : SourceSpace ι → ι → ℕ}
    (hN : IsSizeRule N) :
    sourceLaw ν' N ≪ sourceLaw νt' N ∧
    ∀ᵐ ω ∂(sourceMeasure νt'),
      ENNReal.log ((sourceLaw ν' N).rnDeriv (sourceLaw νt' N) (sourceData N ω)) =
        ∑ j, ∑ i ∈ Finset.range (N ω j), ENNReal.log ((ν' j).rnDeriv (νt' j) (ω.2 j i)) := by
  have := hν'.1
  have := hνt'.1
  obtain ⟨hDm, hlaw⟩ := sourceLaw_eq_withDensity_prod hN hac
  refine ⟨hlaw ▸ withDensity_absolutelyContinuous _ _, ?_⟩
  have h := Measure.rnDeriv_withDensity (sourceLaw νt' N) hDm
  rw [← hlaw] at h
  filter_upwards [ae_of_ae_map (measurable_sourceData hN.measurable).aemeasurable h] with ω hω
  rw [hω, log_prod_sourceData (fun j ↦ (ν' j).rnDeriv (νt' j))]

end Incognita.P016
