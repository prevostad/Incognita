/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.SeveralSources
public import Incognita.TransferBandits.UnitDrift

/-! # P016, lem:alt-several: an alternative for all sources

[INC-P016, Lemma (lem:alt-several)]. In the setting of thm:several (`K ≥ 2` arms, `m ≥ 1` sources,
bounds `L^{(i)}_k > 0`, `I` one of the four classes of def:drift, `(ν, ν') ∈ I`, `a` a suboptimal
arm, `𝒦_a = 𝒦_inf(ν_a, μ⋆)` and `𝒦^{(i)}_a = 𝒦_inf(ν^{(i)}_a, μ⋆ - L^{(i)}_a)`), assume `μ⋆ < 1`
and let `η > 0`. There is `(ν̃, ν̃') ∈ I` that differs from `(ν, ν')` only in the laws of the arm
`a`, with `m(ν̃_a) > μ⋆`, `KL(ν_a, ν̃_a) ≤ 𝒦_a + η`, and, for every source `i`,
`KL(ν^{(i)}_a, ν̃^{(i)}_a) ≤ 𝒦^{(i)}_a + η`, and `ν̃^{(i)}_a = ν^{(i)}_a` if
`m(ν^{(i)}_a) > μ⋆ - L^{(i)}_a`.

Form: the source `i` of the arm `k` is the index `(k, i) : α × Fin m`. The source strategy and the
learner of thm:several, and its tightness hypothesis, do not enter the lemma and are left out.
`𝒦_inf` is LMLExplore's `kInfUpper` over the laws on `[0, 1]`, which takes the laws as
`ProbabilityMeasure`: `P = ν_a` and `P' i = ν^{(i)}_a`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P016

/-- [INC-P016, Lemma `lem:alt-several`] If `μ⋆ < 1`, an instance of the class that differs from
`(ν, ν')` only at the suboptimal arm `a` makes `a` the best arm, at a cost of at most `𝒦_a + η` for
the target law and `𝒦^{(i)}_a + η` for the source `i`, whose law is unchanged if
`m(ν^{(i)}_a) > μ⋆ - L^{(i)}_a`. -/
theorem several_sources_alternative {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m)
    {L : α × Fin m → ℝ} (hL : ∀ j, 0 < L j) {I : Set (Kernel α ℝ × Kernel (α × Fin m) ℝ)}
    (hI : I = severalSourceClass meanBand L ∨ I = severalSourceClass strictMeanBand L ∨
      I = severalSourceClass oneSidedMeanBand L ∨ I = severalSourceClass strictOneSidedMeanBand L)
    {ν : Kernel α ℝ} {ν' : Kernel (α × Fin m) ℝ} (hνν' : (ν, ν') ∈ I) {a : α}
    (ha : (ν a)[id] < bestMean ν) {P : ProbabilityMeasure ℝ} (hP : (P : Measure ℝ) = ν a)
    {P' : Fin m → ProbabilityMeasure ℝ} (hP' : ∀ i, (P' i : Measure ℝ) = ν' (a, i))
    (hμ : bestMean ν < 1) {η : ℝ} (hη : 0 < η) :
    ∃ (νt : Kernel α ℝ) (νt' : Kernel (α × Fin m) ℝ), (νt, νt') ∈ I ∧
      (∀ k, k ≠ a → νt k = ν k) ∧ (∀ k, k ≠ a → ∀ i, νt' (k, i) = ν' (k, i)) ∧
      bestMean ν < (νt a)[id] ∧
      klDiv (ν a) (νt a) ≤ kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν) + ENNReal.ofReal η ∧
      ∀ i, klDiv (ν' (a, i)) (νt' (a, i)) ≤
          kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])
            (P' i) (bestMean ν - L (a, i)) + ENNReal.ofReal η ∧
        (bestMean ν - L (a, i) < (ν' (a, i))[id] → νt' (a, i) = ν' (a, i)) := by
  sorry

end Incognita.Statements.P016
