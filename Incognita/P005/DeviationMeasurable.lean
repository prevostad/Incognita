/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.TermC

/-! # P005, Theorem `thm:deviation`, last sentence: the events are measurable

Proof of the frozen statement `Incognita.Statements.P005.deviation_measurableSet` ([INC-P005,
Theorem `thm:deviation`], "the events are measurable"), as in the paper: by `lem:index`(i)
(`kinf_empirical_usc`, through `measurable_dInf_empirical_range`), `𝒦` of the empirical law of
`n ≥ 1` samples is a measurable function of the samples; the first event of (i) is a countable
union over `n`.

The proof uses neither the class, nor the law, nor the independence of the samples: these
hypotheses are those of the theorem, and the frozen statement is marked `nolint unusedArguments`,
its signature being fixed. -/

@[expose] public section

namespace Incognita.P005

open Incognita.StochasticBandits

/-- [INC-P005, Theorem `thm:deviation`, last sentence: "the events are measurable"] For independent
random variables `X_1, X_2, …` of law `P ∈ 𝓗_κ`, `κ > 1`, the two events of (i) and the event of
(ii) are measurable. The hypotheses on `P`, on the law of the `X_n` and on their independence are
not used. -/
@[nolint unusedArguments]
theorem deviation_measurableSet {κ : ℝ} (hκ : 1 < κ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {P : MeasureTheory.Measure ℝ}
    (_hP : P ∈ Incognita.StochasticBandits.kurtosisLaws κ)
    {X : ℕ → Ω → ℝ} (hXm : ∀ n, Measurable (X n))
    (_hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ) (_hind : ProbabilityTheory.iIndepFun X ℙ) :
    (∀ x : ℝ, 0 ≤ x →
      MeasurableSet {ω | ∃ n : ℕ, 1 ≤ n ∧
        ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1)) ≤
          (n : ENNReal) * LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
            (∫ y, id y ∂P)}) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
        MeasurableSet {ω | ENNReal.ofReal x ≤
          (n : ENNReal) * LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
            (∫ y, id y ∂P)}) ∧
      ∀ μ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 1 ≤ n →
        MeasurableSet {ω | LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
            (μ - δ) + ENNReal.ofReal ε ≤
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ} := by
  have hd (n : ℕ) (hn : 1 ≤ n) (μ : ℝ) : Measurable fun ω ↦ LMLExplore.Bandits.dInf
      (kurtosisLaws κ) ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n,
        MeasureTheory.Measure.dirac (X l ω)) μ :=
    (measurable_dInf_empirical_range hκ hn μ).comp (Measurable.of_eval hXm)
  have hlevel (n : ℕ) (hn : 1 ≤ n) (x : ℝ) : MeasurableSet {ω | ENNReal.ofReal x ≤
      (n : ENNReal) * LMLExplore.Bandits.dInf (kurtosisLaws κ) ((n : ENNReal)⁻¹ •
        ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω)) (∫ y, id y ∂P)} :=
    measurableSet_le measurable_const ((hd n hn _).const_mul _)
  refine ⟨fun x _ ↦ ?_, hlevel, fun μ ε _ δ _ n hn ↦
    measurableSet_le ((hd n hn _).add_const _) measurable_const⟩
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun n ↦ ?_
  by_cases hn : 1 ≤ n
  · simpa only [hn, true_and] using hlevel n hn _
  · simp [hn]

end Incognita.P005
