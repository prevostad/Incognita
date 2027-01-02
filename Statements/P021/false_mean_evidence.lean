/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustRuns
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P021, lem:typical: evidence against false means

[INC-P021, Lemma (lem:typical)]. Let `P` be a law on `[0, 1]`, let `P̂_n` be the empirical law of
the first `n` terms of an i.i.d. sequence of law `P`, let `x ∈ [0, 1)` and `η > 0`, and let `τ` be
the supremum of the `n ≥ 1` for which there is `s ∈ [0, x]` with `𝒦_inf(P̂_n, s) < 𝒦_inf(P, s) - η`
(`τ = 0` if there is none). There are `C, g > 0` with `ℙ(τ ≥ n) ≤ C e^{-gn}` for every `n ≥ 1`. In
particular, `E[τ] < ∞`.

Form: that of `Incognita.Statements.P021.true_mean_evidence` for the i.i.d. sequence. `τ` is
`lastUnderestimate P x η`, in `ℕ∞`, read on the sequence `l ↦ X l ω`, and its expectation is a lower
integral in `ℝ≥0∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal

namespace Incognita.Statements.P021

/-- [INC-P021, Lemma `lem:typical`] **Evidence against false means**: the last sample size at which
the empirical divergence is below the true one by more than `η`, at some level of `[0, x]`, has an
exponential tail; in particular its expectation is finite. -/
theorem false_mean_evidence {P : Measure ℝ} (hP : P ∈ unitLaws) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ n, HasLaw (X n) P μ)
    (hind : iIndepFun X μ) {x η : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hη : 0 < η) :
    (∃ C g : ℝ, 0 < C ∧ 0 < g ∧ ∀ n : ℕ, 1 ≤ n →
      μ {ω | (n : ℕ∞) ≤ lastUnderestimate P x η fun l ↦ X l ω} ≤
        ENNReal.ofReal (C * Real.exp (-(g * n)))) ∧
    ∫⁻ ω, (lastUnderestimate P x η fun l ↦ X l ω : ℝ≥0∞) ∂μ < ∞ := by
  sorry

end Incognita.Statements.P021
