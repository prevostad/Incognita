/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.Identification.Task.RealLaws
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.Basic

/-! # P016, lem:lln: a uniform law of large numbers for log-likelihood ratios

[INC-P016, Lemma (lem:lln)]. Let `P, Q` be laws on `[0, 1]` with `κ = KL(P, Q) < ∞`, let
`ξ_1, ξ_2, …` be i.i.d. of law `P`, and let `B, η > 0`. The probability that
`∑_{i ≤ s} log (dP/dQ)(ξ_i) ≤ κ s + η log T` for every `1 ≤ s ≤ B log T` tends to `1` as `T → ∞`.

Form: the variables are indexed from `0`, on any probability space; `log (dP/dQ)` is Mathlib's
`llr`; `κ` is `(klDiv P Q).toReal`, exact since the divergence is finite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Identification

open scoped ENNReal Topology

namespace Incognita.Statements.P016

/-- [INC-P016, Lemma `lem:lln`] With probability tending to `1`, the log-likelihood ratios of the
first `s` samples exceed `κ s` by at most `η log T`, for all `1 ≤ s ≤ B log T` at once. -/
theorem uniform_lln {P Q : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws)
    (hQ : Q ∈ unitIntervalLaws) (hκ : klDiv (P : Measure ℝ) Q < ∞)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hlaw : ∀ i, μ.map (ξ i) = P)
    (hind : iIndepFun ξ μ) {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    Tendsto (fun T : ℕ ↦ μ {ω | ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ B * Real.log T →
        ∑ i ∈ Finset.range s, llr (P : Measure ℝ) Q (ξ i ω) ≤
          (klDiv (P : Measure ℝ) Q).toReal * s + η * Real.log T})
      atTop (𝓝 1) := by
  sorry

end Incognita.Statements.P016
