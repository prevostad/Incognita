/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P021, lem:uniform: evidence against the true mean

[INC-P021, Lemma (lem:uniform)]. Let `P` be a law on `[0, 1]` with `m(P) ∈ (0, 1)`, and let `P̂_n`
be the empirical law of the first `n` terms of an i.i.d. sequence of law `P`. For every `u ≥ 0`,
`ℙ(∃ n ≥ 1 : n 𝒦_inf(P̂_n, m(P)) > u + log (n + 1)) ≤ e^{-u}`.

Form: that of `Incognita.Statements.P004.kinf_time_uniform`, its version on the laws on `(-∞, 1]`.
The sequence `X` is on any probability space, each `X n` of law `P` (`HasLaw`) and the family
independent; the paper's `X_1, …, X_n` are `X 0, …, X (n - 1)`, and
`P̂_n = n⁻¹ • ∑_{l < n} δ_{X l}`. The evidence `n 𝒦_inf` is in `ℝ≥0∞`. `𝒦_inf` is an infimum over
the laws of mean `> μ`, equal to the paper's for the levels `μ < 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal

namespace Incognita.Statements.P021

/-- [INC-P021, Lemma `lem:uniform`] **Evidence against the true mean**: with probability at least
`1 - e^{-u}`, the empirical evidence `n 𝒦_inf(P̂_n, m(P))` against the true mean is at most
`u + log (n + 1)` for all the sample sizes at once. -/
theorem true_mean_evidence {P : Measure ℝ} (hP : P ∈ unitLaws) (hm : P[id] ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, HasLaw (X n) P μ) (hind : iIndepFun X μ) {u : ℝ} (hu : 0 ≤ u) :
    μ {ω | ∃ n : ℕ, 1 ≤ n ∧ ENNReal.ofReal (u + Real.log (n + 1)) <
        n * dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)) P[id]} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  sorry

end Incognita.Statements.P021
