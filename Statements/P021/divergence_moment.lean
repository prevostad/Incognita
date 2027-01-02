/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P021, lem:moment: an exponential moment of order larger than one

[INC-P021, Lemma (lem:moment)]. Let `P` be a law on `[0, 1]`, let `P̂_n` be the empirical law of the
first `n` terms of an i.i.d. sequence of law `P`, and let `ε ∈ (0, 1/2]`. Let
`ρ_ε = ε² / log (1/ε)` and `C_ε = 1 + ε⁻² (1 + 2/ρ_ε)`. Then
`E[exp ((1 + ρ_ε/2) sup_{n ≥ 1} n 𝒦_inf(P̂_n, (m(P) - ε)_+))] ≤ C_ε`.

Form: that of `Incognita.Statements.P021.true_mean_evidence` for the i.i.d. sequence. `ρ_ε` and
`C_ε` are the reals `r` and `C` given by `hr` and `hC`. The supremum is in `ℝ≥0∞`, its exponential
is Mathlib's `EReal.exp`, with `exp ∞ = ∞`, and the expectation is a lower integral: nothing has a
junk value, and the bound contains the finiteness of the supremum, almost surely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal

namespace Incognita.Statements.P021

/-- [INC-P021, Lemma `lem:moment`] **An exponential moment of order larger than one**: at a level
`ε` below the true mean, the largest empirical evidence over all the sample sizes has an exponential
moment of order `1 + ρ_ε/2`, at most `C_ε`. -/
theorem divergence_moment {P : Measure ℝ} (hP : P ∈ unitLaws) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ n, HasLaw (X n) P μ)
    (hind : iIndepFun X μ) {ε r C : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hr : r = ε ^ 2 / Real.log (1 / ε)) (hC : C = 1 + (ε ^ 2)⁻¹ * (1 + 2 / r)) :
    ∫⁻ ω, EReal.exp (((1 + r / 2 : ℝ) : EReal) *
        ((⨆ n : ℕ, ⨆ _ : 1 ≤ n, (n : ℝ≥0∞) * dInf unitLaws
          ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)) (max (P[id] - ε) 0) :
            ℝ≥0∞) : EReal)) ∂μ ≤
      ENNReal.ofReal C := by
  sorry

end Incognita.Statements.P021
