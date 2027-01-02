/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P021, lem:low: a low start

[INC-P021, Lemma (lem:low)]. Let `P_1` be a law on `[0, 1]` and `x ∈ (0, m(P_1))` with
`P_1([0, x)) > 0`, and let `ρ > 0` and `θ ∈ (0, 1)` be such that
`ρ 𝒦_inf(P, x) ≤ (1 - θ) KL(P, P_1)` for every law `P` on `[0, 1]` with `m(P) < x`. Let `P̂_n` be
the empirical law of the first `n` terms of an i.i.d. sequence of law `P_1`. Then
`E[exp (ρ sup_{n ≥ 1} n 𝒦_inf(P̂_n, x))] < ∞`.

Form: that of `Incognita.Statements.P021.divergence_moment` for the sequence, the supremum, its
exponential and its expectation. The hypothesis on `ρ` and `θ` is an inequality in `[0, ∞]`: it
holds when `KL(P, P_1) = ∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore.Bandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal

namespace Incognita.Statements.P021

/-- [INC-P021, Lemma `lem:low`] **A low start**: the largest empirical evidence that the mean of
`P₁` is below `x` has a finite exponential moment of each order `ρ` below the ratio of
`KL(P, P₁)` to `𝒦_inf(P, x)`. -/
theorem low_start {P₁ : Measure ℝ} (hP₁ : P₁ ∈ unitLaws) {x : ℝ} (hx : x ∈ Set.Ioo 0 P₁[id])
    (hlow : 0 < P₁ (Set.Ico 0 x)) {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hratio : ∀ P ∈ unitLaws, P[id] < x →
      ENNReal.ofReal ρ * dInf unitLaws P x ≤ ENNReal.ofReal (1 - θ) * klDiv P P₁)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, HasLaw (X n) P₁ μ) (hind : iIndepFun X μ) :
    ∫⁻ ω, EReal.exp ((ρ : EReal) *
        ((⨆ n : ℕ, ⨆ _ : 1 ≤ n, (n : ℝ≥0∞) * dInf unitLaws
          ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)) x : ℝ≥0∞) : EReal)) ∂μ <
      ∞ := by
  sorry

end Incognita.Statements.P021
