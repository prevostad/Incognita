/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitRounding

/-! # P013, lem:rounding: means, contraction, nested grids and closeness

[INC-P013, Lemma (lem:rounding)]. For `M ≥ 1` and laws `P, Q` on `[0, 1]`: (a) `ρ_M(x, ·)` has mean
`x`, hence `m(P ρ_M) = m(P)`; (b) `d(P ρ_M, Q ρ_M) ≤ d(P, Q)` for the four distances and
`KL(P ρ_M, Q ρ_M) ≤ KL(P, Q)`; (c) `(P ρ_{M'}) ρ_M = P ρ_M` if `M` divides `M'`; (d)
`W₁(P ρ_M, P) ≤ 1/M`, so `P ρ_M → P` weakly as `M → ∞`.

Form: the kernel `ρ_M(x, ·)` is `roundLaw M (Measure.dirac x)`; "for each of the four distances" is
`∀ 𝓕 ∈ unitDistanceClasses`; weak convergence is that of Mathlib's `ProbabilityMeasure ℝ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:rounding`(a); Lemma `lem:rounding`(b); Lemma `lem:rounding`(c);
Lemma `lem:rounding`(d)] The rounding keeps the means, contracts the four distances and the
divergence, is compatible with nested grids, and moves a law by at most `1/M` in `W₁`. -/
theorem rounding {P Q : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws)
    (hQ : Q ∈ unitIntervalLaws) :
    (∀ M : ℕ, 1 ≤ M →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ y, y ∂(roundLaw M (Measure.dirac x)) = x) ∧
      (roundLaw M (P : Measure ℝ))[id] = (P : Measure ℝ)[id] ∧
      (∀ 𝓕 ∈ unitDistanceClasses, unitIpm 𝓕 (roundLaw M P) (roundLaw M Q) ≤ unitIpm 𝓕 P Q) ∧
      klDiv (roundLaw M P) (roundLaw M Q) ≤ klDiv (P : Measure ℝ) Q ∧
      (∀ M' : ℕ, 1 ≤ M' → M ∣ M' → roundLaw M (roundLaw M' P) = roundLaw M P) ∧
      unitIpm unitW1Class (roundLaw M P) P ≤ 1 / (M : ℝ)) ∧
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun M : ℕ ↦ ⟨roundLaw M P, isProbabilityMeasure_roundLaw M P⟩) atTop (𝓝 P) := by
  sorry

end Incognita.Statements.P013
