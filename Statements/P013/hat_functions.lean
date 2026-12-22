/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitRounding

/-! # P013, lem:hat: the hat functions of the grid

[INC-P013, Lemma (lem:hat)]. With `φ_i(x) = (1 - |M x - i|)_+`: `ρ_M(x, {i/M}) = φ_i(x)`; for every
bounded measurable `f`, `(ρ_M f)(x) = ∑_i φ_i(x) f(i/M)` is the piecewise linear interpolation of
`f` at the grid points, and `∫ f d(P ρ_M) = ∫ ρ_M f dP`.

Form: the kernel `ρ_M(x, ·)` is `roundLaw M (Measure.dirac x)`. `f` is a measurable function on `ℝ`,
bounded on `[0, 1]`. "Piecewise linear interpolation" is the third claim: at `(i + θ)/M`,
`θ ∈ [0, 1]`, `ρ_M f` is `(1 - θ) f(i/M) + θ f((i+1)/M)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:hat`] The rounding kernel is given by the hat functions of the grid, and
it maps `f` to its piecewise linear interpolation at the grid points. -/
theorem hat_functions {M : ℕ} (hM : 1 ≤ M) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i ≤ M, roundLaw M (Measure.dirac x) {(i : ℝ) / M} =
      ENNReal.ofReal (max (1 - |(M : ℝ) * x - i|) 0)) ∧
    ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ C) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ y, f y ∂(roundLaw M (Measure.dirac x)) =
        ∑ i ∈ Finset.range (M + 1), max (1 - |(M : ℝ) * x - i|) 0 * f ((i : ℝ) / M)) ∧
      (∀ i < M, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ∫ y, f y ∂(roundLaw M (Measure.dirac (((i : ℝ) + θ) / M))) =
          (1 - θ) * f ((i : ℝ) / M) + θ * f (((i : ℝ) + 1) / M)) ∧
      ∀ P ∈ unitIntervalLaws, ∫ y, f y ∂(roundLaw M (P : Measure ℝ)) =
        ∫ x, ∫ y, f y ∂(roundLaw M (Measure.dirac x)) ∂(P : Measure ℝ) := by
  sorry

end Incognita.Statements.P013
