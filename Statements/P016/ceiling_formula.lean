/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CriticalArm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # P016, lem:ceiling: the ceiling in closed form

[INC-P016, Lemma (lem:ceiling)]. For `P ∈ 𝒫` and `l ≥ 0`, with `F_P(u) = P([0, u])`, the ceiling
`β(P, l) = sup {m(Q) : Q ∈ 𝒫, d(Q, P) ≤ l}` is `min (m(P) + l, 1)` for the mean gap and `W₁`, and
`1 - ∫_0^1 (F_P(u) - l)_+ du` for the total variation and the Kolmogorov distance (eq:ceiling). For
each of the four distances, `|β(P, l) - β(P', l)| ≤ W₁(P, P')` for `P, P' ∈ 𝒫` and `l ≥ 0`.

Form: `β(P, l)` is `unitCeiling 𝓕 l P`, `W₁` is `unitIpm unitW1Class` (the paper's supremum over the
`1`-Lipschitz functions from `[0, 1]` to `[0, 1]`), and `F_P(u)` is `P.real (Set.Icc 0 u)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Identification Incognita.TransferBandits

namespace Incognita.Statements.P016

/-- [INC-P016, Lemma `lem:ceiling`] The ceiling `β(P, l)` is `min (m(P) + l, 1)` for the mean gap
and `W₁`, and `1 - ∫_0^1 (P([0, u]) - l)_+ du` for the total variation and the Kolmogorov distance;
for the four distances it is `1`-Lipschitz in `P` for `W₁`. -/
theorem ceiling_formula :
    (∀ 𝓕 : Set (ℝ → ℝ), 𝓕 = unitMeanClass ∨ 𝓕 = unitW1Class →
      ∀ P : ProbabilityMeasure ℝ, P ∈ unitIntervalLaws → ∀ l : ℝ, 0 ≤ l →
        unitCeiling 𝓕 l P = min ((P : Measure ℝ)[id] + l) 1) ∧
    (∀ 𝓕 : Set (ℝ → ℝ), 𝓕 = unitTvClass ∨ 𝓕 = unitKsClass →
      ∀ P : ProbabilityMeasure ℝ, P ∈ unitIntervalLaws → ∀ l : ℝ, 0 ≤ l →
        unitCeiling 𝓕 l P =
          1 - ∫ u in (0 : ℝ)..1, max ((P : Measure ℝ).real (Set.Icc 0 u) - l) 0) ∧
    (∀ 𝓕 ∈ unitDistanceClasses, ∀ P P' : ProbabilityMeasure ℝ, P ∈ unitIntervalLaws →
      P' ∈ unitIntervalLaws → ∀ l : ℝ, 0 ≤ l →
        |unitCeiling 𝓕 l P - unitCeiling 𝓕 l P'| ≤ unitIpm unitW1Class P P') := by
  sorry

end Incognita.Statements.P016
