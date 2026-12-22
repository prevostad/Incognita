/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, lem:lsc-unit: lower semicontinuity of the programme

[INC-P013, Lemma (lem:lsc-unit)]. Let `x ≥ 0`. The function `Ψ_x(r, r', β, μ)`, the infimum of
`x KL(r, q) + β KL(r', q')` over the pairs of laws with `m(q) ≥ μ` and `d(q, q') ≤ L_a`, is lower
semicontinuous on `𝒫 × 𝒫 × [0, ∞) × ℝ` (weak topology), and so is `(r, μ) ↦ 𝒦_inf(r, μ)` on `𝒫 × ℝ`;
`Ψ_x(ν_a, ν'_a, c, μ⋆) = J_a(x, c)` and `𝒦_inf(r, μ) = Ψ_1(r, r, 0, μ)`. If `g` is one of these
functions and `ℓ < g(z₀)`, then `g > ℓ` at all points whose laws are within `ϱ` of those of `z₀` in
`W₁` and whose real components are within `ϱ`, for some `ϱ > 0`.

Form: `Ψ_x(r, r', β, μ)` is `unitProgramme 𝓕 l r r' μ x β`, with `l = L_a > 0`, so the identity
`Ψ_x(ν_a, ν'_a, c, μ⋆) = J_a(x, c)` is the definition of `unitProgramme` and is not repeated. `Kinf`
names `𝒦_inf`, LMLExplore's `kInfUpper` over `unitIntervalLaws`. Values and the level `ℓ` are in
`ℝ≥0∞` (for a real `ℓ < 0` the last claim is trivial).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:lsc-unit`] The programme and `𝒦_inf` are lower semicontinuous in the laws
(weak topology), the weight of the source and the level, with neighbourhoods in `W₁`. -/
theorem programme_lsc {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {x : ℝ} (hx : 0 ≤ x) {Kinf : ProbabilityMeasure ℝ → ℝ → ℝ≥0∞}
    (hK : Kinf =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])) :
    LowerSemicontinuousOn (fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ × ℝ × ℝ ↦
        unitProgramme 𝓕 l z.1 z.2.1 z.2.2.2 x z.2.2.1)
      (unitIntervalLaws ×ˢ unitIntervalLaws ×ˢ Set.Ici 0 ×ˢ Set.univ) ∧
    LowerSemicontinuousOn (fun z : ProbabilityMeasure ℝ × ℝ ↦ Kinf z.1 z.2)
      (unitIntervalLaws ×ˢ Set.univ) ∧
    (∀ r ∈ unitIntervalLaws, ∀ μ : ℝ, Kinf r μ = unitProgramme 𝓕 l r r μ 1 0) ∧
    (∀ r₀ ∈ unitIntervalLaws, ∀ r₀' ∈ unitIntervalLaws, ∀ β₀ : ℝ, 0 ≤ β₀ → ∀ (μ₀ : ℝ) (ℓ : ℝ≥0∞),
      ℓ < unitProgramme 𝓕 l r₀ r₀' μ₀ x β₀ →
      ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ r ∈ unitIntervalLaws, ∀ r' ∈ unitIntervalLaws, ∀ β : ℝ, 0 ≤ β → ∀ μ : ℝ,
        unitIpm unitW1Class r r₀ ≤ ϱ → unitIpm unitW1Class r' r₀' ≤ ϱ → |β - β₀| ≤ ϱ →
        |μ - μ₀| ≤ ϱ → ℓ < unitProgramme 𝓕 l r r' μ x β) ∧
    ∀ r₀ ∈ unitIntervalLaws, ∀ (μ₀ : ℝ) (ℓ : ℝ≥0∞), ℓ < Kinf r₀ μ₀ →
      ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ r ∈ unitIntervalLaws, ∀ μ : ℝ,
        unitIpm unitW1Class r r₀ ≤ ϱ → |μ - μ₀| ≤ ϱ → ℓ < Kinf r μ := by
  sorry

end Incognita.Statements.P013
