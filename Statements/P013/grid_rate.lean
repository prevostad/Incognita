/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitGridConstant

/-! # P013, prop:rate: price of the grid for `W₁` and the mean gap

[INC-P013, Proposition (prop:rate)]. Let `d` be `W₁` or the mean gap, `μ_a < μ⋆ < 1` and
`d(ν_a, ν'_a) < L_a`. With `g_a = L_a - d(ν_a, ν'_a)`, `ε_M = (1/M) (2/g_a + (1 + 2/g_a)/(1 - μ⋆))`
and `η_M = log (1/(1 - ε_M))`: for every `M ≥ 1` with `ε_M < 1` and `η_M < 𝒦_inf(ν_a, μ⋆)`, and
every `c ≥ 0`, `D_a(c) ≤ D^(M)_a(c) ≤ D_a(c) + η_M (D_a(c) + c) / (𝒦_inf(ν_a, μ⋆) - η_M)`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a`, `l = L_a` and `μ = μ⋆ > μ_a`, so the
statement is about them; `L_a > 0` follows from `d(ν_a, ν'_a) < L_a`. `g`, `ε`, `η`, `K` name `g_a`,
`ε_M`, `η_M`, `𝒦_inf(ν_a, μ⋆)` (LMLExplore's `kInfUpper`, finite by lem:projection, so `K.toReal` is
its value).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Proposition `prop:rate`] For `W₁` and the mean gap, the constant on the grid exceeds
`D_a(c)` by at most an explicit quantity of order `1/M`. -/
theorem grid_rate {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 = unitW1Class ∨ 𝓕 = unitMeanClass) {l : ℝ}
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) (hd : unitIpm 𝓕 P P' < l) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ)
    {M : ℕ} (hM : 1 ≤ M) {g ε η : ℝ} (hg : g = l - unitIpm 𝓕 P P')
    (hε : ε = 1 / (M : ℝ) * (2 / g + (1 + 2 / g) / (1 - μ))) (hη : η = Real.log (1 / (1 - ε)))
    (hε1 : ε < 1) (hηK : η < K.toReal) {c : ℝ} (hc : 0 ≤ c) :
    unitDriftConstant 𝓕 l P P' μ c ≤ unitGridDriftConstant M 𝓕 l P P' μ c ∧
      unitGridDriftConstant M 𝓕 l P P' μ c ≤ unitDriftConstant 𝓕 l P P' μ c +
        η * (unitDriftConstant 𝓕 l P P' μ c + c) / (K.toReal - η) := by
  sorry

end Incognita.Statements.P013
