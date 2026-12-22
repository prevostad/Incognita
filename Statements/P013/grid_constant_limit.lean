/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitGridConstant

/-! # P013, thm:main (iii): the constants on the grids

[INC-P013, Theorem (thm:main), item (iii)]. For an arm with `μ_a < μ⋆`, every `c ≥ 0`, `M ≥ 1` and
multiple `M'` of `M`, `D_a(c) ≤ D^(M')_a(c) ≤ D^(M)_a(c)`, and `D^(M)_a(c) → D_a(c)` as `M → ∞`. In
particular `𝒦^(M)_a ≤ 𝒦^(M')_a ≤ 𝒦_inf(ν_a, μ⋆)` and `𝒦^(M)_a → 𝒦_inf(ν_a, μ⋆)`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a > 0` and `μ = μ⋆ > μ_a`, so the statement is about them. A best mean
satisfies `μ ≤ 1`. The theorem also assumes `d(ν_{i⋆}, ν'_{i⋆}) < L_{i⋆}` for an optimal arm `i⋆`;
item (iii) does not involve `i⋆`, and for all `P`, `P'`, `l`, `μ` as here some instance has these
data and such an arm (`ν_{i⋆} = ν'_{i⋆} = δ_μ`), so dropping it changes nothing. Items (i) and (ii),
on the learner, are other statements. `K` names `𝒦_inf(ν_a, μ⋆)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Theorem `thm:main`(iii)] The constant on the grid decreases to `D_a(c)` along
multiples and tends to it as `M → ∞`; `𝒦^(M)_a` increases to `𝒦_inf(ν_a, μ⋆)`. -/
theorem grid_constant_limit {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ) :
    (∀ c : ℝ, 0 ≤ c →
      (∀ M M' : ℕ, 1 ≤ M → 1 ≤ M' → M ∣ M' →
        unitDriftConstant 𝓕 l P P' μ c ≤ unitGridDriftConstant M' 𝓕 l P P' μ c ∧
        unitGridDriftConstant M' 𝓕 l P P' μ c ≤ unitGridDriftConstant M 𝓕 l P P' μ c) ∧
      Tendsto (fun M : ℕ ↦ unitGridDriftConstant M 𝓕 l P P' μ c) atTop
        (𝓝 (unitDriftConstant 𝓕 l P P' μ c))) ∧
    (∀ M M' : ℕ, 1 ≤ M → 1 ≤ M' → M ∣ M' →
      unitGridKs M P μ ≤ unitGridKs M' P μ ∧ unitGridKs M' P μ ≤ K) ∧
    Tendsto (fun M : ℕ ↦ unitGridKs M P μ) atTop (𝓝 K) := by
  sorry

end Incognita.Statements.P013
