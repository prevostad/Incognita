/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, prop:splitting (c): strict coupling for total variation

[INC-P013, Proposition (prop:splitting), item (c)]. Let `d = TV`, `μ_a < μ⋆ < 1`, `L_a ∈ (0, 1)`,
`Λ_TV = inf {KL(ν'_a, Q') : (Q, Q') ∈ 𝒫², m(Q) ≥ μ⋆, TV(Q, Q') ≤ L_a}` and
`m^TV = inf_{t ∈ [0,1]} {(1 - t) L_a + ∫ max(y, t) dν'_a(y)}`. If `TV(Q⋆_a, ν'_a) > L_a` and
`m^TV ≥ μ⋆`, then `Λ_TV = 0` and, for every `c > 0`,
`0 < D_a(c) < 1/𝒦_inf(ν_a, μ⋆) = (1 - c Λ_TV)_+ / 𝒦_inf(ν_a, μ⋆)`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a` and `μ = μ⋆ > μ_a`, so the statement is about them. `K` names
`𝒦_inf(ν_a, μ⋆)`, in `(0, ∞)` by lem:projection, so `K.toReal` is its value, and `Q⋆_a` is any law
`Q` with `m(Q) ≥ μ⋆` and `KL(ν_a, Q) = K`: by the same lemma there is exactly one. `Lam` names
`Λ_TV` and `mTV` names `m^TV`, as in `splitting_source_exponent`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Proposition `prop:splitting`(c)] When the source law alone cannot rule out the arm
but is further than `L_a` from `Q⋆_a`, the source data strictly improve the constant for every
`c > 0`, without making it vanish. -/
theorem splitting_strict_coupling {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ)
    {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQμ : μ ≤ (Q : Measure ℝ)[id])
    (hQK : klDiv (P : Measure ℝ) Q = K) {Lam : ℝ≥0∞}
    (hLam : Lam = ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2) {mTV : ℝ}
    (hmTV : mTV = ⨅ t : Set.Icc (0 : ℝ) 1,
      ((1 - (t : ℝ)) * l + ∫ y, max y (t : ℝ) ∂(P' : Measure ℝ)))
    (hfar : l < unitIpm unitTvClass Q P') (hmean : μ ≤ mTV) :
    Lam = 0 ∧ ∀ c : ℝ, 0 < c →
      0 < unitDriftConstant unitTvClass l P P' μ c ∧
      unitDriftConstant unitTvClass l P P' μ c < 1 / K.toReal ∧
      1 / K.toReal = max (1 - c * Lam.toReal) 0 / K.toReal := by
  sorry

end Incognita.Statements.P013
