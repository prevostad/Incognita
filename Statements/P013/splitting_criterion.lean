/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, prop:splitting (b): the exact splitting criterion of total variation

[INC-P013, Proposition (prop:splitting), item (b)]. Let `d = TV`, `μ_a < μ⋆ < 1`, `L_a ∈ (0, 1)`,
and `Λ_TV = inf {KL(ν'_a, Q') : (Q, Q') ∈ 𝒫², m(Q) ≥ μ⋆, TV(Q, Q') ≤ L_a}`. For any `x, c > 0`,
`J_a(x, c) = x 𝒦_inf(ν_a, μ⋆) + c Λ_TV` if and only if some law `Q'` has `KL(ν'_a, Q') = Λ_TV` and
`TV(Q⋆_a, Q') ≤ L_a`. This condition does not depend on `(x, c)`: either
`D_a(c) = (1 - c Λ_TV)_+ / 𝒦_inf(ν_a, μ⋆)` for every `c ≥ 0`, or
`D_a(c) < (1 - c Λ_TV)_+ / 𝒦_inf(ν_a, μ⋆)` for every `c > 0` with `c Λ_TV < 1`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a` and `μ = μ⋆ > μ_a`, so the statement is about them. `K` names
`𝒦_inf(ν_a, μ⋆)`, in `(0, ∞)` by lem:projection, and `Q⋆_a` is any law `Q` with `m(Q) ≥ μ⋆` and
`KL(ν_a, Q) = K`: by the same lemma there is exactly one. `Lam` names `Λ_TV`, which is finite since
`μ⋆ < 1` (the pair `(R, R)`, `R` a mixture of `ν'_a` and `δ_1` of mean at least `μ⋆`), so `K.toReal`
and `Lam.toReal` are their values. The paper's "either … or …" is the case distinction on the
condition: the first case when it holds, the second when it fails.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Proposition `prop:splitting`(b)] The programme splits into a target term and a source
term exactly when some source law attaining `Λ_TV` is within `L_a` of `Q⋆_a`; the constant `D_a`
then splits, and is strictly smaller otherwise. -/
theorem splitting_criterion {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ)
    {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQμ : μ ≤ (Q : Measure ℝ)[id])
    (hQK : klDiv (P : Measure ℝ) Q = K) {Lam : ℝ≥0∞}
    (hLam : Lam = ⨅ p ∈ unitAltPairs unitTvClass l μ, klDiv (P' : Measure ℝ) p.2) :
    (∀ x c : ℝ, 0 < x → 0 < c →
      (unitProgramme unitTvClass l P P' μ x c = ENNReal.ofReal x * K + ENNReal.ofReal c * Lam ↔
        ∃ Q' ∈ unitIntervalLaws, klDiv (P' : Measure ℝ) Q' = Lam ∧
          unitIpm unitTvClass Q Q' ≤ l)) ∧
    ((∃ Q' ∈ unitIntervalLaws, klDiv (P' : Measure ℝ) Q' = Lam ∧ unitIpm unitTvClass Q Q' ≤ l) →
      ∀ c : ℝ, 0 ≤ c →
        unitDriftConstant unitTvClass l P P' μ c = max (1 - c * Lam.toReal) 0 / K.toReal) ∧
    ((¬∃ Q' ∈ unitIntervalLaws, klDiv (P' : Measure ℝ) Q' = Lam ∧
        unitIpm unitTvClass Q Q' ≤ l) →
      ∀ c : ℝ, 0 < c → c * Lam.toReal < 1 →
        unitDriftConstant unitTvClass l P P' μ c < max (1 - c * Lam.toReal) 0 / K.toReal) := by
  sorry

end Incognita.Statements.P013
