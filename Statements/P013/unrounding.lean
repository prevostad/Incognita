/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitRounding

/-! # P013, lem:unround: un-rounding a law on the grid

[INC-P013, Lemma (lem:unround)]. Let `M ≥ 1`, `P ∈ 𝒫` and `q ∈ 𝒫_M` with `KL(P ρ_M, q) < ∞`. There
is `Q ∈ 𝒫` with `KL(P, Q) ≤ KL(P ρ_M, q)`, `W₁(Q, q) ≤ 1/M` and `|m(Q) - m(q)| ≤ 1/M`.

Form: `q ∈ 𝒫_M` is a probability measure on `ℝ` carried by `unitGrid M`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:unround`] A law `q` on the grid is within `1/M` in `W₁` of a law `Q` on
`[0, 1]` that is no further from `P` in divergence than `q` is from `P ρ_M`. -/
theorem unrounding {M : ℕ} (hM : 1 ≤ M) {P q : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws)
    (hq : (q : Measure ℝ) (↑(unitGrid M) : Set ℝ)ᶜ = 0)
    (hfin : klDiv (roundLaw M (P : Measure ℝ)) q < ∞) :
    ∃ Q ∈ unitIntervalLaws, klDiv (P : Measure ℝ) Q ≤ klDiv (roundLaw M (P : Measure ℝ)) q ∧
      unitIpm unitW1Class Q q ≤ 1 / (M : ℝ) ∧
      |(Q : Measure ℝ)[id] - (q : Measure ℝ)[id]| ≤ 1 / (M : ℝ) := by
  sorry

end Incognita.Statements.P013
