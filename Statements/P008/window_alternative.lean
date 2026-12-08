/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import LMLExplore.Bandits.LaiRobbins
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # P008, `lem:window`: near-optimal alternatives in a window

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore.Bandits

open scoped ENNReal

namespace Incognita.Statements.P008

/-- [INC-P008, Lemma `lem:window`] Let `P ∈ 𝒫` and `μ ∈ ℝ` with `m(P) ≤ μ < 1`, and let `η > 0`
and `ε > 0`. There is `Q ∈ 𝒫` such that `μ < m(Q) < μ + η` and `KL(P, Q) ≤ 𝒦_inf(P, μ) + ε`.

Differences of form with the paper:
* `𝒫` is `Incognita.BatchedBandits.unitLaws` (probability measures on `ℝ` concentrated on `[0, 1]`,
  as in [INC-P006]), the mean `m(P)` is the Bochner integral `P[id]`, `KL(P, Q)` is Mathlib's
  `InformationTheory.klDiv P Q` in `ℝ≥0∞`, and `𝒦_inf(P, μ)` is
  `LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws P μ` in `ℝ≥0∞`.
* The divergence bound is written in `ℝ≥0∞` using `ENNReal.ofReal ε` (exact for `ε > 0`). -/
theorem window_alternative {P : Measure ℝ} (hP : P ∈ Incognita.BatchedBandits.unitLaws)
    {μ : ℝ} (hPμ : P[id] ≤ μ) (hμ : μ < 1) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ Q ∈ Incognita.BatchedBandits.unitLaws, μ < Q[id] ∧ Q[id] < μ + η ∧
      klDiv P Q ≤ dInf Incognita.BatchedBandits.unitLaws P μ + ENNReal.ofReal ε := by
  sorry

end Incognita.Statements.P008
