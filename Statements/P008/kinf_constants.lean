/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.TransferBandits.Consistency
public import Incognita.TransferBandits.LawDrift
public import LMLExplore.Bandits.LaiRobbins

/-! # P008, `lem:constants`: signs and finiteness of `𝒦_a` and `𝒦'_a`

One frozen statement of the paper P008 (`papers/P008-transfer-lower-bound`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P008

/-- [INC-P008, Lemma `lem:constants`] Let `K ≥ 2`, `ν, ν' ∈ 𝒫^K`, `L ∈ (0, ∞)^K`, and `a` a
suboptimal arm of `ν`, and write `𝒦_a := 𝒦_inf(ν_a, μ⋆)` and `𝒦'_a := 𝒦_inf(ν'_a, μ⋆ - L_a)`.
Then `𝒦_a ∈ (0, ∞]`, with `𝒦_a < ∞` if and only if `μ⋆ < 1`; `𝒦'_a ∈ [0, ∞)`; `𝒦'_a > 0` if
`μ'_a < μ⋆ - L_a`, and `𝒦'_a = 0` if `μ'_a ≥ μ⋆ - L_a`.

Differences of form with the paper:
* Arms are a finite type `α` with `[Fintype α] [MeasurableSpace α]` and `2 ≤ Fintype.card α`.
* Means are Bochner integrals `(ν k)[id]`, `μ⋆` is `bestMean ν`, and `𝒦_inf(P, μ)` is
  `LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws P μ` in `ℝ≥0∞`. Membership in
  `(0, ∞]` and `[0, ∞)` is written `0 < ·` and `· < ∞` in `ℝ≥0∞`. -/
theorem kinf_constants {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hν' : ν' ∈ unitBandits α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {a : α} (ha : (ν a)[id] < bestMean ν) :
    0 < dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ∧
      (dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) < ∞ ↔ bestMean ν < 1) ∧
      dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) < ∞ ∧
      ((ν' a)[id] < bestMean ν - L a →
        0 < dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a)) ∧
      (bestMean ν - L a ≤ (ν' a)[id] →
        dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) = 0) := by
  sorry

end Incognita.Statements.P008
