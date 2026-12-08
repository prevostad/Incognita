/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftCompact
public import Incognita.TransferBandits.LawDriftOrder

/-! # P002: the criterion at a point

Proof of [INC-P002, lem:criterion-point] (`criterion_point`), from
`Incognita.TransferBandits.driftConstant_lt_iff_one_lt_programme` (which needs only
`K_0 = K_S(ν_a, μ⋆) > 0`, `x₀ > 0` and `c ≥ 0`) and `vecKs_lawVec_pos` (`K_0 > 0` since
`μ_a < μ⋆`).

The hypotheses `K ≥ 2`, `|S| ≥ 2`, `L > 0`, `μ⋆ < x_max`, `IsTestClass 𝓕`, the support of `ν'`
and `J^d(x₀, c) ≥ 1` are not used: the equivalence holds without them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

/-- [INC-P002, Lemma `lem:criterion-point`] If `J^d(x₀, c) ≥ 1` with `x₀ > 0`, then
`D^d(c) < x₀ ↔ J^d(x₀, c) > 1`. The hypothesis `J^d(x₀, c) ≥ 1` is not used. -/
theorem criterion_point
    {α : Type*} [Fintype α] [MeasurableSpace α] (_hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (_hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (_hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (_hmax : bestMean ν < S.max' hSne) {𝓕 : Set (S → ℝ)} (_h𝓕 : IsTestClass 𝓕)
    {c x₀ : ℝ} (hc : 0 ≤ c) (hx₀ : 0 < x₀)
    (_hJ : 1 ≤ programme 𝓕 (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν) x₀ c) :
    armConstant 𝓕 L ν ν' a c < x₀ ↔
      1 < programme 𝓕 (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν) x₀ c :=
  driftConstant_lt_iff_one_lt_programme (vecKs_lawVec_pos hS hν ha) hx₀ hc

end Incognita.P002
