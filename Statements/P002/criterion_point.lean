/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:criterion-point: the criterion at a point

[INC-P002, Lemma (lem:criterion-point)]. Let `L ∈ (0,∞)^K`, `(ν, ν') ∈ 𝒫_S^K × 𝒫_S^K`, let `a` be
an arm with `μ_a < μ⋆ < x_max`, let `d` be a pseudo-distance of def:ipm, `c ≥ 0` and `x₀ > 0`,
and assume `J^d(x₀, c) ≥ 1`. Then `D^d(c) < x₀` if and only if `J^d(x₀, c) > 1`.

Differences of form with the paper: the conventions of `Incognita.Statements.P002.order_mean`
(the support `S`, `x_max = S.max' hSne`, the arms `α` with `2 ≤ Fintype.card α`, the pair
`(ν, ν')` of kernels carried by `S`, `μ⋆ = bestMean ν`). `d` is `ipm 𝓕` with `IsTestClass 𝓕`,
`D^d(c)` is `armConstant 𝓕 L ν ν' a c`, and `J^d(x₀, c) = J_a(x₀, c; μ⋆)` is
`programme 𝓕 (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν) x₀ c` (in `ℝ≥0∞`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:criterion-point`] If `J^d(x₀, c) ≥ 1` with `x₀ > 0`, then
`D^d(c) < x₀ ↔ J^d(x₀, c) > 1`. -/
theorem criterion_point
    {α : Type*} [Fintype α] [MeasurableSpace α] (hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {c x₀ : ℝ} (hc : 0 ≤ c) (hx₀ : 0 < x₀)
    (hJ : 1 ≤ programme 𝓕 (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν) x₀ c) :
    armConstant 𝓕 L ν ν' a c < x₀ ↔
      1 < programme 𝓕 (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν) x₀ c := by
  sorry

end Incognita.Statements.P002
