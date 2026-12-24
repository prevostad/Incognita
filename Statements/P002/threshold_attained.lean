/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, prop:threshold: `ω_d(q')` is a maximum and `G^d` is a minimum

[INC-P002, Proposition (prop:threshold), the two displays before item (a)]. Let `L ∈ (0,∞)^K`,
`(ν, ν') ∈ 𝒫_S^K × 𝒫_S^K`, and let `a` be an arm with `μ_a < μ⋆ < x_max`. For `q' ∈ 𝒫_S`, let
`ω_d(q') := max {m(q) - m(q') : q ∈ 𝒫_S, d(q, q') ≤ L_a}`, and let
`G^d := min {KL(ν'_a, q') : q' ∈ 𝒫_S, m(q') + ω_d(q') ≥ μ⋆}`. The claim stated here is that this
maximum (for every `q' ∈ 𝒫_S`) and this minimum exist, that is, are attained (entry SC1 of
`statement-corrections.md`).

Differences of form with the paper: the conventions are those of
`Incognita.Statements.P002.threshold_iff` (prop:threshold (a)), with the same hypotheses: the
support `S ⊆ [0,1]` with `2 ≤ S.card`, `x_max = S.max' hSne`, the arms `α` with
`2 ≤ Fintype.card α`, laws on `S` as kernels of `supportBandits S α` read by `lawVec S`,
`μ⋆ = bestMean ν`, and every `d = ipm 𝓕` with `IsTestClass 𝓕`. There `ω_d` is `reachGain 𝓕 L_a`,
defined as a real supremum, and `G^d` is `thresholdKL 𝓕 L_a ν'_a μ⋆`, defined as an infimum in
`ℝ≥0∞`. "`ω_d(q')` is the maximum" is `IsGreatest` of the set of the gains `m(q) - m(q')`:
`ω_d(q')` belongs to the set (some `q` attains it) and bounds it above. "`G^d` is the minimum" is
`IsLeast` of the set of the divergences `KL(ν'_a, q')` in `ℝ≥0∞`: in particular some `q' ∈ 𝒫_S`
satisfies the constraint `m(q') + ω_d(q') ≥ μ⋆`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Proposition `prop:threshold`, the definitions of `ω_d` and `G^d`] For every
`q' ∈ 𝒫_S`, `ω_d(q')` is the maximum (attained) of `m(q) - m(q')` over the `q ∈ 𝒫_S` with
`d(q, q') ≤ L_a`, and `G^d` is the minimum (attained) of `KL(ν'_a, q')` over the `q' ∈ 𝒫_S` with
`m(q') + ω_d(q') ≥ μ⋆`. -/
theorem threshold_attained
    {α : Type*} [Fintype α] [MeasurableSpace α] (hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) :
    (∀ q' ∈ probVecs S,
        IsGreatest {m | ∃ q ∈ probVecs S, ipm 𝓕 q q' ≤ L a ∧ m = vecMean q - vecMean q'}
          (reachGain 𝓕 (L a) q')) ∧
      IsLeast {k | ∃ q' ∈ probVecs S, bestMean ν ≤ vecMean q' + reachGain 𝓕 (L a) q' ∧
          k = vecKL (lawVec S (ν' a)) q'}
        (thresholdKL 𝓕 (L a) (lawVec S (ν' a)) (bestMean ν)) := by
  sorry

end Incognita.Statements.P002
