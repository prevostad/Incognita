/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:D, the case `μ⋆ = x_max`

[INC-P002, Lemma (lem:D), last sentence]. Let `a` be an arm with `μ_a < μ⋆` (the standing
assumption of the appendix of lem:D) and `c ≥ 0`. If `μ⋆ = x_max`, then `D_a(c) = 0`,
`J_a(x, c) = ∞` for `x > 0`, and the second supremum of lem:D (a) is over the empty set (read as
`0`): no pair `(q, q') ∈ 𝒫_S²` has `m(q) > μ⋆`, `d(q, q') < L_a`, `KL(ν_a, q) < ∞` and
`KL(ν'_a, q') < ∞`.

Differences of form with the paper: the conventions of `Incognita.Statements.P002.constant_sup`
(lem:D (a), (b)). "The second supremum is over the empty set" is stated as the emptiness of that
set of pairs (its supremum in `ℝ≥0∞` is then `0 = D_a(c)`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:D`, case `μ⋆ = x_max`] If `μ⋆ = x_max`, then `D_a(c) = 0`,
`J_a(x, c) = ∞` for every `x > 0`, and no strict pair with finite divergences exists. -/
theorem constant_degenerate
    {α : Type*} [Fintype α] [MeasurableSpace α] (hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν = S.max' hSne) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {c : ℝ} (hc : 0 ≤ c) :
    armConstant 𝓕 L ν ν' a c = 0 ∧
      (∀ x : ℝ, 0 < x →
        programme 𝓕 (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν) x c = ∞) ∧
      {p : (S → ℝ) × (S → ℝ) | p.1 ∈ probVecs S ∧ p.2 ∈ probVecs S ∧
          bestMean ν < vecMean p.1 ∧ ipm 𝓕 p.1 p.2 < L a ∧
          vecKL (lawVec S (ν a)) p.1 < ∞ ∧ vecKL (lawVec S (ν' a)) p.2 < ∞} = ∅ := by
  sorry

end Incognita.Statements.P002
