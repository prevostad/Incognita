/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:D (a) and (b): the constant as a supremum, and the margin above it

[INC-P002, Lemma (lem:D), items (a) and (b)]. Let `a` be an arm with `μ_a < μ⋆` (the standing
assumption of the appendix of lem:D), let `c ≥ 0` and assume `μ⋆ < x_max`. For `(q, q') ∈ 𝒫_S²` with
`m(q) ≥ μ⋆` let `R(q, q') := (1 - c KL(ν'_a, q'))_+ / KL(ν_a, q)`, with `R(q, q') := 0` if
`KL(ν_a, q) = ∞`. Then (a) `D_a(c) ≤ 1/𝒦₀ < ∞`, and `D_a(c) = sup_{Γ_a(μ⋆)} R` equals the
supremum of `R` over the pairs with `m(q) > μ⋆`, `d(q, q') < L_a`, `KL(ν_a, q) < ∞` and
`KL(ν'_a, q') < ∞`; (b) `J_a(D_a(c) + γ, c) ≥ 1 + γ 𝒦₀` for every `γ > 0`.

Differences of form with the paper: the conventions of `Incognita.Statements.P002.criterion_point`
(the support `S`, `x_max = S.max' hSne`, the arms `α` with `2 ≤ Fintype.card α`, the pair `(ν, ν')`
of kernels carried by `S`, `μ⋆ = bestMean ν`, `d = ipm 𝓕` with `IsTestClass 𝓕`, `D_a(c)` is
`armConstant 𝓕 L ν ν' a c`, `J_a(x, c) = J_a(x, c; μ⋆)` is `programme`, `Γ_a(μ) = altPairs`).
`𝒦₀ = K_S(ν_a, μ⋆)` is `vecKs` in `ℝ≥0∞`, and `1/𝒦₀` is its inverse in `ℝ≥0∞`. The ratio `R` is
computed in `ℝ≥0∞`: `(1 - c KL(ν'_a, q'))_+` is the truncated subtraction `1 - ofReal c * KL` (with
`0 · ∞ = 0`), and the division by `KL(ν_a, q) = ∞` gives `0`, the paper's convention (the
denominator is never `0` on `Γ_a(μ⋆)`, since `m(q) ≥ μ⋆ > μ_a`); the two suprema are suprema in
`ℝ≥0∞`, compared with the real `D_a(c) ≥ 0` through `ENNReal.ofReal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:D`(a); Lemma `lem:D`(b)] For a suboptimal arm `a` with `μ⋆ < x_max` and
`c ≥ 0`: `D_a(c) ≤ 1/𝒦₀ < ∞`, `D_a(c)` is the supremum of the ratio `R` over `Γ_a(μ⋆)` and over
the strict pairs with finite divergences, and `J_a(D_a(c) + γ, c) ≥ 1 + γ 𝒦₀` for `γ > 0`. -/
theorem constant_sup
    {α : Type*} [Fintype α] [MeasurableSpace α] (hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {c : ℝ} (hc : 0 ≤ c) :
    (ENNReal.ofReal (armConstant 𝓕 L ν ν' a c) ≤ (vecKs S (lawVec S (ν a)) (bestMean ν))⁻¹ ∧
      (vecKs S (lawVec S (ν a)) (bestMean ν))⁻¹ < ∞) ∧
    ENNReal.ofReal (armConstant 𝓕 L ν ν' a c) =
      (⨆ p ∈ altPairs 𝓕 (L a) (bestMean ν),
        (1 - ENNReal.ofReal c * vecKL (lawVec S (ν' a)) p.2) / vecKL (lawVec S (ν a)) p.1) ∧
    ENNReal.ofReal (armConstant 𝓕 L ν ν' a c) =
      (⨆ p ∈ {p : (S → ℝ) × (S → ℝ) | p.1 ∈ probVecs S ∧ p.2 ∈ probVecs S ∧
          bestMean ν < vecMean p.1 ∧ ipm 𝓕 p.1 p.2 < L a ∧
          vecKL (lawVec S (ν a)) p.1 < ∞ ∧ vecKL (lawVec S (ν' a)) p.2 < ∞},
        (1 - ENNReal.ofReal c * vecKL (lawVec S (ν' a)) p.2) / vecKL (lawVec S (ν a)) p.1) ∧
    ∀ γ : ℝ, 0 < γ →
      1 + ENNReal.ofReal γ * vecKs S (lawVec S (ν a)) (bestMean ν) ≤
        programme 𝓕 (L a) (lawVec S (ν a)) (lawVec S (ν' a)) (bestMean ν)
          (armConstant 𝓕 L ν ν' a c + γ) c := by
  sorry

end Incognita.Statements.P002
