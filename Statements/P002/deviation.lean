/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftRate
public import Incognita.TransferBandits.LawTransferAlgorithm
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Probability.Independence.Basic

/-! # P002, lem:deviation: deviation of the empirical law under a `d`-constraint

[INC-P002, Lemma (lem:deviation)]. Let `p ∈ 𝒫_S`, `ε, ϱ ∈ (0, 1]`, `θ := min (ε, ϱ)`, and
`H_ϱ(r) := min {KL(r, q) : q ∈ 𝒫_S, m(q) ≥ m(p) - ε, d(q, p) ≤ ϱ}` (a minimum). Let `p̂_n` be the
empirical law of `n ≥ 1` i.i.d. draws from `p`. Then, for every `u ≥ 0`,
`P(n H_ϱ(p̂_n) > u) ≤ (n + 1)^|S| exp (-u - n θ κ_p(θ))`.

Differences of form with the paper: the support, the law `p = lawVec S P` and the draws `X j` are
those of `Incognita.Statements.P002.types` (lem:types); `d` is `ipm 𝓕` with `IsTestClass 𝓕`.
`H_ϱ(r)` is the infimum in `ℝ≥0∞` over the constraint set, and the paper's parenthesis "a
minimum" is the first conjunct: for every `r ∈ 𝒫_S` some `q` of the set attains it. The product
`n H_ϱ(p̂_n)` is in `ℝ≥0∞`, and the event `n H_ϱ(p̂_n) > u` is `ENNReal.ofReal u < n H_ϱ(p̂_n)`
(the same event for `u ≥ 0`). `κ_p(θ)` is `tvRate p θ ∈ [0, ∞]`; `exp (-u - n θ κ_p(θ))` is written
`exp (-u) · e^{-n θ κ_p(θ)}`, the second factor being `EReal.exp (-x)` of `x = n θ κ_p(θ) ∈ [0, ∞]`
(`e^{-∞} = 0`, the paper's convention).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:deviation`] `H_ϱ(r)` is attained, and for `n ≥ 1` i.i.d. draws from `p`
and `u ≥ 0`, `P(n H_ϱ(p̂_n) > u) ≤ (n + 1)^|S| exp (-u - n θ κ_p(θ))`, `θ = min (ε, ϱ)`. -/
theorem deviation
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P (↑S : Set ℝ)ᶜ = 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {ε ϱ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) :
    (∀ r ∈ probVecs S, ∃ q ∈ {q ∈ probVecs S | vecMean (lawVec S P) - ε ≤ vecMean q ∧
        ipm 𝓕 q (lawVec S P) ≤ ϱ},
      vecKL r q = ⨅ q' ∈ {q ∈ probVecs S | vecMean (lawVec S P) - ε ≤ vecMean q ∧
        ipm 𝓕 q (lawVec S P) ≤ ϱ}, vecKL r q') ∧
    ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 0 ≤ u →
      μ {ω | ENNReal.ofReal u < (n : ℝ≥0∞) *
          ⨅ q ∈ {q ∈ probVecs S | vecMean (lawVec S P) - ε ≤ vecMean q ∧
            ipm 𝓕 q (lawVec S P) ≤ ϱ},
            vecKL (empVec (fun y : S ↦ ∑ j ∈ Finset.range n,
              if X j ω = (y : ℝ) then 1 else 0) n) q} ≤
        ((n : ℝ≥0∞) + 1) ^ S.card * (ENNReal.ofReal (Real.exp (-u)) *
          EReal.exp (-(((n : ℝ≥0∞) * ENNReal.ofReal (min ε ϱ) *
            tvRate (lawVec S P) (min ε ϱ) : ℝ≥0∞) : EReal))) := by
  sorry

end Incognita.Statements.P002
