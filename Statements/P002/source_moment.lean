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

/-! # P002, lem:source: exponential moment of the source of the optimal arm

[INC-P002, Lemma (lem:source)]. Let `p' ∈ 𝒫_S`, `η ∈ (0, 1]`, `n ≥ 0`, and let `p̂'` be the
empirical law of `n` i.i.d. draws from `p'`. Let `q̄' := p'` if `n = 0`; `q̄' := p̂'` if `n ≥ 1` and
`d(p̂', p') ≤ η/2`; and `q̄' := (1 - η/2) p' + (η/2) p̂'` otherwise. Let `Λ := n KL(p̂', q̄')`
(`Λ := 0` if `n = 0`). Then `d(q̄', p') ≤ η/2` and
`E e^Λ ≤ C₁ := 1 + sup_{n' ≥ 0} (n' + 1)^|S| exp (-n' (η/2) κ_{p'}(η/2)) < ∞`.

Differences of form with the paper: the support, the law `p' = lawVec S P` and the draws `X j` are
those of `Incognita.Statements.P002.types` (lem:types), and `p̂'` is the empirical vector of the
first `n` draws (for `n = 0` it is the zero vector, which `q̄'` does not use); `d` is `ipm 𝓕` with
`IsTestClass 𝓕`. `Λ = n KL(p̂', q̄')` is a product in `ℝ≥0∞` (so `Λ = 0` when `n = 0`), `e^Λ` is
`EReal.exp Λ ∈ [0, ∞]`, `E` is the lower integral, and `C₁` is computed in `ℝ≥0∞` (a supremum of
`(n' + 1)^|S| e^{-x}`, `x = n' (η/2) κ_{p'}(η/2) ∈ [0, ∞]`, `e^{-∞} = 0`), with `κ_{p'}` the rate
`tvRate` of lem:types (c); "`C₁ < ∞`" is the last conjunct. The bound `d(q̄', p') ≤ η/2` is stated
almost surely: `p̂'` is the paper's empirical law on the full-measure event that every draw lies in
`S`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:source`] For `n` i.i.d. draws from `p'` and `η ∈ (0, 1]`, the analysis
law `q̄'` satisfies `d(q̄', p') ≤ η/2`, and `Λ = n KL(p̂', q̄')` has `E e^Λ ≤ C₁ < ∞`. -/
theorem source_moment
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P (↑S : Set ℝ)ᶜ = 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (n : ℕ) :
    let p' : S → ℝ := lawVec S P
    let ph : Ω → S → ℝ := fun ω ↦
      empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n
    let qbar : Ω → S → ℝ := fun ω ↦
      if n = 0 then p'
      else if ipm 𝓕 (ph ω) p' ≤ η / 2 then ph ω
      else (1 - η / 2) • p' + (η / 2) • ph ω
    let C₁ : ℝ≥0∞ := 1 + ⨆ m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card *
      EReal.exp (-(((m : ℝ≥0∞) * ENNReal.ofReal (η / 2) * tvRate p' (η / 2) : ℝ≥0∞) : EReal))
    (∀ᵐ ω ∂μ, ipm 𝓕 (qbar ω) p' ≤ η / 2) ∧
      ∫⁻ ω, EReal.exp (((n : ℝ≥0∞) * vecKL (ph ω) (qbar ω) : ℝ≥0∞) : EReal) ∂μ ≤ C₁ ∧
      C₁ < ∞ := by
  sorry

end Incognita.Statements.P002
