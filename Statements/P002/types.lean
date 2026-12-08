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

/-! # P002, lem:types: the method of types

[INC-P002, Lemma (lem:types)]. Let `q ∈ 𝒫_S`, `n ≥ 1`, and let `q̂_n` be the empirical law of `n`
i.i.d. draws from `q`. (a) `q̂_n` takes values in the set `𝒯_n` of laws `r` with `n r(y) ∈ ℕ` for
every `y`, and `|𝒯_n| ≤ (n + 1)^|S|`. (b) For every `r ∈ 𝒯_n`, `P(q̂_n = r) ≤ e^{-n KL(r, q)}`.
(c) For every `θ > 0`, `κ_q(θ) = inf {KL(r, q) : r ∈ 𝒫_S, TV(r, q) ≥ θ}` belongs to `(0, ∞]`, and
`P(TV(q̂_n, q) ≥ θ) ≤ (n + 1)^|S| e^{-n κ_q(θ)}`.

Differences of form with the paper: the support is a `Finset ℝ` `S` with `S ⊆ [0,1]` and
`2 ≤ S.card` (def:laws). The law `q` is the vector `lawVec S P` of a probability measure `P` on `ℝ`
carried by `S` (`P Sᶜ = 0`), and the draws are random variables `X j : Ω → ℝ` (`j ∈ ℕ`) on a
probability space, independent, each with law `P`; the empirical law of the first `n` draws is
`empVec (y ↦ #{j < n : X j = y}) n`, as in `Incognita.TransferBandits.LawDriftTypes` (it is the
paper's `q̂_n` on the full-measure event that every draw lies in `S`, so (a) is stated almost
surely). `𝒯_n` is `{r ∈ 𝒫_S | ∀ y, ∃ k : ℕ, n r(y) = k}`, and `|𝒯_n|` is its `Set.ncard` (it is
finite). `KL` and `κ_q(θ)` (`tvRate q θ`) take values in `ℝ≥0∞`, and `e^{-x}` for `x ∈ [0, ∞]` is
`EReal.exp (-x)` (`e^{-∞} = 0`, the paper's convention); `TV(r, q) = ∑_y (r(y) - q(y))_+`
(def:laws).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:types`(a); Lemma `lem:types`(b); Lemma `lem:types`(c)] For `n ≥ 1` i.i.d.
draws from `q ∈ 𝒫_S`: (a) `q̂_n ∈ 𝒯_n` almost surely and `|𝒯_n| ≤ (n + 1)^|S|`; (b)
`P(q̂_n = r) ≤ e^{-n KL(r, q)}` for `r ∈ 𝒯_n`; (c) `κ_q(θ) > 0` and
`P(TV(q̂_n, q) ≥ θ) ≤ (n + 1)^|S| e^{-n κ_q(θ)}` for `θ > 0`. -/
theorem types
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P (↑S : Set ℝ)ᶜ = 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {n : ℕ} (hn : 1 ≤ n) :
    ((∀ᵐ ω ∂μ, empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n ∈
        {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}) ∧
      {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}.Finite ∧
      {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}.ncard ≤ (n + 1) ^ S.card) ∧
    (∀ r ∈ {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k},
      μ {ω | empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n = r} ≤
        EReal.exp (-(((n : ℝ≥0∞) * vecKL r (lawVec S P) : ℝ≥0∞) : EReal))) ∧
    ∀ θ : ℝ, 0 < θ → 0 < tvRate (lawVec S P) θ ∧
      μ {ω | θ ≤ ∑ y, max (empVec (fun y : S ↦ ∑ j ∈ Finset.range n,
          if X j ω = (y : ℝ) then 1 else 0) n y - lawVec S P y) 0} ≤
        ((n : ℝ≥0∞) + 1) ^ S.card *
          EReal.exp (-(((n : ℝ≥0∞) * tvRate (lawVec S P) θ : ℝ≥0∞) : EReal)) := by
  sorry

end Incognita.Statements.P002
