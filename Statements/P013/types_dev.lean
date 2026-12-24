/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferAlgorithm
public import Incognita.TransferBandits.UnitRounding
public import Mathlib.Probability.Independence.Basic

/-! # P013, lem:types-dev: target deviations on a grid

[INC-P013, Lemma (lem:types-dev)]. Let `m ≥ 1`, `p ∈ 𝒫_m`, `ε, ϱ ∈ (0, 1]`, `θ = min(ε, ϱ)`,
`b₂ = 2θ³`, and, for `r ∈ 𝒫_m`, `H_ϱ(r) = min {KL(r, q) : q ∈ 𝒫_m, m(q) ≥ m(p) - ε, d(q, p) ≤ ϱ}`.
Let `p̂_s` be the empirical law of the first `s` terms of an i.i.d. sequence of law `p`. Then, for
every `u ≥ 0`, `∑_{s ≥ 1} P(s H_ϱ(p̂_s) > u) ≤ e^{-u} (1/(1 - e^{-b₂})^{m+1} - 1)`.

Form: `p`, the draws `X j` and `p̂_s` are as in `types_count`, and `d` is one of the four distances,
computed on `S_m` as in `types_source`. `H_ϱ(r)` is an infimum in `[0, ∞]` over a set that contains
`p`, equal to the paper's minimum. The sum over `s ≥ 1` is a sum in `[0, ∞]` over `s ∈ ℕ` of the
terms at `s + 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:types-dev`] The probabilities that `s H_ϱ(p̂_s)` exceeds `u` sum over `s`
to at most `e^{-u} ((1 - e^{-2θ³})^{-(m+1)} - 1)`. -/
theorem types_dev {m : ℕ} (hm : 1 ≤ m) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P (↑(unitGrid m) : Set ℝ)ᶜ = 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {ε ϱ θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hϱ : ϱ ∈ Set.Ioc (0 : ℝ) 1)
    (hθ : θ = min ε ϱ) {u : ℝ} (hu : 0 ≤ u) :
    let 𝓖 : Set (unitGrid m → ℝ) := (fun f (y : unitGrid m) ↦ f y) '' 𝓕
    let p : unitGrid m → ℝ := lawVec (unitGrid m) P
    let H : (unitGrid m → ℝ) → ℝ≥0∞ := fun r ↦
      ⨅ q ∈ {q ∈ probVecs (unitGrid m) | vecMean p - ε ≤ vecMean q ∧ ipm 𝓖 q p ≤ ϱ}, vecKL r q
    let ph : ℕ → Ω → unitGrid m → ℝ := fun s ω ↦
      empVec (fun y : unitGrid m ↦ ∑ j ∈ Finset.range s, if X j ω = (y : ℝ) then 1 else 0) s
    ∑' s : ℕ, μ {ω | ENNReal.ofReal u < ((s + 1 : ℕ) : ℝ≥0∞) * H (ph (s + 1) ω)} ≤
      ENNReal.ofReal
        (Real.exp (-u) * (1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (m + 1) - 1)) := by
  sorry

end Incognita.Statements.P013
