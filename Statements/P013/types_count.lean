/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferAlgorithm
public import Incognita.TransferBandits.UnitRounding
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Probability.Independence.Basic

/-! # P013, lem:types-count: exact type counting on the grid

[INC-P013, Lemma (lem:types-count)]. Let `m ≥ 1`, `p ∈ 𝒫_m`, and let `p̂_n` be the empirical law of
`n ≥ 1` i.i.d. draws from `p`. (a) The set `𝒯_{n,m}` of the possible values (types) of `p̂_n` on
`S_m` has cardinality `binom(n + m, m)`, and every `r ∈ 𝒯_{n,m}` satisfies
`P(p̂_n = r) ≤ e^{-n KL(r, p)}`. (b) For every `b > 0`,
`∑_{n ≥ 0} binom(n + m, m) e^{-b n} = 1/(1 - e^{-b})^{m+1}`.

Form: the one of `Incognita.Statements.P002.types` (lem:types of [INC-P002]), with the exact count.
Laws on `S_m = unitGrid m` are vectors (`probVecs`), with the divergence `vecKL`; `p` is the vector
`lawVec (unitGrid m) P` of a probability measure `P` carried by `S_m`. The draws `X j`, `j ∈ ℕ`, are
random variables on a probability space, independent, each with law `P`; `p̂_n` is
`empVec (y ↦ #{j < n : X j = y}) n`, the paper's empirical law on the full-measure event that every
draw is in `S_m`. The set of types is `{r ∈ 𝒫_m | ∀ y, ∃ k : ℕ, n r(y) = k}`: that `p̂_n` takes its
values there, almost surely, is the first claim. `e^{-x}` for `x ∈ [0, ∞]` is `EReal.exp (-x)`. (b)
is a `HasSum` of nonnegative reals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:types-count`(a); Lemma `lem:types-count`(b)] The empirical law of `n`
draws on the grid `S_m` has exactly `binom(n + m, m)` possible values, each of probability at most
`e^{-n KL(r, p)}`, and the generating series of these numbers. -/
theorem types_count {m : ℕ} (hm : 1 ≤ m) :
    (∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
      {P : Measure ℝ} [IsProbabilityMeasure P], P (↑(unitGrid m) : Set ℝ)ᶜ = 0 →
      ∀ {X : ℕ → Ω → ℝ}, (∀ j, Measurable (X j)) → (∀ j, μ.map (X j) = P) → iIndepFun X μ →
      ∀ {n : ℕ}, 1 ≤ n →
      (∀ᵐ ω ∂μ,
        empVec (fun y : unitGrid m ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n ∈
          {r ∈ probVecs (unitGrid m) | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}) ∧
      {r ∈ probVecs (unitGrid m) | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}.Finite ∧
      {r ∈ probVecs (unitGrid m) | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}.ncard = (n + m).choose m ∧
      ∀ r ∈ {r ∈ probVecs (unitGrid m) | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k},
        μ {ω | empVec (fun y : unitGrid m ↦
            ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n = r} ≤
          EReal.exp (-(((n : ℝ≥0∞) * vecKL r (lawVec (unitGrid m) P) : ℝ≥0∞) : EReal))) ∧
    ∀ b : ℝ, 0 < b → HasSum (fun n : ℕ ↦ ((n + m).choose m : ℝ) * Real.exp (-(b * n)))
      (1 / (1 - Real.exp (-b)) ^ (m + 1)) := by
  sorry

end Incognita.Statements.P013
