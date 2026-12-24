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

/-! # P013, lem:types-source: uniform exponential moment of the source

[INC-P013, Lemma (lem:types-source)]. Let `m ≥ 1`, `p' ∈ 𝒫_m`, `η ∈ (0, 1]`, and let `p̂'_n` be the
empirical law of the first `n` terms of an i.i.d. sequence of law `p'`. Let `q̄'_0 = p'`,
`Λ_m(0) = 0`, and, for `n ≥ 1`, `q̄'_n = p̂'_n` if `d(p̂'_n, p') ≤ η/2`,
`q̄'_n = (1 - η/2) p' + (η/2) p̂'_n` otherwise, and `Λ_m(n) = n KL(p̂'_n, q̄'_n)`. Then
`d(q̄'_n, p') ≤ η/2` for every `n ≥ 0`, and, with `b₁ = η³/4`,
`E[sup_{n ≥ 0} e^{Λ_m(n)}] ≤ 1/(1 - e^{-b₁})^{m+1}`.

Form: the one of `Incognita.Statements.P002.source_moment` (lem:source of [INC-P002]). `p'`, the
draws `X j` and `p̂'_n` are as in `types_count` (for `n = 0`, `p̂'_n` is the zero vector, which
`q̄'_0` does not use). `d` is one of the four distances (`𝓕 ∈ unitDistanceClasses`), computed on
`S_m` as the metric `ipm` of [INC-P002] for the restrictions of the test functions
(`unitIpm_eq_ipm_lawVec`). `Λ_m(n)` is a product in `[0, ∞]`, so `Λ_m(0) = 0`; `e^Λ` is
`EReal.exp Λ ∈ [0, ∞]`; the expectation is the lower integral. The bound on `d(q̄'_n, p')` is almost
sure, for all `n` at once, because `p̂'_n` is the paper's empirical law on the full-measure event
that every draw is in `S_m`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:types-source`] The analysis laws `q̄'_n` stay within `η/2` of `p'`, and
`E[sup_n e^{n KL(p̂'_n, q̄'_n)}] ≤ (1 - e^{-η³/4})^{-(m+1)}`. -/
theorem types_source {m : ℕ} (hm : 1 ≤ m) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P (↑(unitGrid m) : Set ℝ)ᶜ = 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    let 𝓖 : Set (unitGrid m → ℝ) := (fun f (y : unitGrid m) ↦ f y) '' 𝓕
    let p' : unitGrid m → ℝ := lawVec (unitGrid m) P
    let ph : ℕ → Ω → unitGrid m → ℝ := fun n ω ↦
      empVec (fun y : unitGrid m ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n
    let qbar : ℕ → Ω → unitGrid m → ℝ := fun n ω ↦
      if n = 0 then p'
      else if ipm 𝓖 (ph n ω) p' ≤ η / 2 then ph n ω
      else (1 - η / 2) • p' + (η / 2) • ph n ω
    (∀ᵐ ω ∂μ, ∀ n, ipm 𝓖 (qbar n ω) p' ≤ η / 2) ∧
      ∫⁻ ω, ⨆ n : ℕ, EReal.exp (((n : ℝ≥0∞) * vecKL (ph n ω) (qbar n ω) : ℝ≥0∞) : EReal) ∂μ ≤
        ENNReal.ofReal (1 / (1 - Real.exp (-(η ^ 3 / 4))) ^ (m + 1)) := by
  sorry

end Incognita.Statements.P013
