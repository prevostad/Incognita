/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.BlockCappedUCB
public import Incognita.TransferBandits.LawDrift

/-! # P010, `lem:termB`: the expected cap term is at most `∑_{t ≥ 2} t^{-2}`

One frozen statement of the paper P010 (`papers/P010-deterministic-vs-adaptive-sources`); the
docstring of the theorem gives the statement in words and every difference of form with the
paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

/-- [INC-P010, Lemma `lem:termB`, the bound of the expectation by the series] Let `K ≥ 2`,
`L ∈ (0,1)^K`, `(ν, ν') ∈ 𝒫_L`, `a` a suboptimal arm, `k⋆` an optimal arm and `T ≥ 3`. For every
`n ∈ ℕ^K`, with the source data `D` of the constant size rule `N' ≡ n`,
`E'_{ν'}[E_cap] ≤ ∑_{t ≥ 2} t^{-2}` and `∑_{t ≥ 2} t^{-2} ≤ 0.65`.

This is the second half of the display of the lemma, with its middle term. The first half
(`P'_{ν'}(Γ_{k⋆}(t) < μ⋆) ≤ t^{-2}` for every `t ≥ 2`) and the bound of the expectation by `0.65`
are `Incognita.Statements.P010.cap_term`, which this statement completes and does not replace.

Differences of form with the paper:
* the hypotheses, `P'_{ν'}`, `D`, `μ⋆` and `E_cap` are written as in
  `Incognita.Statements.P010.cap_term`: `E_cap` is `capTerm L D k⋆ μ⋆ T` (Definition `def:terms`),
  `D` is `sourceData (constSize n)`, `μ⋆` is `bestMean ν` and `E'_{ν'}` is the Bochner integral
  under `sourceMeasure ν'`;
* the series is the sum in `ℝ` over the subtype of the integers `t ≥ 2`, and `t^{-2}` is
  `1 / t ^ 2`; the chain of two inequalities is a conjunction. -/
theorem Incognita.Statements.P010.cap_term_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ}
    (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L)
    {a k₀ : α}
    (ha : ∃ b, (ν a)[id] < (ν b)[id]) (hk₀ : (ν k₀)[id] = bestMean ν) {T : ℕ} (hT : 3 ≤ T)
    (n : α → ℕ) :
    ∫ ω, (capTerm L (sourceData (constSize n) ω) k₀ (bestMean ν) T : ℝ) ∂(sourceMeasure ν') ≤
        ∑' t : {t : ℕ // 2 ≤ t}, 1 / (t : ℝ) ^ 2 ∧
      ∑' t : {t : ℕ // 2 ≤ t}, 1 / (t : ℝ) ^ 2 ≤ 0.65 := by
  sorry
