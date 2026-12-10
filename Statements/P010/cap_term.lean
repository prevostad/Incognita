/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.BlockCappedUCB
public import Incognita.TransferBandits.LawDrift

/-! # P010, `lem:termB`: the cap is valid for fixed sizes

One frozen statement of the paper P010 (`papers/P010-deterministic-vs-adaptive-sources`); the
docstring of the theorem gives the statement in words and every difference of form with the
paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

/-- [INC-P010, Lemma `lem:termB`] Let `K ≥ 2`, `L ∈ (0,1)^K`, `(ν, ν') ∈ 𝒫_L`, `a` a suboptimal
arm, `k⋆` an optimal arm and `T ≥ 3`. For every `n ∈ ℕ^K` and every `t ≥ 2`, with the source data
`D` of the constant size rule `N' ≡ n`, `P'_{ν'}(Γ_{k⋆}(t) < μ⋆) ≤ t^{-2}`; hence
`E'_{ν'}[E_cap] ≤ ∑_{t ≥ 2} t^{-2} ≤ 0.65`.

Differences of form with the paper:
* arms, `L`, `𝒫_L`, suboptimality and `μ⋆ = bestMean ν` as in
  `Incognita.Statements.P010.bcucb_fixed_sizes`; "`k⋆` optimal" is `(ν k⋆)[id] = bestMean ν`;
  neither the cap nor `E_cap` uses the enumeration of the arms, so the statement has none;
* `P'_{ν'}` is `sourceMeasure ν'` (its real-valued measure `.real`), `D` is
  `sourceData (constSize n)`, `Γ_{k⋆}(t)` is `bcucbCap L D t k⋆` (in `EReal`), compared with
  `μ⋆`; `t^{-2}` is `1 / t ^ 2`;
* `E_cap` is `capTerm L D k⋆ μ⋆ T` (Definition `def:terms`) and `E'_{ν'}` the Bochner integral
  under `sourceMeasure ν'`; the conclusion keeps the final bound `0.65` (the middle term
  `∑_{t ≥ 2} t^{-2} = π²/6 - 1` is a step of the paper's proof). -/
theorem Incognita.Statements.P010.cap_term {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ}
    (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L)
    {a k₀ : α}
    (ha : ∃ b, (ν a)[id] < (ν b)[id]) (hk₀ : (ν k₀)[id] = bestMean ν) {T : ℕ} (hT : 3 ≤ T)
    (n : α → ℕ) :
    (∀ t : ℕ, 2 ≤ t →
      (sourceMeasure ν').real
          {ω | bcucbCap L (sourceData (constSize n) ω) t k₀ < (bestMean ν : EReal)} ≤
        1 / (t : ℝ) ^ 2) ∧
      ∫ ω, (capTerm L (sourceData (constSize n) ω) k₀ (bestMean ν) T : ℝ)
          ∂(sourceMeasure ν') ≤ 0.65 := by
  sorry
