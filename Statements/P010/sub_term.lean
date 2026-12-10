/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.BlockCappedUCB
public import Incognita.TransferBandits.LawDrift

/-! # P010, `lem:termC`: a suboptimal arm sampled enough is not overestimated

One frozen statement of the paper P010 (`papers/P010-deterministic-vs-adaptive-sources`); the
docstring of the theorem gives the statement in words and every difference of form with the
paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

/-- [INC-P010, Lemma `lem:termC`] Let `K ≥ 2`, `L ∈ (0,1)^K`, `(ν, ν') ∈ 𝒫_L`, `a` a suboptimal
arm, `k⋆` an optimal arm and `T ≥ 3`, with `ℓ = ⌈8 log T / Δ_a²⌉`. For every source data `s`,
`E_{π(s),ν}[E_sub] ≤ T^{-3}`, where `π` is `BC-UCB`.

Differences of form with the paper:
* arms, `e`, `L`, `BC-UCB`, `𝒫_L`, suboptimality, `μ⋆ = bestMean ν` and `Δ_a` as in
  `Incognita.Statements.P010.bcucb_fixed_sizes`; "`k⋆` optimal" is `(ν k⋆)[id] = bestMean ν`;
* `E_sub` is `subTerm a μ⋆ ℓ` of the online history with `ℓ = ⌈8 log T / Δ_a²⌉₊`
  (Definition `def:terms`), and `E_{π(s),ν}` is the Bochner integral under
  `onlineKernel (bcucb e L) ν T s`; `T^{-3}` is `1 / T ^ 3`;
* the source data `s` is any element of `Source α`. -/
theorem Incognita.Statements.P010.sub_term {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ} (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L) {a k₀ : α}
    (ha : ∃ b, (ν a)[id] < (ν b)[id]) (hk₀ : (ν k₀)[id] = bestMean ν) {T : ℕ} (hT : 3 ≤ T)
    (s : Source α) :
    ∫ h, (subTerm a (bestMean ν) ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊ h : ℝ)
        ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T s) ≤ 1 / (T : ℝ) ^ 3 := by
  sorry
