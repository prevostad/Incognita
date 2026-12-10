/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.BlockCappedUCB
public import Incognita.TransferBandits.LawDrift

/-! # P010, `lem:decomposition`: the deterministic decomposition of the count of `BC-UCB`

One frozen statement of the paper P010 (`papers/P010-deterministic-vs-adaptive-sources`); the
docstring of the theorem gives the statement in words and every difference of form with the
paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

/-- [INC-P010, Lemma `lem:decomposition`] Let `K ≥ 2`, `L ∈ (0,1)^K`, `(ν, ν') ∈ 𝒫_L`, `a` a
suboptimal arm, `k⋆` an optimal arm and `T ≥ 3`, with `ℓ = ⌈8 log T / Δ_a²⌉` and the terms `E_on`,
`E_cap`, `E_sub` of Definition `def:terms`. For every source data `s` and every realisation of the
stacks, the game of `BC-UCB` with source data `s` in the stack model satisfies
`N_a(T) ≤ ℓ + E_on + E_cap + E_sub`.

Differences of form with the paper:
* arms, `e`, `L`, `BC-UCB`, `𝒫_L`, suboptimality, `μ⋆ = bestMean ν` and `Δ_a` as in
  `Incognita.Statements.P010.bcucb_fixed_sizes`; "`k⋆` optimal (`μ_{k⋆} = μ⋆`)" is
  `(ν k⋆)[id] = bestMean ν`;
* a realisation of the stacks is any `X : α → ℕ → ℝ` (`X k u` the paper's `X_{k,u+1}`), and the
  history of the game of `BC-UCB` with source data `s` in the stack model is
  `stackHist (fun n h ↦ bcucbArm e L n (s, h)) X T` (`BC-UCB` at `s` is deterministic with these
  choice functions; Definition `def:stack`);
* `ℓ` is `⌈8 log T / Δ_a²⌉₊`, and `E_on`, `E_cap`, `E_sub` are `onlineTerm k⋆ μ⋆`,
  `capTerm L s k⋆ μ⋆ T` and `subTerm a μ⋆ ℓ` of the history (rounds `t ∈ [K, T)`, 0-based, the
  paper's `t = K, …, T - 1`). -/
theorem Incognita.Statements.P010.decomposition {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ} (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L) {a k₀ : α}
    (ha : ∃ b, (ν a)[id] < (ν b)[id]) (hk₀ : (ν k₀)[id] = bestMean ν) {T : ℕ} (hT : 3 ≤ T)
    (s : Source α) (X : α → ℕ → ℝ) :
    onlineCount a (stackHist (fun n h ↦ bcucbArm e L n (s, h)) X T) ≤
      ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊ +
        onlineTerm k₀ (bestMean ν) (stackHist (fun n h ↦ bcucbArm e L n (s, h)) X T) +
        capTerm L s k₀ (bestMean ν) T +
        subTerm a (bestMean ν) ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊
          (stackHist (fun n h ↦ bcucbArm e L n (s, h)) X T) := by
  sorry
