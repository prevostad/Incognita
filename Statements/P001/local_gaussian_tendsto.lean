/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `prop:u-local`(ii): the limit of the local Gaussian minimax regret

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:u-local`(ii)] Let `K ≥ 2` and `H ⊆ ℝ^K` compact. Then
`R_H^G(T) / √T → V_K(H)` as `T → ∞`, where
`R_H^G(T) := inf_π sup_{h ∈ H} R_T(π, (𝒩(h_k / √T, 1))_k)` is the local Gaussian minimax
regret.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]` (for
  the limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a
  `Kernel α ℝ`); `ℝ^K` is `α → ℝ`.
* `R_H^G(T)` is `minimaxRegret E_T T` (Definition `def:regret`), in `[0, ∞]`, where `E_T` is the
  set of the instances `gaussianBandit (fun k ↦ h_k / √T) 1` (LMLExplore: arm `k` has law
  `𝒩(h_k / √T, 1)`) for `h ∈ H`: the infimum over LML learners `Algorithm Unit α ℝ` (the paper's
  `T`-round policies) of the supremum over `h ∈ H` of the expected regret of the rounds
  `0, …, T - 1` (the paper's `1, …, T`).
* `V_K(H)` is `LimitGame.valueOn α H` (Definition `def:batched`), in `[0, ∞]`.
* The limit is in eventual form (Section `sec:setting`): `c √T ≤ R_H^G(T)` eventually for every
  `c < V_K(H)`, and `R_H^G(T) ≤ c √T` eventually for every `c > V_K(H)`, with `c ∈ [0, ∞]`. -/
theorem Incognita.Statements.P001.local_gaussian_tendsto
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {H : Set (α → ℝ)} (hH : IsCompact H) :
    (∀ c < Incognita.StochasticBandits.LimitGame.valueOn α H,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          ((fun h : α → ℝ ↦ LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / Real.sqrt T) 1) '' H)
          T) ∧
    (∀ c > Incognita.StochasticBandits.LimitGame.valueOn α H,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          ((fun h : α → ℝ ↦ LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / Real.sqrt T) 1) '' H)
          T ≤
        c * ENNReal.ofReal (Real.sqrt T)) := by
  sorry
