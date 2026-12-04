/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `prop:u-local`(i): the local Gaussian minimax regret, lower bound at every horizon

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:u-local`(i)] Let `K ≥ 2` and `H ⊆ ℝ^K` compact. For every
`T ≥ 1`, `R_H^G(T) ≥ √T V_K(H)`, where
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
* `V_K(H)` is `LimitGame.valueOn α H` (Definition `def:batched`), in `[0, ∞]`; the factor `√T`
  is embedded by `ENNReal.ofReal`.
* The paper writes the bound as `√T V^♭(H) = √T V_K(H)`; the batched value `V^♭(H)` is not
  defined in Lean (Definition `def:g-pol`, `blueprint.md`, Open problems), and the identity
  `V^♭(H) = V_K(H)` is Proposition `prop:four`(b): the bound by `√T V_K(H)` is stated. -/
theorem Incognita.Statements.P001.local_gaussian_lower
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {H : Set (α → ℝ)} (hH : IsCompact H) (T : ℕ) (hT : 1 ≤ T) :
    ENNReal.ofReal (Real.sqrt T) * Incognita.StochasticBandits.LimitGame.valueOn α H ≤
      Incognita.StochasticBandits.minimaxRegret
        ((fun h : α → ℝ ↦ LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / Real.sqrt T) 1) '' H)
        T := by
  sorry
