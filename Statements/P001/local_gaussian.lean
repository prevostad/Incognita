/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `cor:four-c`: the local Gaussian minimax regret on boxes

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Corollary `cor:four-c`] Let `K ≥ 2`. For every `M > 0`,
`V_K([-M, M]^K) = lim_{T → ∞} T^{-1/2} inf_π sup_{h ∈ [-M, M]^K} R_T(π, (𝒩(h_k / √T, 1))_k)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]` (for
  the limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a
  `Kernel α ℝ`); `ℝ^K` is `α → ℝ` and `[-M, M]^K` is `Set.univ.pi fun _ ↦ Set.Icc (-M) M`.
* `inf_π sup_{h ∈ [-M, M]^K} R_T(π, (𝒩(h_k / √T, 1))_k)` is `minimaxRegret E_T T` (Definition
  `def:regret`), in `[0, ∞]`, where `E_T` is the set of the instances
  `gaussianBandit (fun k ↦ h_k / √T) 1` (LMLExplore: arm `k` has law `𝒩(h_k / √T, 1)`) for `h` in
  the box: LML learners `Algorithm Unit α ℝ` (the paper's `T`-round policies), rounds
  `0, …, T - 1` (the paper's `1, …, T`).
* `V_K([-M, M]^K)` is `LimitGame.valueOn α` of the box (Definition `def:batched`), in `[0, ∞]`.
* The limit is in eventual form (Section `sec:setting`): `c √T ≤ R(T)` eventually for every
  `c < V_K([-M, M]^K)`, and `R(T) ≤ c √T` eventually for every `c > V_K([-M, M]^K)`, with
  `c ∈ [0, ∞]`. -/
theorem Incognita.Statements.P001.local_gaussian
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {M : ℝ} (hM : 0 < M) :
    (∀ c < Incognita.StochasticBandits.LimitGame.valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M),
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          ((fun h : α → ℝ ↦ LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / Real.sqrt T) 1) ''
            Set.univ.pi fun _ ↦ Set.Icc (-M) M) T) ∧
    (∀ c > Incognita.StochasticBandits.LimitGame.valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M),
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          ((fun h : α → ℝ ↦ LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / Real.sqrt T) 1) ''
            Set.univ.pi fun _ ↦ Set.Icc (-M) M) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) := by
  sorry
