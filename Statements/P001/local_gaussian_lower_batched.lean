/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGameStrong

/-! # P001, `prop:u-local`(i): local Gaussian minimax regret lower bound by `V^♭`

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:u-local`(i), batched value `V^♭`] Let `K ≥ 2` and `H ⊆ ℝ^K`
compact. For every `T ≥ 1`, `R_H^G(T) ≥ √T V^♭(H) = √T V_K(H)`, where
`R_H^G(T) := inf_π sup_{h ∈ H} R_T(π, (𝒩(h_k / √T, 1))_k)` is the local Gaussian minimax regret.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]`,
  `[MeasurableSpace α] [MeasurableSingletonClass α]`; `ℝ^K` is `α → ℝ`.
* The strong model is any `(Ω, P, U, Y)` with `IsStrongModel α P U Y` (Definition `def:g-pol`);
  `V^♭(H)` is `LimitGame.batchedValueOn α P U Y H` and `V_K(H)` is `LimitGame.valueOn α H`, in
  `[0, ∞]`.
* `R_H^G(T)` is `minimaxRegret E_T T` with `E_T` the image of `H` by
  `h ↦ gaussianBandit (fun k ↦ h k / √T) 1`, as in `local_gaussian_lower`.
* The bound `√T V_K(H) ≤ R_H^G(T)` is already frozen in `local_gaussian_lower`; this statement
  freezes the batched-value inequality `√T V^♭(H) ≤ R_H^G(T)` and the equality
  `√T V^♭(H) = √T V_K(H)` of `prop:u-local`(i). -/
theorem Incognita.Statements.P001.local_gaussian_lower_batched
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    {H : Set (α → ℝ)} (hH : IsCompact H) (T : ℕ) (hT : 1 ≤ T) :
    ENNReal.ofReal (Real.sqrt T) *
        Incognita.StochasticBandits.LimitGame.batchedValueOn α P U Y H ≤
      Incognita.StochasticBandits.minimaxRegret
        ((fun h : α → ℝ ↦ LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / Real.sqrt T) 1) '' H)
        T ∧
    ENNReal.ofReal (Real.sqrt T) *
        Incognita.StochasticBandits.LimitGame.batchedValueOn α P U Y H =
      ENNReal.ofReal (Real.sqrt T) * Incognita.StochasticBandits.LimitGame.valueOn α H := by
  sorry
