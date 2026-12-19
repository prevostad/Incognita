/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.EmbedGaussian
public import Incognita.P001.FourBatched

/-! # P001, `prop:u-local`(i): the local Gaussian lower bound by the batched value

The proof of the frozen statement `Incognita.Statements.P001.local_gaussian_lower_batched`:
`V^♭(H) = V_K(H)` for a compact `H` (`four_batched`, `prop:four`(b)) and the bound
`√T V_K(H) ≤ R_H^G(T)` (`local_gaussian_lower`).

## Main statements

* `Incognita.P001.local_gaussian_lower_batched` [INC-P001, Proposition `prop:u-local`(i)].
-/

@[expose] public section

namespace Incognita.P001

/-- [INC-P001, Proposition `prop:u-local`(i), batched value `V^♭`] Let `K ≥ 2` and `H ⊆ ℝ^K`
compact. For every `T ≥ 1`, `R_H^G(T) ≥ √T V^♭(H) = √T V_K(H)`, where
`R_H^G(T) = inf_π sup_{h ∈ H} R_T(π, (𝒩(h_k / √T, 1))_k)`: `V^♭(H) = V_K(H)` is `four_batched`,
and the bound by `√T V_K(H)` is `local_gaussian_lower`. -/
theorem local_gaussian_lower_batched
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
  rw [(four_batched P U Y hM).1 H hH]
  exact ⟨local_gaussian_lower hH T hT, rfl⟩

end Incognita.P001
