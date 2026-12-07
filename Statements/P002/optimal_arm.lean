/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftRate
public import Incognita.TransferBandits.LawTransferAlgorithm
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Data.Fin.Tuple.Take

/-! # P002, lem:optimal-arm: the rounds at which the index of the optimal arm is low

[INC-P002, Lemma (lem:optimal-arm)]. In the setting of def:proof-notation, let `ε` be admissible,
`η := min {1, L_{i⋆} - d(ν_{i⋆}, ν'_{i⋆})}` (the margin of def:proof-notation),
`θ := min (ε, η/2)`, let `C₁` be the constant of lem:source for `p' = ν'_{i⋆}` and this `η`,
`C₁ = 1 + sup_{n' ≥ 0} (n' + 1)^|S| exp (-n' (η/2) κ_{p'}(η/2))`, and let
`C₂ := ∑_{s ≥ 1} (s + 1)^|S| exp (-s θ κ_{ν_{i⋆}}(θ)) < ∞`. Then, for every `T ≥ 3` and every
sequence of source sizes, `E A_T ≤ C₁ (1 + C₂ (1 + log log T))`, where
`A_T = ∑_{t=K}^{T-1} 𝟙(U_{i⋆}(t) < μ⋆ - ε)`.

Differences of form with the paper: the conventions of `Incognita.Statements.P002.decomposition`
(lem:decomposition) for the setting, the game at horizon `T`, the 0-based rounds and `A_T`. `E` is
the lower integral under the law of the game at horizon `T` with the sizes `N'(T)`; "every sequence
of source sizes" is the universally quantified `N'`. The constants are computed in `ℝ≥0∞`, with
`κ` the rate `tvRate` of lem:types (c) and `exp (-x)` for `x ∈ [0, ∞]` written `EReal.exp (-x)`
(`e^{-∞} = 0`); the sum over `s ≥ 1` is written over `s + 1`, `s ∈ ℕ`; "`C₂ < ∞`" is the first
conjunct. `log log T ≥ 0` for `T ≥ 3` enters through `ENNReal.ofReal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:optimal-arm`] For every admissible `ε`, `C₂ < ∞` and, for every `T ≥ 3`
and every sequence of source sizes, `E A_T ≤ C₁ (1 + C₂ (1 + log log T))`. -/
theorem optimal_arm
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (hν' : ν' ∈ supportBandits S α)
    {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    {a : α} (ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hεa : ε < bestMean ν - (ν a)[id]) :
    let η : ℝ := min 1 (L i - ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)))
    let θ : ℝ := min ε (η / 2)
    let C₁ : ℝ≥0∞ := 1 + ⨆ m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card *
      EReal.exp (-(((m : ℝ≥0∞) * ENNReal.ofReal (η / 2) *
        tvRate (lawVec S (ν' i)) (η / 2) : ℝ≥0∞) : EReal))
    let C₂ : ℝ≥0∞ := ∑' s : ℕ, ((s : ℝ≥0∞) + 1 + 1) ^ S.card *
      EReal.exp (-((((s : ℝ≥0∞) + 1) * ENNReal.ofReal θ * tvRate (lawVec S (ν i)) θ : ℝ≥0∞) :
        EReal))
    C₂ < ∞ ∧ ∀ (N' : ℕ → α → ℕ) (T : ℕ), 3 ≤ T →
      ∫⁻ x, ((Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧
          statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.2.le x.2)) i <
            ((bestMean ν - ε : ℝ) : EReal)).card : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T) ≤
      C₁ * (1 + C₂ * (1 + ENNReal.ofReal (Real.log (Real.log T)))) := by
  sorry

end Incognita.Statements.P002
