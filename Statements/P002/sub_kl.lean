/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftRate
public import Incognita.TransferBandits.LawTransferAlgorithm
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! # P002, lem:sub-kl: the KL-UCB term of the suboptimal arm

[INC-P002, Lemma (lem:sub-kl)]. In the setting of def:proof-notation, let `ε` be admissible and
`𝒦_ε := K_S(ν_a, μ⋆ - ε)`. Then `𝒦_ε ∈ (0, ∞)`, and for every `ξ ∈ (0, 𝒦_ε)` there is
`ϱ_ξ > 0` such that, for every `T ≥ 3`, `E B^0_T ≤ δ_T / (𝒦_ε - ξ) + C₃`, with
`C₃ := ∑_{s ≥ 1} (s + 1)^|S| e^{-s κ_{ν_a}(ϱ_ξ)} < ∞`, where
`B^0_T = ∑_{s=1}^{T} 𝟙(s K_S(ν̂_{a,s}, μ⋆ - ε) ≤ δ_T)` (lem:sub-reduction).

Differences of form with the paper: the setting and the stack model are those of
`Incognita.Statements.P002.sub_reduction` (lem:sub-reduction): `B^0_T` reads the stack
`ω.2 j a` (`j < s`) of arm `a` in LML's array model, of law `arrayMeasure ν`, and `E` is the lower
integral under it (`B^0_T` reads no source data and no action, so no learner enters). `𝒦_ε` is
`vecKs` in `ℝ≥0∞`, `ξ` is real (`ofReal ξ < 𝒦_ε`), and `𝒦_ε - ξ` is `𝒦_ε.toReal - ξ` (`𝒦_ε` is
finite). `C₃` is computed in `ℝ≥0∞`, with `κ` the rate `tvRate` of lem:types (c) and `e^{-x}` for
`x ∈ [0, ∞]` written `EReal.exp (-x)`; the sum over `s ≥ 1` is written over `s + 1`, `s ∈ ℕ`;
"`C₃ < ∞`" is a conjunct.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:sub-kl`] For every admissible `ε`, `𝒦_ε ∈ (0, ∞)`, and for every
`ξ ∈ (0, 𝒦_ε)` some `ϱ_ξ > 0` gives `C₃ < ∞` and `E B^0_T ≤ δ_T / (𝒦_ε - ξ) + C₃` for `T ≥ 3`. -/
theorem sub_kl
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (hν' : ν' ∈ supportBandits S α)
    {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (N' : ℕ → α → ℕ) {a : α} (ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hεa : ε < bestMean ν - (ν a)[id]) :
    0 < vecKs S (lawVec S (ν a)) (bestMean ν - ε) ∧
      vecKs S (lawVec S (ν a)) (bestMean ν - ε) < ∞ ∧
      ∀ ξ : ℝ, 0 < ξ → ENNReal.ofReal ξ < vecKs S (lawVec S (ν a)) (bestMean ν - ε) →
        ∃ ϱ : ℝ, 0 < ϱ ∧
          (∑' s : ℕ, ((s : ℝ≥0∞) + 1 + 1) ^ S.card *
            EReal.exp (-((((s : ℝ≥0∞) + 1) * tvRate (lawVec S (ν a)) ϱ : ℝ≥0∞) : EReal))) < ∞ ∧
          ∀ T : ℕ, 3 ≤ T →
            ∫⁻ ω, (((Finset.Icc 1 T).filter fun m : ℕ ↦ (m : ℝ≥0∞) * vecKs S
                (empVec (fun y : S ↦ ∑ j ∈ Finset.range m,
                  if ω.2 j a = (y : ℝ) then 1 else 0) m) (bestMean ν - ε) ≤
                ENNReal.ofReal (explorationRate T)).card : ℝ≥0∞)
              ∂(Bandits.ArrayModel.arrayMeasure ν) ≤
            ENNReal.ofReal (explorationRate T /
                ((vecKs S (lawVec S (ν a)) (bestMean ν - ε)).toReal - ξ)) +
              ∑' s : ℕ, ((s : ℝ≥0∞) + 1 + 1) ^ S.card *
                EReal.exp (-((((s : ℝ≥0∞) + 1) * tvRate (lawVec S (ν a)) ϱ : ℝ≥0∞) : EReal)) := by
  sorry

end Incognita.Statements.P002
