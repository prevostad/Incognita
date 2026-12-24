/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferAlgorithm
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P002, lem:sub-reduction: the programme `Φ_s` is a minimum

[INC-P002, Lemma (lem:sub-reduction), the definition of `Φ_s`]. In the setting of
def:proof-notation, let `ε` be admissible and, for `s ≥ 1`,
`Φ_s := min_{(q, q') ∈ Γ_a(μ⋆ - ε)} [s KL(ν̂_{a,s}, q) + N'_a KL(ν̂'_a, q')]`, where `ν̂_{a,s}` is
the empirical law of the first `s` values of the stack of arm `a`. The claim stated here is that
this minimum exists, that is, is attained (Step 1 of the paper's proof; entry SC2 of
`statement-corrections.md`): `Incognita.Statements.P002.sub_reduction`, which has the inequalities
of the lemma, writes `Φ_s` as an infimum.

Differences of form with the paper: the conventions are those of
`Incognita.Statements.P002.sub_reduction`: the source data of the game at horizon `T` are any `s`
with sizes `s.1 = N'(T)` and values `s.2 k j`, `j < N'_k`; the stacks are the component `ω.2` of a
point `ω` of LML's array model, the value `ω.2 j a` being the paper's `X_{a,j+1}`; the paper's index
`s` is `m`; the empirical laws are `ν̂_{a,m} = empVec (y ↦ #{j < m : ω.2 j a = y}) m` and
`ν̂'_a = empVec (y ↦ #{j < N'_a : s.2 a j = y}) N'_a`; `Γ_a(μ⋆ - ε)` is
`altPairs 𝓕 (L a) (μ⋆ - ε)`, and the products are in `ℝ≥0∞`. `Φ_m` reads the source data and the
stack of `a` only, not the actions, so the learner of the setting does not enter (as in
`Incognita.Statements.P002.sub_kl`), and the claim is for every point `ω` of the model, not only
almost surely. "The minimum is attained" is: some pair of `Γ_a(μ⋆ - ε)` has an objective equal to
the infimum over `Γ_a(μ⋆ - ε)`, the `Φ_m` of `sub_reduction`; in particular `Γ_a(μ⋆ - ε)` is
nonempty.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:sub-reduction`, the definition of `Φ_s`] For every admissible `ε`, every
source data of the game at horizon `T`, every value of the stacks and every `s ≥ 1`, the minimum
over `Γ_a(μ⋆ - ε)` that defines `Φ_s` is attained. -/
theorem sub_reduction_attained
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (hν' : ν' ∈ supportBandits S α)
    {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (N' : ℕ → α → ℕ) {a : α} (ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hεa : ε < bestMean ν - (ν a)[id])
    (T : ℕ) (s : Source α) (hs : s.1 = N' T) :
    let Ψ : ℕ → Bandits.ArrayModel.ProbSpace α ℝ → (S → ℝ) × (S → ℝ) → ℝ≥0∞ := fun m ω p ↦
      (m : ℝ≥0∞) * vecKL (empVec (fun y : S ↦ ∑ j ∈ Finset.range m,
        if ω.2 j a = (y : ℝ) then 1 else 0) m) p.1 +
      (N' T a : ℝ≥0∞) * vecKL (empVec (fun y : S ↦ ∑ j ∈ Finset.range (N' T a),
        if s.2 a j = (y : ℝ) then 1 else 0) (N' T a)) p.2
    ∀ (ω : Bandits.ArrayModel.ProbSpace α ℝ) (m : ℕ), 1 ≤ m →
      ∃ p ∈ altPairs 𝓕 (L a) (bestMean ν - ε),
        Ψ m ω p = ⨅ p' ∈ altPairs 𝓕 (L a) (bestMean ν - ε), Ψ m ω p' := by
  sorry

end Incognita.Statements.P002
