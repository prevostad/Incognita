/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferAlgorithm
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P002, lem:sub-reduction: the reduction for the suboptimal arm

[INC-P002, Lemma (lem:sub-reduction)]. In the setting of def:proof-notation, let `ε` be admissible
and, for `s ≥ 1`,
`Φ_s := min_{(q, q') ∈ Γ_a(μ⋆ - ε)} [s KL(ν̂_{a,s}, q) + N'_a KL(ν̂'_a, q')]`, where `ν̂_{a,s}` is
the empirical law of the first `s` values `X_{a,1}, …, X_{a,s}` of the stack of arm `a`. Then
`B_T ≤ ∑_{s=1}^{T} 𝟙(Φ_s ≤ δ_T) ≤ B^0_T := ∑_{s=1}^{T} 𝟙(s K_S(ν̂_{a,s}, μ⋆ - ε) ≤ δ_T)`, where
`B_T = ∑_{t=K}^{T-1} 𝟙(A_{t+1} = a, U_a(t) ≥ μ⋆ - ε)`.

Differences of form with the paper: the setting is that of
`Incognita.Statements.P002.decomposition` (lem:decomposition). The statement is pathwise and reads
the stack of arm `a` beyond the rewards observed by the learner, so it is stated on the paper's
model of def:model, the stacks: for every source data `s` of the game at horizon `T` (sizes
`s.1 = N'(T)`, values `s.2 k j`, `j < N'_k`), the online phase is LML's array model
`Bandits.ArrayModel` [LS, Section 4.6] of the section of KL-UCB-`d`-Transfer at `s` (an LML bandit
algorithm `alg` playing `π_n(s, ·)`; it exists:
`Incognita.TransferBandits.exists_algorithm_section`):
the randomisation `ω.1 : ℕ → [0,1]` and the stacks `ω.2 : ℕ → α → ℝ` of law
`arrayMeasure ν`, the value `ω.2 j a` being the paper's `X_{a,j+1}` and the reward of a pull of `a`
the next unread value of its stack. Rounds are 0-based: the paper's `A_{t+1}` is
`ArrayModel.action alg t ω`, and `U_a(t)` is computed from `s` and the history of the first `t`
rounds, `statIndex 𝓕 L t (lawStat S t (s, histPairs (ArrayModel.hist alg ω t))) a`. The
empirical laws are those of the algorithm: `ν̂_{a,m} = empVec (y ↦ #{j < m : ω.2 j a = y}) m`,
`ν̂'_a = empVec (y ↦ #{j < N'_a : s.2 a j = y}) N'_a`. `Φ_m` is the infimum in `ℝ≥0∞` over
`Γ_a(μ⋆ - ε) = altPairs 𝓕 (L a) (μ⋆ - ε)` (the paper's minimum, attained by its Step 1), with the
products in `ℝ≥0∞`; `δ_T` enters through `ENNReal.ofReal`; the sums over `s ∈ {1, …, T}` are the
numbers of `m ∈ [1, T]` satisfying the condition. The inequalities are stated almost surely under
`arrayMeasure ν`: the learner pulls the arms of the first `K` rounds and a maximiser of the index
only almost surely. `[DecidableEq α]` only states `A_{t+1} = a` (LML's array model needs it).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:sub-reduction`] For every admissible `ε`, every source data of the game
at horizon `T` and the section of the learner at it, almost surely in the stack model,
`B_T ≤ ∑_{s=1}^T 𝟙(Φ_s ≤ δ_T) ≤ B^0_T`. -/
theorem sub_reduction
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (hν' : ν' ∈ supportBandits S α)
    {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (N' : ℕ → α → ℕ) {a : α} (ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hεa : ε < bestMean ν - (ν a)[id])
    (T : ℕ) (s : Source α) (hs : s.1 = N' T) (alg : Algorithm Unit α ℝ)
    (halg : ∀ n (x : Fin n → α × ℝ),
      alg.policy n (pairsHist x, ()) = (klucbLawTransfer 𝓕 L).policy n (s, x)) :
    let Φ : ℕ → Bandits.ArrayModel.ProbSpace α ℝ → ℝ≥0∞ := fun m ω ↦
      ⨅ p ∈ altPairs 𝓕 (L a) (bestMean ν - ε),
        (m : ℝ≥0∞) * vecKL (empVec (fun y : S ↦ ∑ j ∈ Finset.range m,
          if ω.2 j a = (y : ℝ) then 1 else 0) m) p.1 +
        (N' T a : ℝ≥0∞) * vecKL (empVec (fun y : S ↦ ∑ j ∈ Finset.range (N' T a),
          if s.2 a j = (y : ℝ) then 1 else 0) (N' T a)) p.2
    ∀ᵐ ω ∂(Bandits.ArrayModel.arrayMeasure ν),
      ((Finset.Ico (Fintype.card α) T).filter fun t ↦
          Bandits.ArrayModel.action alg t ω = a ∧ ((bestMean ν - ε : ℝ) : EReal) ≤
            statIndex 𝓕 L t (lawStat S t (s, histPairs (Bandits.ArrayModel.hist alg ω t))) a).card ≤
        ((Finset.Icc 1 T).filter fun m ↦ Φ m ω ≤ ENNReal.ofReal (explorationRate T)).card ∧
      ((Finset.Icc 1 T).filter fun m ↦ Φ m ω ≤ ENNReal.ofReal (explorationRate T)).card ≤
        ((Finset.Icc 1 T).filter fun m : ℕ ↦ (m : ℝ≥0∞) * vecKs S (empVec (fun y : S ↦
          ∑ j ∈ Finset.range m, if ω.2 j a = (y : ℝ) then 1 else 0) m) (bestMean ν - ε) ≤
            ENNReal.ofReal (explorationRate T)).card := by
  sorry

end Incognita.Statements.P002
