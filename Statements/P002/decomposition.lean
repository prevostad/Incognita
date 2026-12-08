/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferAlgorithm
public import Mathlib.Data.Fin.Tuple.Take

/-! # P002, lem:decomposition: the decomposition of the pulls of a suboptimal arm

[INC-P002, Lemma (lem:decomposition)]. In the setting of def:proof-notation (`S`, `d = d_𝓕`,
`K ≥ 2`, `L ∈ (0,∞)^K`, `(ν, ν') ∈ 𝒫_S^K × 𝒫_S^K`, an arm `i⋆` with `μ_{i⋆} = μ⋆` and
`d(ν_{i⋆}, ν'_{i⋆}) < L_{i⋆}`, deterministic source sizes `N'(T)`, the learner
KL-UCB-`d`-Transfer, an arm `a` with `μ_a < μ⋆`), for every admissible `ε` (`ε ∈ (0, 1]`,
`ε < Δ_a = μ⋆ - μ_a`) and every `T ≥ K`,
`N_a(T) ≤ 1 + A_T + B_T`, with `A_T = ∑_{t=K}^{T-1} 𝟙(U_{i⋆}(t) < μ⋆ - ε)` and
`B_T = ∑_{t=K}^{T-1} 𝟙(A_{t+1} = a, U_a(t) ≥ μ⋆ - ε)`.

Differences of form with the paper: the conventions of `Incognita.Statements.P002.upper_bound_klucb`
(the support `S`, the arms `α`, the kernels carried by `S`, `μ⋆ = bestMean ν`, the game at horizon
`T` being `gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T` of [INC-P003], on the
pairs `x = (source data, online history of T rounds)`). Rounds are 0-based: the paper's round
`t + 1` is the Lean round `t : Fin T`, so `A_{t+1}` is `(x.2 t).1`, and `U_k(t)`, the index at the
end of the paper's round `t`, is computed from the source data and the first `t` rounds,
`statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t _ x.2)) k`, a value in `EReal` compared with
`μ⋆ - ε`; `N_a(T)` is `onlineCount a x.2`, and the sums over `t ∈ {K, …, T - 1}` are the numbers of
`t : Fin T` with `K ≤ t` satisfying the condition. The paper's decomposition is deterministic; in
Lean the learner pulls the arms of the first `K` rounds and a maximiser of the index only almost
surely (its kernels are measures), so the inequality is stated almost surely under the law of the
game. `[DecidableEq α]` only states the conditions `A_{t+1} = a`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:decomposition`] For every admissible `ε` and every `T ≥ K`, almost surely
under the law of the game, `N_a(T) ≤ 1 + A_T + B_T`. -/
theorem decomposition
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (hν' : ν' ∈ supportBandits S α)
    {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    (N' : ℕ → α → ℕ) {a : α} (ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hεa : ε < bestMean ν - (ν a)[id])
    (T : ℕ) (hT : Fintype.card α ≤ T) :
    ∀ᵐ x ∂(gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T),
      onlineCount a x.2 ≤ 1 +
        (Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧
          statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.2.le x.2)) i <
            ((bestMean ν - ε : ℝ) : EReal)).card +
        (Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ (x.2 t).1 = a ∧
          ((bestMean ν - ε : ℝ) : EReal) ≤
            statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.2.le x.2)) a).card := by
  sorry

end Incognita.Statements.P002
