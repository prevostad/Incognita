/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferAlgorithm

/-! # P002, lem:index: the index is attained

[INC-P002, Lemma (lem:index)]. For every `t ≥ K` and every arm `k`, the set in the definition of
the index `U_k(t)` (eq:index),
`{(q, q') ∈ 𝒫_S² : d(q, q') ≤ L_k, N_k(t) KL(ν̂_k(t), q) + N'_k KL(ν̂'_k, q') ≤ δ_t}`, is compact;
when it is nonempty, the maximum of `m` on it is attained.

Differences of form with the paper: the conventions of `Incognita.Statements.P002.upper_bound_klucb`
and of the algorithm `klucbLawTransfer` (def:algo): the support `S ⊆ [0,1]` with `2 ≤ S.card`, the
arms `α` with `2 ≤ Fintype.card α`, `d = ipm 𝓕` with `IsTestClass 𝓕`, the bounds `L > 0`. The data
at the end of round `t` are any source data and history of `t` rounds
`x : Source α × (Fin t → α × ℝ)`, read by the algorithm through the statistics `z = lawStat S t x`:
`N'_k = z.1 k`, `ν̂'_k = empVec (z.2.1 k) (z.1 k)`, `N_k(t) = z.2.2.1 k` and
`ν̂_k(t) = empVec (z.2.2.2 k) (z.2.2.1 k)`; the set is the one whose supremum is
`statIndex 𝓕 L t z k` (`lawIndex`), with the products `N KL` in `ℝ≥0∞` and `δ_t` compared through
`ENNReal.ofReal`. "The maximum of `m` is attained" is: some pair of the set has a first component
whose mean is at least that of every pair of the set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:index`] For `t ≥ K`, the set defining the index `U_k(t)` is compact, and
the maximum of the mean on it is attained when it is nonempty. -/
theorem index_attained
    {α : Type*} [Fintype α] [MeasurableSpace α] (hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {t : ℕ} (ht : Fintype.card α ≤ t) (x : Source α × (Fin t → α × ℝ)) (k : α) :
    let z := lawStat S t x
    let I : Set ((S → ℝ) × (S → ℝ)) := {p | p.1 ∈ probVecs S ∧ p.2 ∈ probVecs S ∧
      ipm 𝓕 p.1 p.2 ≤ L k ∧
      (z.2.2.1 k : ℝ≥0∞) * vecKL (empVec (z.2.2.2 k) (z.2.2.1 k)) p.1 +
        (z.1 k : ℝ≥0∞) * vecKL (empVec (z.2.1 k) (z.1 k)) p.2 ≤
          ENNReal.ofReal (explorationRate t)}
    IsCompact I ∧ (I.Nonempty → ∃ p ∈ I, ∀ p' ∈ I, vecMean p'.1 ≤ vecMean p.1) := by
  sorry

end Incognita.Statements.P002
