/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P003.PriorGame
public import Incognita.TransferBandits.SourceClasses

/-! # P010, `thm:main`(a): the classes of consistent learners are nested

Proof of [INC-P010, Theorem `thm:main`(a)]: `𝒞_L ⊆ 𝒞^game_L ⊆ 𝒞^det_L`.

* The counts of prior bandit games form source strategies [INC-P003, `lem:prior-game` (b)], so a
  learner of `𝒞_L` is consistent against them.
* Every deterministic strategy is a strategy of prior bandit games
  (`deterministicStrategies_subset_priorGameStrategies`): the sizes `n` are the counts of the
  non-adaptive game that pulls each arm `k` exactly `n k` times, one arm after the other
  (`PriorStrategy.exists_counts_eq`), as in the paper's proof.

## Main statements

* `Incognita.P010.classes_nested`: the frozen statement `Incognita.Statements.P010.classes_nested`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita.TransferBandits

variable {α : Type*} [MeasurableSpace α] [DecidableEq α]

/-- The state of a non-adaptive prior game, which pulls the arm `l.getD r a₀` at the round `r`,
counts after `r ≤ l.length` rounds the occurrences of each arm in the first `r` entries of `l`. -/
private lemma state_fst_eq_count (l : List α) (a₀ : α) (g : PriorStrategy α)
    (hg : ∀ r p, g.act r p = l.getD r a₀) (ω : SourceSpace α) :
    ∀ r, r ≤ l.length → ∀ k, (g.state ω r).1 k = (l.take r).count k
  | 0, _, k => by simp
  | r + 1, hr, k => by
    have ih := state_fst_eq_count l a₀ g hg ω r (Nat.le_of_succ_le hr)
    have hlt : r < l.length := hr
    rw [PriorStrategy.state_succ]
    simp only [hg]
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, List.count_append, ← ih,
      List.getD_eq_getElem _ _ hlt]
    by_cases hk : l[r] = k
    · subst hk
      simp
    · rw [Function.update_of_ne (Ne.symm hk)]
      simp [hk]

/-- Deterministic sizes are the counts of a prior bandit game [INC-P010, proof of
`thm:main`(a)]: the non-adaptive game that pulls each arm `k` exactly `n k` times, the arms one
after the other, has the counts `n` at every point of the source space after `∑ k, n k`
rounds. -/
lemma PriorStrategy.exists_counts_eq [Finite α] [Nonempty α] (n : α → ℕ) :
    ∃ (g : PriorStrategy α) (T' : ℕ), ∀ ω, g.counts T' ω = n := by
  have := Fintype.ofFinite α
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let l : List α := Finset.univ.toList.flatMap fun k ↦ List.replicate (n k) k
  let g : PriorStrategy α := ⟨fun r _ ↦ l.getD r a₀, fun _ ↦ measurable_const⟩
  refine ⟨g, l.length, fun ω ↦ funext fun k ↦ ?_⟩
  rw [PriorStrategy.counts, state_fst_eq_count l a₀ g (fun _ _ ↦ rfl) ω l.length le_rfl k,
    List.take_length, List.count_flatMap, Finset.sum_map_toList]
  simp [List.count_replicate]

/-- Every deterministic strategy is a strategy of prior bandit games [INC-P010, proof of
`thm:main`(a)]. -/
lemma deterministicStrategies_subset_priorGameStrategies [Finite α] [Nonempty α] :
    (deterministicStrategies : Set (ℕ → SourceSpace α → α → ℕ)) ⊆ priorGameStrategies := by
  rintro _ ⟨n, rfl⟩
  choose g T' hg using fun T ↦ PriorStrategy.exists_counts_eq (n T)
  exact ⟨g, T', funext fun T ↦ funext fun ω ↦ (hg T ω).symm⟩

end Incognita.TransferBandits

namespace Incognita.P010

open Incognita.TransferBandits

/-- [INC-P010, Theorem `thm:main`(a)] For every `K ≥ 2` and every `L ∈ (0,1)^K`, the classes of
consistent learners are nested: `𝒞_L ⊂ 𝒞^game_L ⊂ 𝒞^det_L`. The first inclusion holds because the
counts of prior bandit games are size rules [INC-P003, `lem:prior-game` (b)]
(`Incognita.P003.priorCounts_isSizeRule`), the second because deterministic sizes are the counts of
a non-adaptive prior game. The hypothesis on `L` is not used. -/
theorem classes_nested {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ}
    (_hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) :
    {π : TransferAlgorithm α | IsConsistent L π} ⊆
        {π | IsConsistentAgainst L priorGameStrategies π} ∧
      {π : TransferAlgorithm α | IsConsistentAgainst L priorGameStrategies π} ⊆
        {π | IsConsistentAgainst L deterministicStrategies π} := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun π hπ ↦ IsConsistent.isConsistentAgainst hπ ?_, fun π hπ ↦
    IsConsistentAgainst.mono deterministicStrategies_subset_priorGameStrategies hπ⟩
  rintro _ ⟨g, T', rfl⟩ T
  exact (Incognita.P003.priorCounts_isSizeRule hK (g T) (T' T)).1

end Incognita.P010
