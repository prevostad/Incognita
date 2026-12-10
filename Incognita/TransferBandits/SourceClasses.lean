/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Checks
public import Incognita.TransferBandits.PriorGame

/-! # Consistency against a set of source strategies

The classes of consistent learners of [INC-P010, Definition `def:classes`] (paper
`P010-deterministic-vs-adaptive-sources`): the class `𝒞_L` of [INC-P003] quantifies over every
source strategy; restricting the strategies to a set `ℛ` gives a larger class.

## Main definitions

* `IsConsistentAgainst L ℛ π`: the transfer learner `π` is `ℛ`-consistent: for every pair of `𝒫_L`,
  every source strategy `ρ ∈ ℛ`, every suboptimal arm `a` and every `c > 0`,
  `E[N_a(T)] / T ^ c → 0`.
* `deterministicStrategies`: the deterministic strategies, `ρ T = constSize (n T)` for some sizes
  `n : ℕ → α → ℕ` (the class `𝒞^det_L`).
* `priorGameStrategies`: the strategies whose size rule at horizon `T` is the vector of counts of a
  prior bandit game `g T` over `T' T` rounds (the class `𝒞^game_L`).

## Main statements

* `isConsistentAgainst_setOf_isSourceStrategy_iff` (known case): against every source strategy,
  `IsConsistentAgainst` is `IsConsistent` of [INC-P003].
* `IsConsistentAgainst.mono`: the class grows when the set of strategies shrinks;
  `isConsistentAgainst_empty` (witness); `IsConsistent.isConsistentAgainst`: a learner of `𝒞_L` is
  `ℛ`-consistent for every set `ℛ` of source strategies.
* `deterministicStrategies_subset`, `constSize_mem_deterministicStrategies`,
  `priorCounts_mem_priorGameStrategies`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped Topology

namespace Incognita.TransferBandits

variable {α : Type*} [MeasurableSpace α]

/-- **Consistency against a set `ℛ` of source strategies** [INC-P010, Definition `def:classes`]:
for every pair `(ν, ν') ∈ 𝒫_L`, every source strategy `ρ ∈ ℛ`, every suboptimal arm `a` of `ν` and
every `c > 0`, `E[N_a(T)] / T ^ c → 0` as `T → ∞`, the expectation being under the law of the game
at horizon `T` with the size rule `ρ T`. With `ℛ` the set of all source strategies, this is
`IsConsistent L π` (the class `𝒞_L` of [INC-P003]). -/
def IsConsistentAgainst (L : α → ℝ) (R : Set (ℕ → SourceSpace α → α → ℕ))
    (π : TransferAlgorithm α) : Prop :=
  ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ meanBand L →
    ∀ ρ ∈ R, ∀ a, (∃ b, (ν a)[id] < (ν b)[id]) → ∀ c : ℝ, 0 < c →
      Tendsto (fun T : ℕ ↦
          (∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / (T : ℝ) ^ c)
        atTop (𝓝 0)

/-- The **deterministic source strategies** [INC-P010, Definition `def:classes`]: at every horizon
`T` the constant size rule `N' ≡ n T`, for sizes `n : ℕ → α → ℕ` fixed in advance. -/
def deterministicStrategies : Set (ℕ → SourceSpace α → α → ℕ) :=
  {ρ | ∃ n : ℕ → α → ℕ, ρ = fun T ↦ constSize (n T)}

/-- The **strategies of prior bandit games** [INC-P010, Definitions `def:classes` and
`def:prior-game`]: at every horizon `T`, the size rule is the vector of counts of a prior bandit
game `g T` over `T' T` rounds, for some games `g` and some function `T'`. -/
def priorGameStrategies [DecidableEq α] : Set (ℕ → SourceSpace α → α → ℕ) :=
  {ρ | ∃ (g : ℕ → PriorStrategy α) (T' : ℕ → ℕ), ρ = fun T ↦ (g T).counts (T' T)}

/-! ### Checks -/

/-- Known case: against every source strategy, `ℛ`-consistency is the class `𝒞_L` of
[INC-P003]. -/
lemma isConsistentAgainst_setOf_isSourceStrategy_iff {L : α → ℝ} {π : TransferAlgorithm α} :
    IsConsistentAgainst L {ρ | IsSourceStrategy ρ} π ↔ IsConsistent L π :=
  Iff.rfl

/-- The class grows when the set of strategies shrinks. -/
lemma IsConsistentAgainst.mono {L : α → ℝ} {R R' : Set (ℕ → SourceSpace α → α → ℕ)}
    (hR : R' ⊆ R) {π : TransferAlgorithm α} (h : IsConsistentAgainst L R π) :
    IsConsistentAgainst L R' π :=
  fun ν ν' hνν' ρ hρ ↦ h ν ν' hνν' ρ (hR hρ)

/-- Witness: against no strategy, every learner is consistent. -/
lemma isConsistentAgainst_empty (L : α → ℝ) (π : TransferAlgorithm α) :
    IsConsistentAgainst L ∅ π :=
  fun _ _ _ _ hρ ↦ hρ.elim

/-- A learner of `𝒞_L` is consistent against every set of source strategies. -/
lemma IsConsistent.isConsistentAgainst {L : α → ℝ} {π : TransferAlgorithm α}
    (h : IsConsistent L π) {R : Set (ℕ → SourceSpace α → α → ℕ)}
    (hR : ∀ ρ ∈ R, IsSourceStrategy ρ) : IsConsistentAgainst L R π :=
  (isConsistentAgainst_setOf_isSourceStrategy_iff.mpr h).mono fun ρ hρ ↦ hR ρ hρ

omit [MeasurableSpace α] in
/-- Witness: the constant sizes `n` at every horizon form a deterministic strategy. -/
lemma constSize_mem_deterministicStrategies (n : α → ℕ) :
    (fun _ : ℕ ↦ (constSize n : SourceSpace α → α → ℕ)) ∈ deterministicStrategies :=
  ⟨fun _ ↦ n, rfl⟩

/-- Witness: the counts of prior games `g T` over `T' T` rounds form a strategy of prior bandit
games. -/
lemma priorCounts_mem_priorGameStrategies [DecidableEq α] (g : ℕ → PriorStrategy α)
    (T' : ℕ → ℕ) : (fun T ↦ (g T).counts (T' T)) ∈ priorGameStrategies :=
  ⟨g, T', rfl⟩

omit [MeasurableSpace α] in
/-- A deterministic strategy is a source strategy. -/
lemma deterministicStrategies_subset :
    ∀ ρ ∈ (deterministicStrategies : Set (ℕ → SourceSpace α → α → ℕ)), IsSourceStrategy ρ := by
  rintro _ ⟨n, rfl⟩ T
  exact isSizeRule_constSize (n T)

end Incognita.TransferBandits
