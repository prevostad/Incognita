/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StackEvents

/-! # The events on the reward stacks when `x = 1`

The bad events `𝒱⋆_j` and `𝒱^a_j` of [INC-P000, Definition `def:evC`], as sets of outcomes
`X : α → ℕ → ℝ` of the reward stacks, with the conventions of
`Incognita.BatchedBandits.StackEvents` (`X c k` is the reward of the `(k + 1)`-th pull of `c`;
`ν̂_(c,n) = n⁻¹ ∑_(i < n) δ_(X c i)`, `m̂_(c,n) = (∑_(i < n) X c i) / n`; `𝒦_inf` is the primal
`dInf unitLaws`). They differ from the events `EvA.rejectedOpt` and `EvA.climbs` of the appendix
`x > 1` by their count bound, `n ≤ u_j` (closed, a count threshold) in place of `n < U_ℓ / 2`, and
`𝒱^a_j` concerns the one arm `a`. The third event of the definition,
`𝒟_j = {∃ c, ∃ n ≥ u_j : |m̂_(c,n) - m_c| > ε}`, is the complement of `EvA.accurate ν ε (2 u_j)`.

## Main definitions

* `EvC.optExplored a r z u`: `𝒱⋆ = {∃ n ∈ [1, u] : n 𝒦_inf(ν̂_(a,n), r) ≥ z}` (for an optimal arm
  `a⋆` and the level `m₂ + ε`).
* `EvC.exploredClimbs a m ε z u`:
  `𝒱^a = {∃ 1 ≤ n ≤ n' ≤ u : n 𝒦_inf(ν̂_(a,n), m + ε) ≥ z, m̂_(a,n') ≥ m - 3ε}`.

## Main statements

* `EvC.optExplored_eq_rejectedOpt`: `optExplored a r z u = EvA.rejectedOpt a r z (2 (⌊u⌋₊ + 1))`.
* `EvC.climbs_eq_iUnion_exploredClimbs`: `EvA.climbs ν m ε z (2 (⌊u⌋₊ + 1))` is the union of
  `exploredClimbs c m ε z u` over the arms `c` of mean `m_c < m`; hence
  `EvC.exploredClimbs_subset_climbs`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace Incognita.BatchedBandits.EvC

variable {α : Type*}

/-- The event `𝒱⋆_j` of [INC-P000, Definition `def:evC`] (an optimal arm explored against a
sub-optimal level): the stacks `X` such that some count `n ∈ [1, u]` of the arm `a` has
`n 𝒦_inf(ν̂_(a,n), r) ≥ z`, the empirical law `ν̂_(a,n)` of the first `n` values of its stack.
The paper's `𝒱⋆_j` is `optExplored a⋆ (m₂ + ε) ((1 - 4δ) log t_j) u_j`. -/
def optExplored (a : α) (r z u : ℝ) : Set (α → ℕ → ℝ) :=
  {X | ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ u ∧
    ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X a i)) r}

/-- The event `𝒱^a_j` of [INC-P000, Definition `def:evC`] (`a` explored, then its mean climbs):
the stacks `X` such that some counts `1 ≤ n ≤ n' ≤ u` of the arm `a` have
`n 𝒦_inf(ν̂_(a,n), m + ε) ≥ z` and `m̂_(a,n') ≥ m - 3ε`. The paper's `𝒱^a_j` is
`exploredClimbs a m⋆ ε ((1 - 4δ) log t_j) u_j`. -/
def exploredClimbs (a : α) (m ε z u : ℝ) : Set (α → ℕ → ℝ) :=
  {X | ∃ n n' : ℕ, 1 ≤ n ∧ n ≤ n' ∧ (n' : ℝ) ≤ u ∧
    ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X a i)) (m + ε) ∧
    m - 3 * ε ≤ (∑ i ∈ Finset.range n', X a i) / n'}

/-- For a count `n ≥ 1`, the closed bound `n ≤ u` of the events `EvC` is the open bound
`2 n < U` of the events `EvA` at `U = 2 (⌊u⌋₊ + 1)`. -/
theorem two_mul_lt_two_mul_floor_add_one_iff {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    2 * (n : ℝ) < 2 * ((⌊u⌋₊ : ℝ) + 1) ↔ (n : ℝ) ≤ u := by
  rw [mul_lt_mul_iff_right₀ two_pos, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_lt,
    Nat.lt_succ_iff, Nat.le_floor_iff' (by omega)]

/-- `𝒱⋆_j` is the event `𝒱` of the appendix `x > 1` at the threshold `U = 2 (⌊u⌋₊ + 1)`. -/
theorem optExplored_eq_rejectedOpt (a : α) (r z u : ℝ) :
    optExplored a r z u = EvA.rejectedOpt a r z (2 * ((⌊u⌋₊ : ℝ) + 1)) := by
  ext X
  simp only [optExplored, EvA.rejectedOpt, Set.mem_ofPred_eq]
  refine exists_congr fun n => ?_
  constructor
  · rintro ⟨hn, hu, h⟩
    exact ⟨hn, (two_mul_lt_two_mul_floor_add_one_iff hn u).2 hu, h⟩
  · rintro ⟨hn, hu, h⟩
    exact ⟨hn, (two_mul_lt_two_mul_floor_add_one_iff hn u).1 hu, h⟩

/-- The event `Π` of the appendix `x > 1` at the threshold `U = 2 (⌊u⌋₊ + 1)` is the union of the
events `𝒱^c` over the arms `c` of mean `m_c < m`. -/
theorem climbs_eq_iUnion_exploredClimbs [MeasurableSpace α]
    (ν : ProbabilityTheory.Kernel α ℝ) (m ε z u : ℝ) :
    EvA.climbs ν m ε z (2 * ((⌊u⌋₊ : ℝ) + 1)) =
      ⋃ c, ⋃ (_ : ∫ y, id y ∂(ν c) < m), exploredClimbs c m ε z u := by
  ext X
  simp only [EvA.climbs, exploredClimbs, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  refine exists_congr fun c => and_congr_right fun _ => exists_congr fun n =>
    exists_congr fun n' => ?_
  constructor
  · rintro ⟨hn, hnn', hu, h⟩
    exact ⟨hn, hnn', (two_mul_lt_two_mul_floor_add_one_iff (hn.trans hnn') u).1 hu, h⟩
  · rintro ⟨hn, hnn', hu, h⟩
    exact ⟨hn, hnn', (two_mul_lt_two_mul_floor_add_one_iff (hn.trans hnn') u).2 hu, h⟩

/-- `𝒱^c ⊆ Π` at the threshold `U = 2 (⌊u⌋₊ + 1)`, for an arm `c` of mean `m_c < m`. -/
theorem exploredClimbs_subset_climbs [MeasurableSpace α]
    (ν : ProbabilityTheory.Kernel α ℝ) {c : α} {m : ℝ} (hc : ∫ y, id y ∂(ν c) < m) (ε z u : ℝ) :
    exploredClimbs c m ε z u ⊆ EvA.climbs ν m ε z (2 * ((⌊u⌋₊ : ℝ) + 1)) := by
  rw [climbs_eq_iUnion_exploredClimbs]
  exact Set.subset_iUnion₂_of_subset c hc subset_rfl

end Incognita.BatchedBandits.EvC
