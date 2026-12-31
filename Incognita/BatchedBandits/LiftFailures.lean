/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Lift

/-! # The mean costs of the duels and the failures of the tests of `Lift`

The quantities of [INC-P019, Definitions `def:cost` and `def:bad`]. The failures are sets of pairs
`p = (u, X)` of seeds and stacks: they do not depend on the round at which the tests are made. As in
`Incognita.BatchedBandits.Lift`, the order of the arms is a numbering `e : Fin K ≃ α`.

## Main definitions

* `Lift.expectedCost`, `Lift.maxExpectedCost`: `ξ_j(c, d)` and `ξ̄_j`, for an arm `a`.
* `Lift.wrongVote`, `Lift.wrongVerdicts`, `Lift.atypicalCost`, `Lift.guardFailure`: the events
  `ℬ¹_j`, `ℬ²_j`, `ℬ³_j`, `ℬ⁴_j`; `Lift.wrongRejection`: the event `ℛ_k`.

## Main statements

* `Lift.expectedCost_mem_Icc`, `Lift.exists_maxExpectedCost_eq`.
* `Lift.wrongRejection_subset`: `ℛ_k ⊆ ℬ²_{i_k}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits

namespace Incognita.BatchedBandits.Lift

variable {α : Type*} [MeasurableSpace α] {K : ℕ} (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ)
  (β₀ : ℝ) (Ψ : TwoSampleStatistic) (ν : Kernel α ℝ)

/-! ### Mean costs -/

section Cost

variable [IsMarkovKernel ν]

/-- The **mean cost** `ξ_j(c, d)` of a duel [INC-P019, Definition `def:cost`]: the expected number
of pulls of its first arm in `T_j` rounds when the box plays `(ν_c, ν_d)`. -/
noncomputable def expectedCost (j : ℕ) (c d : α) : ℝ :=
  ∫ ω, (pullCount IT.action 0 (duelLength β₀ j) ω : ℝ)
    ∂(trajMeasure box (Environment.bandit (pairBandit (ν c) (ν d))))

/-- The number `ξ̄_j = max {ξ_j(a, o) : o optimal}` of the arm `a` [INC-P019, Definition
`def:cost`]; the paper takes `a` sub-optimal. For finitely many arms the supremum is a maximum
(`exists_maxExpectedCost_eq`). -/
noncomputable def maxExpectedCost (j : ℕ) (a : α) : ℝ :=
  ⨆ o : {o // gap ν o = 0}, expectedCost box β₀ ν j a o

/-- **Known case**: a mean cost is between `0` and the length of the duel. -/
lemma expectedCost_mem_Icc (j : ℕ) (c d : α) :
    expectedCost box β₀ ν j c d ∈ Set.Icc (0 : ℝ) (duelLength β₀ j) := by
  have hle (ω : ℕ → Round Unit (Fin 2) ℝ) :
      (pullCount IT.action 0 (duelLength β₀ j) ω : ℝ) ≤ duelLength β₀ j := by
    exact_mod_cast pullCount_le 0 _ ω
  refine ⟨integral_nonneg fun ω ↦ Nat.cast_nonneg _, ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ Nat.cast_nonneg _)
    (integrable_const (duelLength β₀ j : ℝ)) (ae_of_all _ hle)).trans ?_
  simp

/-- **Known case**: if there is an optimal arm, `ξ̄_j` is the mean cost against one of them. -/
lemma exists_maxExpectedCost_eq [Finite α] {o : α} (ho : gap ν o = 0) (j : ℕ) (a : α) :
    ∃ o', gap ν o' = 0 ∧ maxExpectedCost box β₀ ν j a = expectedCost box β₀ ν j a o' := by
  have : Nonempty {o // gap ν o = 0} := ⟨⟨o, ho⟩⟩
  obtain ⟨o', ho'⟩ := exists_eq_ciSup_of_finite
    (f := fun o : {o // gap ν o = 0} ↦ expectedCost box β₀ ν j a o)
  exact ⟨o', o'.property, ho'.symm⟩

end Cost

/-! ### Failures -/

/-- The event **`ℬ¹_j`** [INC-P019, Definition `def:bad`]: for two arms with different means, the
vote of the first `4 m_j` duels designates the better arm as the loser. `Beats` reads the chain of
the pair in the order of the arms. -/
def wrongVote (j : ℕ) : Set (Seed α × (α → ℕ → ℝ)) :=
  {p | ∃ c d, (ν c)[id] < (ν d)[id] ∧ Beats e box β₀ p.1 p.2 j c d}

/-- The event **`ℬ²_j`** [INC-P019, Definition `def:bad`]: for some optimal arm `o` and some
sub-optimal arm `d`, `∑_{κ ≤ m_j} Z_{j,κ}(o, d) ≥ (1 - η_j) m_j`. -/
def wrongVerdicts (j : ℕ) : Set (Seed α × (α → ℕ → ℝ)) :=
  {p | ∃ o d, gap ν o = 0 ∧ 0 < gap ν d ∧
    (1 - eta β₀ j) * numDuels β₀ j ≤ worseVotes box β₀ p.1 p.2 j o d (numDuels β₀ j)}

/-- The event **`ℬ³_j`** [INC-P019, Definition `def:bad`]: for some sub-optimal arm `c` and some
optimal arm `o`, `|Ξ̄_j(c, o) - ξ_j(c, o)| > 1`, or `S_j(c, o) > m_j (ξ_j(c, o) + 1)`, or
`∑_{κ ≤ m_j} Z_{j,κ}(c, o) < (1 - η_j) m_j`. -/
def atypicalCost [IsMarkovKernel ν] (j : ℕ) : Set (Seed α × (α → ℕ → ℝ)) :=
  {p | ∃ c o, 0 < gap ν c ∧ gap ν o = 0 ∧
    (1 < |meanCost box β₀ p.1 p.2 j c o - expectedCost box β₀ ν j c o| ∨
      numDuels β₀ j * (expectedCost box β₀ ν j c o + 1) < testCost box β₀ p.1 p.2 j c o ∨
      worseVotes box β₀ p.1 p.2 j c o (numDuels β₀ j) < (1 - eta β₀ j) * numDuels β₀ j)}

/-- The event **`ℬ⁴_j`** for a guard `Ψ` [INC-P019, Definition `def:bad`]: for some sub-optimal arm
`c` and some optimal arm `o`, with `n = S_j(c, o)`, `n < m_j (ξ_j(c, o) - 1)`, or `n ≠ 0` and
`Ψ(X_{c,1}, …, X_{c,n}; X_{o,1}, …, X_{o,V_j}) < b_{c,o} n`. The numbers `b c o` are the paper's
constants `c_{c,o}` of (G1) (`TwoSampleStatistic.Detects`), chosen by the statements. Without a
guard the paper's event is empty. -/
def guardFailure [IsMarkovKernel ν] (b : α → α → ℝ) (j : ℕ) : Set (Seed α × (α → ℕ → ℝ)) :=
  {p | ∃ c o, 0 < gap ν c ∧ gap ν o = 0 ∧
    ((testCost box β₀ p.1 p.2 j c o : ℝ) < numDuels β₀ j * (expectedCost box β₀ ν j c o - 1) ∨
      testCost box β₀ p.1 p.2 j c o ≠ 0 ∧
        (Ψ (testCost box β₀ p.1 p.2 j c o) (maxSamples β₀ j) (fun i ↦ p.2 c i)
          (fun i ↦ p.2 o i) : ℝ) < b c o * testCost box β₀ p.1 p.2 j c o)}

/-- The event **`ℛ_k`** [INC-P019, Definition `def:bad`], for the level `j = i_k` and the confidence
`φ = φ_k`: for some optimal arm `o` and some sub-optimal arm `d`, the inequality of `ℬ²_j` holds and
the size `τ_k(o, d)` is finite. -/
def wrongRejection (j : ℕ) (φ : ℝ) : Set (Seed α × (α → ℕ → ℝ)) :=
  {p | ∃ o d, gap ν o = 0 ∧ 0 < gap ν d ∧
    (1 - eta β₀ j) * numDuels β₀ j ≤ worseVotes box β₀ p.1 p.2 j o d (numDuels β₀ j) ∧
    testSize box β₀ Ψ p.1 p.2 j φ o d ≠ ⊤}

/-- **Known case** ("So `ℛ_k ⊂ ℬ²_{i_k}`", [INC-P019, Definition `def:bad`]). -/
lemma wrongRejection_subset (j : ℕ) (φ : ℝ) :
    wrongRejection box β₀ Ψ ν j φ ⊆ wrongVerdicts box β₀ ν j :=
  fun _ ⟨o, d, ho, hd, h, _⟩ ↦ ⟨o, d, ho, hd, h⟩

/-- **Known case**: without a guard (confidence `0`), `ℛ_k = ℬ²_{i_k}`. -/
lemma wrongRejection_zero (j : ℕ) :
    wrongRejection box β₀ Ψ ν j 0 = wrongVerdicts box β₀ ν j := by
  ext p
  simp [wrongRejection, wrongVerdicts, testSize]

end Incognita.BatchedBandits.Lift
