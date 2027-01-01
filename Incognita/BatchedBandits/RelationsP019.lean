/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StackLearner
public import Incognita.TransferBandits.PlanTestCommit
public import LMLExplore.Bandits.LinearBandit.PhasedElimination.Basic

/-! # Relations involving P019

Relations between the definitions of [INC-P019] (`papers/P019-sequential-to-batched`) and the
existing notions of the library, among them those of the roadmap `TransferBandits`. Placed in a
separate module, as `Incognita.BatchedBandits.RelationsP015`, so that the learner `lift` does not
import the learners of that roadmap.

## Main statements

* `histStack_eq_observedStack`: the stacks observed in a whole history are the `observedStack` of
  [INC-P018].
* `Grid.batchOf_eq_phaseIndex_add_one`: the batch of a round is one plus its phase for the ends of
  the grid.
* `LiftSchedule.IsSchedule.period_eq_phaseIndex`: the period of a round is its phase for the
  decision ends of the schedule.
* `phaseIndex_phaseStart`: the phase of a round in LMLExplore's phased elimination is its phase for
  the starts of the phases of that algorithm.
-/

@[expose] public section

open Learning
open scoped NNReal

namespace Incognita.BatchedBandits

/-- **Relation to an existing notion**: the batch of the round `n` is one plus its phase for the
ends `t_ℓ` of the grid, since the batch `ℓ + 1` is the set of the rounds `t_ℓ ≤ n < t_{ℓ+1}`. -/
lemma Grid.batchOf_eq_phaseIndex_add_one {K : ℕ} (g : Grid K) (n : ℕ) :
    g.batchOf n = phaseIndex g.t n + 1 := by
  have h1 := g.one_le_batchOf n
  have h2 : phaseIndex g.t n = g.batchOf n - 1 :=
    phaseIndex_eq g.strictMono.monotone (g.t_batchOf_sub_one_le n)
      (by rw [Nat.sub_add_cancel h1]; exact g.lt_t_batchOf n)
  omega

/-- **Relation to an existing notion**: for a schedule, the period of a round is its phase for the
decision ends `s_k`. Before `s_1` both are `0`, whatever the value `s_0`, which `IsSchedule` leaves
free. -/
lemma LiftSchedule.IsSchedule.period_eq_phaseIndex {K : ℕ} {g : Grid K} {D : LiftSchedule}
    (hD : D.IsSchedule g) (n : ℕ) : D.period n = phaseIndex D.stop n := by
  have h1 : D.period n ∈ upperBounds {k | D.stop k ≤ n} := fun j (hj : D.stop j ≤ n) ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact Nat.zero_le _
    · exact Nat.le_findGreatest ((hD.lt_stop h).trans_le hj).le ⟨h, hj⟩
  refine le_antisymm ?_ (csSup_le' h1)
  by_cases h0 : D.period n = 0
  · exact h0 ▸ Nat.zero_le _
  · exact le_csSup ⟨_, h1⟩ (Nat.findGreatest_of_ne_zero (m := D.period n) rfl h0).2

open LMLExplore.Bandits LMLExplore.Bandits.PhasedElimination in
/-- **Relation to an existing notion**: LMLExplore's phase of the round `n` in phased elimination,
for the rewards `y`, is the phase of `n` for the starts `phaseStart D σ2 δ y` of its phases. -/
lemma phaseIndex_phaseStart {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : α → E} [Fintype α] [Nonempty α]
    (D : DesignSelection φ) (σ2 : ℝ≥0) (δ : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    LMLExplore.Bandits.PhasedElimination.phaseIndex D σ2 δ y n =
      Incognita.BatchedBandits.phaseIndex (phaseStart D σ2 δ y) n :=
  (Incognita.BatchedBandits.phaseIndex_eq (strictMono_phaseStart y).monotone
    (phaseStart_phaseIndex_le y n) (lt_phaseStart_phaseIndex_succ y n)).symm

/-- **Relation to an existing notion**: for all the rounds of the history (`s = n`), the stacks
observed by `lift` are the stacks `TransferBandits.observedStack` of `Plan-Test-Commit`
[INC-P018, alg:ptc]. -/
lemma histStack_eq_observedStack {α : Type*} [DecidableEq α] [Nonempty α] {n : ℕ}
    (h : Hist Unit α ℝ n) :
    histStack n h = TransferBandits.observedStack (TransferBandits.histPairs h) := by
  unfold histStack TransferBandits.observedStack
  have hr : LMLExplore.Bandits.histReward h =
      fun s ↦ if hs : s < n then (h ⟨s, hs⟩).feedback else 0 :=
    funext fun s ↦ LMLExplore.Bandits.histReward_def h s
  rw [hr]
  congr!

end Incognita.BatchedBandits
