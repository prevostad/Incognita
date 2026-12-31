/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Lift
public import Incognita.TransferBandits.PlanTestCommit

/-! # Relations involving P019

Relations between the definitions of [INC-P019] (`papers/P019-sequential-to-batched`) and those of
the roadmap `TransferBandits`. Placed in a separate module, as
`Incognita.BatchedBandits.RelationsP015`, so that the learner `lift` does not import the learners of
that roadmap.

## Main statements

* `histStack_eq_observedStack`: the stacks observed in a whole history are the `observedStack` of
  [INC-P018].
-/

@[expose] public section

open Learning

namespace Incognita.BatchedBandits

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
