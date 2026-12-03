/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MaskedHistory

/-! # P006, `lem:mask`: the masked form of "sees the rewards up to `r`" and of batching

Proof of the frozen statement `Incognita.Statements.P006.seesRewardsUpTo_iff_mask`
[INC-P006, Lemma `lem:mask`]. The map `mask_r` (rewards of the rounds `≥ r` replaced by `0`) is
measurable by `measurable_hist_ite_lt`; a policy that sees the rewards up to `r` takes the same
value at `h` and `mask_r h` (same actions, same rewards below `r`), and conversely two histories
with the same actions and the same rewards below `r` have the same mask.
-/

@[expose] public section

open Learning

namespace Incognita.P006

open Incognita.BatchedBandits

/-- [INC-P006, Lemma `lem:mask`] `mask_r` is measurable; the policy of the round `n` sees the
rewards up to `r` iff it is invariant under `mask_r`; a learner is batched on `g` iff at every
round `n` its policy is invariant under `mask_{t (batchOf n - 1)}`. The instance
`[MeasurableSingletonClass α]` is not used (the signature is the frozen one). -/
@[nolint unusedArguments]
theorem seesRewardsUpTo_iff_mask {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (alg : Learning.Algorithm Unit α ℝ) :
    (∀ n r : ℕ,
      Measurable (fun (h : Learning.Hist Unit α ℝ n) (i : Fin n) ↦
          if (i : ℕ) < r then h i else ((), (h i).action, (0 : ℝ))) ∧
        (Incognita.BatchedBandits.SeesRewardsUpTo alg n r ↔
          ∀ h : Learning.Hist Unit α ℝ n, alg.policy n (h, ()) =
            alg.policy n
              (fun i : Fin n ↦ if (i : ℕ) < r then h i else ((), (h i).action, 0), ()))) ∧
      ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        (Incognita.BatchedBandits.IsBatched alg g ↔
          ∀ (n : ℕ) (h : Learning.Hist Unit α ℝ n), alg.policy n (h, ()) =
            alg.policy n (fun i : Fin n ↦
              if (i : ℕ) < g.t (g.batchOf n - 1) then h i else ((), (h i).action, 0), ())) := by
  have key : ∀ n r : ℕ, SeesRewardsUpTo alg n r ↔
      ∀ h : Hist Unit α ℝ n, alg.policy n (h, ()) =
        alg.policy n (fun i : Fin n ↦ if (i : ℕ) < r then h i else ((), (h i).action, 0), ()) := by
    intro n r
    constructor
    · intro hs h
      refine hs _ _ (fun i ↦ ?_) fun i hi ↦ by simp [hi]
      split_ifs <;> rfl
    · intro hm h h' ha hy
      rw [hm h, hm h']
      congr 2
      funext i
      split_ifs with hi
      · rw [← Round.mk_obs_action_feedback (h i), ← Round.mk_obs_action_feedback (h' i), ha i,
          hy i hi]
      · rw [ha i]
  exact ⟨fun n r ↦ ⟨measurable_hist_ite_lt r n 0, key n r⟩,
    fun g ↦ forall_congr' fun n ↦ key n _⟩

end Incognita.P006
