/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # P004: the elementary inequality of the proof of `thm:counter`

* `exists_sum_sub_sum_min_le` ([INC-P004, Lemma `lem:pairs`]): for `n ≥ 1` nonnegative reals,
  `max_k u_k ≥ ∑_k u_k - ∑_{k < k'} min(u_k, u_k')`. Step 5 of the proof of
  [INC-P004, Theorem `thm:counter`].

Draft (not reviewed, namespace `Incognita.Exploration.P004`): it waits for the proof pull request
of `counter_power` or `counter_square`, which moves it to `Incognita/P004/`.
-/

@[expose] public section

open Finset

namespace Incognita.Exploration.P004

/-- **Maximum from pairs** [INC-P004, Lemma `lem:pairs`]: for `n ≥ 1` and nonnegative reals
`u_0, …, u_{n-1}`, some `u_k` is at least `∑_k u_k - ∑_{k < k'} min(u_k, u_k')`, so the maximum is.
The paper sorts the numbers; this proof is by induction on `n`: the new term `u_n` costs at least
`min(u_j, u_n)`, where `u_j` bounds the previous difference, and
`u_j + u_n - min(u_j, u_n) = max(u_j, u_n)`. -/
lemma exists_sum_sub_sum_min_le (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k < n, ∑ k ∈ range n, u k - ∑ k' ∈ range n, ∑ k ∈ range k', min (u k) (u k') ≤ u k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact ⟨0, by omega, by simp⟩
    obtain ⟨j, hj, hle⟩ := ih hn0
    have hmin : min (u j) (u n) ≤ ∑ k ∈ range n, min (u k) (u n) :=
      single_le_sum (f := fun k ↦ min (u k) (u n)) (fun k _ ↦ le_min (hu k) (hu n))
        (mem_range.2 hj)
    rw [sum_range_succ, sum_range_succ]
    rcases le_total (u j) (u n) with h | h
    · refine ⟨n, by omega, ?_⟩
      rw [min_eq_left h] at hmin
      linarith
    · refine ⟨j, by omega, ?_⟩
      rw [min_eq_right h] at hmin
      linarith

end Incognita.Exploration.P004
