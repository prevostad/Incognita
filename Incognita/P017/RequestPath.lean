/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.FollowTheGameChecks

/-! # P017, `thm:upper`: the requests along one clock

Step 1 of the proof of [INC-P017, Theorem `thm:upper`], along one clock `τ` (nothing is random
here), for any nondecreasing sequence `M` of levels. The time of the request `n` (numbered from `0`,
the paper's `θ_n`) is `requestTime M (requestCounts M τ n) τ`.

## Main statements

* `clock_requestTime_le`, `clock_requestTime_nextArm`: at the time of a request every clock is at
  most its level, with equality for the arm requested.
* `requestTime_requestCounts_mono`, `requestTime_le_sum`: the times of the requests are
  nondecreasing, and at most the sum of the levels.
* `level_le_clock_requestTime`: the last level read is at most the clock at the last request, the
  paper's (`eq:counts`).
-/

@[expose] public section

open Filter Topology

open scoped NNReal

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α] {τ : C(ℝ≥0, α → ℝ)} {M : ℕ → ℕ}

/-- The clocks are nonnegative. -/
lemma clock_nonneg (hτ : τ ∈ halfLineAllocations α) (t : ℝ≥0) (k : α) : 0 ≤ τ t k := by
  simpa [hτ.2.1] using hτ.1 k (zero_le (a := t))

/-- At the time of the next request, every clock is at most its level. -/
lemma clock_requestTime_le (hτ : τ ∈ halfLineAllocations α) (M : ℕ → ℕ) (c : α → ℕ) (k : α) :
    τ (requestTime M c τ) k ≤ M (c k) := by
  rcases eq_or_ne (requestTime M c τ) 0 with h | h
  · rw [h, hτ.2.1]
    simp
  · have hcl : IsClosed {t | τ t k ≤ M (c k)} := isClosed_le (by fun_prop) continuous_const
    have hsub : Set.Iio (requestTime M c τ) ⊆ {t | τ t k ≤ M (c k)} := fun t ht ↦
      not_lt.1 fun hlt ↦ absurd (csInf_le' (s := {t | ∃ k, (M (c k) : ℝ) < τ t k}) ⟨k, hlt⟩)
        (not_le.2 ht)
    have := closure_minimal hsub hcl
    rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 h⟩] at this
    exact this Set.self_mem_Iic

/-- The sum of the levels bounds the time of the next request, since the sum of the clocks at the
time `t` is `t`. -/
lemma requestTime_le_sum (hτ : τ ∈ halfLineAllocations α) (M : ℕ → ℕ) (c : α → ℕ) :
    (requestTime M c τ : ℝ) ≤ ∑ k, (M (c k) : ℝ) := by
  rw [← hτ.2.2]
  exact Finset.sum_le_sum fun k _ ↦ clock_requestTime_le hτ M c k

/-- The time of the next request is nondecreasing in the numbers of requests. -/
lemma requestTime_mono (hτ : τ ∈ halfLineAllocations α) (hM : Monotone M) {c c' : α → ℕ}
    (h : c ≤ c') : requestTime M c τ ≤ requestTime M c' τ :=
  csInf_le_csInf (OrderBot.bddBelow _) (exists_level_lt hτ M c') fun _ ⟨k, hk⟩ ↦
    ⟨k, (Nat.cast_le.2 (hM (h k))).trans_lt hk⟩

variable [LinearOrder α] [Nonempty α]

/-- At the time of the next request, the clock of the arm requested is at its level. -/
lemma clock_requestTime_nextArm (hτ : τ ∈ halfLineAllocations α) (M : ℕ → ℕ) (c : α → ℕ) :
    τ (requestTime M c τ) (nextArm M c τ) = M (c (nextArm M c τ)) := by
  refine le_antisymm (clock_requestTime_le hτ M c _) ?_
  have hne := requestedArms_nonempty hτ M c
  have hmem : nextArm M c τ ∈ requestedArms M c τ := by
    rw [nextArm, dite_eq_left hne]
    exact Finset.min'_mem _ hne
  simp only [requestedArms, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hcl : IsClosed {t | (M (c (nextArm M c τ)) : ℝ) ≤ τ t (nextArm M c τ)} :=
    isClosed_le continuous_const (by fun_prop)
  have hsub : Set.Ioi (requestTime M c τ) ⊆
      {t | (M (c (nextArm M c τ)) : ℝ) ≤ τ t (nextArm M c τ)} := fun t ht ↦ (hmem t ht).le
  have := closure_minimal hsub hcl
  rw [closure_Ioi] at this
  exact this Set.self_mem_Ici

/-- The numbers of requests are nondecreasing. -/
lemma requestCounts_mono (M : ℕ → ℕ) (τ : C(ℝ≥0, α → ℝ)) : Monotone (requestCounts M τ) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [requestCounts]
    exact le_self_add

/-- The times of the requests are nondecreasing. -/
lemma requestTime_requestCounts_mono (hτ : τ ∈ halfLineAllocations α) (hM : Monotone M) :
    Monotone fun n ↦ requestTime M (requestCounts M τ n) τ := fun _ _ h ↦
  requestTime_mono hτ hM (requestCounts_mono M τ h)

/-- **The last level read** [INC-P017, (`eq:counts`)]: if the arm `k` has been requested `i + 1`
times after the request `n`, its clock is at least `M_i` at the time of this request. -/
lemma level_le_clock_requestTime (hτ : τ ∈ halfLineAllocations α) (hM : Monotone M) {n i : ℕ}
    {k : α} (h : requestCounts M τ (n + 1) k = i + 1) :
    (M i : ℝ) ≤ τ (requestTime M (requestCounts M τ n) τ) k := by
  by_cases hk : nextArm M (requestCounts M τ n) τ = k
  · subst hk
    rw [clock_requestTime_nextArm hτ]
    rw [requestCounts, Pi.add_apply, Pi.single_eq_same] at h
    rw [Nat.succ_injective h]
  · rw [requestCounts, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hk), add_zero] at h
    cases n with
    | zero => exact absurd h.symm (Nat.succ_ne_zero i)
    | succ n =>
      exact (level_le_clock_requestTime hτ hM h).trans
        (hτ.1 k (requestTime_requestCounts_mono hτ hM n.le_succ))

end Incognita.P017
