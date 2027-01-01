/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Lift

/-! # Sequential learners that read the stacks of the arms on request

The boxes of [INC-P019, Definitions `def:pairbox` and `def:unlift`] work in phases. In a phase they
run chains of duels (`Incognita.BatchedBandits.Duels`) on the stacks of the two arms: a duel that
needs an element of a stack that is not known yet makes the learner pull this arm. At the end they
pull a leader until the next phase. This file has the parts that the two boxes share.

## Conventions

* Rounds are numbered from `0`: the paper's round `t` is the round `n = t - 1`. So the phase
  `E k < t ≤ E (k + 1)` is `E k ≤ n < E (k + 1)`.
* A decision at the round `n` is a function of the seeds, of the stacks observed in the rounds
  `< n`, completed by `0` (`histStack n`), and of the counts of the arms. The completed values are
  never used: the chain is followed only up to its first request that is not known.

## Main definitions

* `phaseIndex`: the phase of a round, for given ends of the phases.
* `chainArm`: the arm whose stack is read at each step of a chain of duels.
* `nextRequest`: the arm of the first request of a sequence that is not known yet.
* `stackLearner`: the learner that plays a function of the seeds, the observed stacks and the
  counts.

## Main statements (checks)

* `phaseIndex_eq`: the phase `k` is the set of the rounds `E k ≤ n < E (k + 1)`.
* `card_chainArm_eq`: the requests of the first `n` duels of a chain are the elements that they
  read, `chainRead`.
* `nextRequest_of_forall`, `nextRequest_of_isLeast`: the two cases of `nextRequest`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset

namespace Incognita.BatchedBandits

/-! ### Phases -/

/-- The **phase** of the round `n` (the paper's round `t = n + 1`), for the ends `E`: the largest
`k` with `E k ≤ n`, that is `E k < t ≤ E (k + 1)`. -/
noncomputable def phaseIndex (E : ℕ → ℕ) (n : ℕ) : ℕ := sSup {k | E k ≤ n}

/-- **Known case**: for non-decreasing ends, the phase of `n` is `k` if `E k ≤ n < E (k + 1)`. -/
lemma phaseIndex_eq {E : ℕ → ℕ} (hE : Monotone E) {n k : ℕ} (h1 : E k ≤ n) (h2 : n < E (k + 1)) :
    phaseIndex E n = k :=
  IsGreatest.csSup_eq ⟨h1, fun j hj ↦ by
    by_contra h
    exact absurd ((hE (show k + 1 ≤ j by omega)).trans hj) (not_le.2 h2)⟩

/-! ### The requests of a chain -/

section Chain

variable (box : Algorithm Unit (Fin 2) ℝ) (T : ℕ) (w : ℕ → ℕ → unitInterval) (x y : ℕ → ℝ)

/-- The arm whose stack is read at the **step** `r` (from `0`) of a chain of duels of length `T`
[INC-P019, Definition `def:duel`]: the arm pulled by the box at the round `r % T` of the duel
`r / T`. -/
noncomputable def chainArm (r : ℕ) : Fin 2 :=
  ArrayModel.action box (r % T) (w (r / T), duelArray x y (chainRead box T w x y (r / T)))

/-- **Known case**: among the first `n T` steps of a chain, the number of requests to the first
stack is the number of its elements that the first `n` duels read. -/
lemma card_chainArm_eq (n : ℕ) :
    #{r ∈ range (n * T) | chainArm box T w x y r = 0} = (chainRead box T w x y n).1 := by
  rw [chainRead_fst, card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_one_mul, sum_range_add, ih, sum_range_succ, add_right_inj, chainCost, duelCost,
      ← ArrayModel.pullCount_action_eq, pullCount_eq_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    have h1 : (n * T + i) / T = n := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi', add_zero]
    have h2 : (n * T + i) % T = i := by exact Nat.mul_add_mod_of_lt hi'
    simp only [chainArm, h1, h2]

end Chain

lemma measurable_chainArm {Ω : Type*} [MeasurableSpace Ω] {box : Algorithm Unit (Fin 2) ℝ} {T : ℕ}
    {w : Ω → ℕ → ℕ → unitInterval} {x y : Ω → ℕ → ℝ} (hw : ∀ κ, Measurable fun ω ↦ w ω κ)
    (hx : Measurable x) (hy : Measurable y) (r : ℕ) :
    Measurable fun ω ↦ chainArm box T (w ω) (x ω) (y ω) r := by
  refine HY.measurable_comp_arm (F := fun p ω ↦ ArrayModel.action box (r % T)
    (w ω (r / T), duelArray (x ω) (y ω) p)) (fun p ↦ ?_) (measurable_chainRead hw hx hy (r / T))
  refine (ArrayModel.measurable_action box _).comp
    ((hw _).prodMk (Measurable.of_eval fun i ↦ Measurable.of_eval fun a ↦ ?_))
  fin_cases a
  · exact (measurable_pi_apply (p.1 + i)).comp hx
  · exact (measurable_pi_apply (p.2 + i)).comp hy

/-! ### The first request that is not known -/

section Request

variable {α : Type*} [DecidableEq α]

/-- The arm of the **first unknown request**. The steps `0, …, R - 1` ask for elements of the
stacks: the step `r` asks for the first element of the stack of `A r` that the previous steps did
not ask for. The first `N c` elements of the stack of `c` are known. The value is the arm `A r` of
the first step `r < R` whose element is not known, and `b` if there is none. The recursion reads the
steps from the last one: an earlier unknown request replaces the later ones. -/
def nextRequest (A : ℕ → α) (N : α → ℕ) : ℕ → α → α
  | 0, b => b
  | R + 1, b => nextRequest A N R (if N (A R) ≤ #{r ∈ range R | A r = A R} then A R else b)

variable {A : ℕ → α} {N : α → ℕ}

/-- **Known case**: if all the requests are known, the value is `b`. -/
lemma nextRequest_of_forall {R : ℕ} (h : ∀ r < R, #{i ∈ range r | A i = A r} < N (A r)) (b : α) :
    nextRequest A N R b = b := by
  induction R with
  | zero => rfl
  | succ R ih =>
    rw [nextRequest, ite_eq_right (not_le.2 (h R (Nat.lt_succ_self R))),
      ih fun r hr ↦ h r (hr.trans (Nat.lt_succ_self R))]

/-- **Known case**: if `r` is the first step whose request is not known, the value is its arm. -/
lemma nextRequest_of_isLeast {R r : ℕ} (hr : r < R) (h : N (A r) ≤ #{i ∈ range r | A i = A r})
    (hlt : ∀ s < r, #{i ∈ range s | A i = A s} < N (A s)) (b : α) :
    nextRequest A N R b = A r := by
  induction R generalizing b with
  | zero => omega
  | succ R ih =>
    rcases (Nat.lt_succ_iff.1 hr).eq_or_lt with rfl | hrR
    · rw [nextRequest, ite_eq_left h, nextRequest_of_forall hlt]
    · rw [nextRequest, ih hrR]

lemma measurable_nextRequest [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] {A : Ω → ℕ → α} {N : Ω → α → ℕ} {b : Ω → α}
    (hA : ∀ r, Measurable fun ω ↦ A ω r) (hN : Measurable N) (hb : Measurable b) (R : ℕ) :
    Measurable fun ω ↦ nextRequest (A ω) (N ω) R (b ω) := by
  induction R generalizing b with
  | zero => exact hb
  | succ R ih =>
    refine ih (Measurable.ite (measurableSet_le ?_ ?_) (hA R) hb)
    · exact HY.measurable_comp_arm (F := fun c ω ↦ N ω c)
        (fun c ↦ (measurable_pi_apply c).comp hN) (hA R)
    · simp only [card_filter]
      exact Finset.measurable_sum _ fun r _ ↦
        Measurable.ite (measurableSet_eq_fun (hA r) (hA R)) measurable_const measurable_const

end Request

/-! ### The learner -/

section Learner

variable {α : Type*} [Finite α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {R : Type*} [MeasurableSpace R]

/-- The decisions of a stack learner are measurable functions of the seeds and of the history. -/
lemma measurable_stackLearner_policy
    {f : ℕ → R × (α → ℕ → ℝ) × (α → ℕ) → α} (hf : ∀ n, Measurable (f n)) (n : ℕ) :
    Measurable fun x : R × Hist Unit α ℝ n ↦ f n (x.1, histStack n x.2, pullCount' n x.2) :=
  (hf n).comp (measurable_fst.prodMk (((measurable_histStack n).comp measurable_snd).prodMk
    (Measurable.of_eval fun c ↦ (measurable_pullCount' n c).comp measurable_snd)))

/-- The **stack learner** of the decisions `f`: seeds `u` of law `P` are drawn before the first
round; at the round `n` (the paper's `t = n + 1`) the learner pulls the arm `f n (u, X, N)`, where
`X c i` is the reward of the `(i + 1)`-th pull of `c` in the rounds `< n`, `0` if there is none
(`histStack`), and `N c` the number of pulls of `c` in these rounds. It is one LML algorithm, the
mixture over the seeds of these deterministic learners (`Learning.lintegral_hist_mixture`). -/
noncomputable def stackLearner (P : Measure R) [IsProbabilityMeasure P]
    (f : ℕ → R × (α → ℕ → ℝ) × (α → ℕ) → α) (hf : ∀ n, Measurable (f n)) : Algorithm Unit α ℝ :=
  Algorithm.mixture P
    (fun u ↦ Algorithm.deterministic (fun n x ↦ f n (u, histStack n x.1, pullCount' n x.1))
      fun n ↦ (measurable_stackLearner_policy hf n).comp (measurable_const.prodMk measurable_fst))
    fun n a ↦ by
      simp only [Algorithm.deterministic, Kernel.deterministic_apply]
      exact (measurable_of_countable fun b : α ↦ Measure.dirac b {a}).comp
        ((measurable_stackLearner_policy hf n).comp
          (measurable_fst.prodMk measurable_snd.fst))

end Learner

end Incognita.BatchedBandits
