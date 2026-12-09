/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY

/-! # P000: the run of HY on the reward stacks

Proof of the frozen statement `Incognita.Statements.P000.stacks_hy_run`
([INC-P000, Lemma `lem:stacks`(ii)]), with exactly the frozen type. An outcome of the stacks is
`X : α → ℕ → ℝ`; a run reads its rewards on it, `Y n ω = X (A n ω) (pullCount A (A n ω) n ω)`.

* `pullCount_eq_of_forall_lt`: two action sequences that agree before `n` have the same counts
  at `n`;
* `sum_filter_eq_sum_range_pullCount`: along a run reading its rewards on `X`, the sum of
  `f (Y_n)` over the rounds `n < t` that pull `c` is the sum of `f (X c k)` over the first
  `N_c(t)` values of the stack of `c`;
* `stacks_hy_run`: two runs of HY on the same stacks have the same actions (induction on the
  rounds: the histories agree), and the empirical law and mean of the rewards of `c` observed at a
  batch end are those of the first `N_c(t_ℓ)` values of its stack
  (`sum_filter_eq_sum_range_pullCount` with `f = δ` and `f = id`).
-/

@[expose] public section

open Learning

namespace Incognita.P000

/-- Two action sequences (at two outcomes, possibly on two spaces) that agree at every round
`i < n` have the same count of every arm at `n`. -/
lemma pullCount_eq_of_forall_lt {α : Type*} [DecidableEq α] {Ω Ω' : Type*} {A : ℕ → Ω → α}
    {A' : ℕ → Ω' → α} {ω : Ω} {ω' : Ω'} {n : ℕ} (h : ∀ i < n, A i ω = A' i ω') (c : α) :
    pullCount A c n ω = pullCount A' c n ω' := by
  unfold pullCount
  congr 1
  exact Finset.filter_congr fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

/-- [INC-P000, Lemma `lem:stacks`(ii), the statistics] Along a run whose reward at the round `n`
is the stack value `X (A n) (N_(A n)(n))`, the sum of `f (Y_n)` over the rounds `n < t` that pull
`c` is the sum of `f (X c k)` over the first `N_c(t)` values `k` of the stack of `c`. -/
lemma sum_filter_eq_sum_range_pullCount {α : Type*} [DecidableEq α] {M : Type*}
    [AddCommMonoid M] {Ω : Type*} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ω : Ω} (X : α → ℕ → ℝ)
    (hXY : ∀ n, Y n ω = X (A n ω) (pullCount A (A n ω) n ω)) (f : ℝ → M) (c : α) (t : ℕ) :
    ∑ n ∈ (Finset.range t).filter (fun n ↦ A n ω = c), f (Y n ω) =
      ∑ k ∈ Finset.range (pullCount A c t ω), f (X c k) := by
  induction t with
  | zero => simp
  | succ t ht =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hc : A t ω = c
    · have hnot : t ∉ (Finset.range t).filter (fun n ↦ A n ω = c) := by simp
      rw [ite_eq_left hc, Finset.sum_insert hnot, ht, ← hc, pullCount_action_eq_pullCount_add_one,
        Finset.sum_range_succ, add_comm, hXY t]
    · rw [ite_eq_right hc, ht, pullCount_eq_pullCount_of_action_ne hc]

/-- [INC-P000, Lemma `lem:stacks`(ii)] When the bandit is built from the reward stacks
[INC-P000, Definition `def:stacks`] (the `k`-th pull of `c` receives `X_(c,k)`), the run of HY
[INC-P000, Definition `def:hy`] is a deterministic function of the stacks (two runs on the same
stacks have the same actions: by induction on the rounds, their histories agree, the rewards being
read on the stacks at counts that agree, `pullCount_eq_of_forall_lt`), and at every batch end
`t_ℓ` the empirical distribution and the mean of the rewards of `c` observed up to `t_ℓ` are those
of the first `N_c(t_ℓ)` values of the stack of `c` (`sum_filter_eq_sum_range_pullCount`). The
hypotheses `K ≥ 2`, `w₀ ≥ 0`, `β ≥ 2`, those on `ω`, `ϑ`, `γ`, and the values of the stacks in
`[0, 1]` are not used. -/
theorem stacks_hy_run {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (_hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {w₀ β : ℝ} (_hw₀ : 0 ≤ w₀) (_hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (_hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (_hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (_hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (_hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (X : α → ℕ → ℝ) (_hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {Ω' : Type*} (O' : ℕ → Ω' → Unit) (A' : ℕ → Ω' → α) (Y' : ℕ → Ω' → ℝ) (ω' : Ω')
    (hXY' : ∀ n, Y' n ω' = X (A' n ω') (Learning.pullCount A' (A' n ω') n ω'))
    (hrun' : ∀ n, A' n ω' = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O' A' Y' n ω')) :
    -- the run is a deterministic function of the stacks
    (∀ n, A n ω = A' n ω') ∧
    -- the statistics at the batch ends are those of the stacks
    ∀ (ℓ : ℕ) (c : α),
      ((Learning.pullCount A c (g.t ℓ) ω : ENNReal)⁻¹ •
          ∑ n ∈ (Finset.range (g.t ℓ)).filter (fun n ↦ A n ω = c),
            MeasureTheory.Measure.dirac (Y n ω) =
        (Learning.pullCount A c (g.t ℓ) ω : ENNReal)⁻¹ •
          ∑ k ∈ Finset.range (Learning.pullCount A c (g.t ℓ) ω),
            MeasureTheory.Measure.dirac (X c k)) ∧
      (∑ n ∈ (Finset.range (g.t ℓ)).filter (fun n ↦ A n ω = c), Y n ω) /
          Learning.pullCount A c (g.t ℓ) ω =
        (∑ k ∈ Finset.range (Learning.pullCount A c (g.t ℓ) ω), X c k) /
          Learning.pullCount A c (g.t ℓ) ω := by
  -- the actions agree before every round, by induction on the rounds
  have hagree : ∀ n, ∀ i < n, A i ω = A' i ω' := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · rw [hrun i, hrun' i]
        congr 1
        funext j
        have hj : (j : ℕ) < i := j.isLt
        have hA : A j ω = A' j ω' := ih j hj
        have hY : Y j ω = Y' j ω' := by
          rw [hXY j, hXY' j, hA,
            pullCount_eq_of_forall_lt (fun k hk ↦ ih k (hk.trans hj)) (A' j ω')]
        rw [history_apply, history_apply, hA, hY]
  refine ⟨fun n ↦ hagree (n + 1) n n.lt_succ_self, fun ℓ c ↦ ⟨?_, ?_⟩⟩
  · rw [sum_filter_eq_sum_range_pullCount X hXY]
  · rw [sum_filter_eq_sum_range_pullCount X hXY (fun y ↦ y)]

end Incognita.P000
