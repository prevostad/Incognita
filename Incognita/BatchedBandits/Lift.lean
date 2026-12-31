/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BatchedMixture
public import Incognita.BatchedBandits.Box
public import Incognita.BatchedBandits.Duels
public import Incognita.BatchedBandits.EmpiricalArms
public import Incognita.StochasticBandits.ScreenCorePolicy

/-! # The learner `Lift`

The learner `Lift` of [INC-P019, Definitions `def:schedule` and `def:lift`]: it turns a sequential
learner for two arms (a box) into a learner for `K` arms, batched on an imposed grid. At its
decision ends it compares the arms by chains of duels (`Incognita.BatchedBandits.Duels`).

## Conventions

* **Rounds are numbered from `0`**: the paper's round `t` is the round `n = t - 1`. The levels keep
  the paper's rounds: the level of the round `n` is `D.level (n + 1)`. Decision ends and levels of
  tests keep the paper's indices `k ≥ 1`.
* The order of the arms is a numbering `e : Fin K ≃ α`; the first arm is `e 0`, and ties are broken
  by `firstArgmax e`.
* **Randomisation.** The uniform variables of the duels are the seeds `u : Seed α`, of law
  `seedLaw α`, drawn before the first round: a chain is a function of the seeds and of the stacks,
  whatever the round at which it is computed. For each `u` the learner is deterministic
  (`Lift.next`), and `lift` is the mixture of these learners (`Learning.Algorithm.mixture`), which
  has the law of the paper's learner in every environment (`Learning.lintegral_hist_mixture`).
* **Stacks.** The decisions at an end are functions of the counts `N` at this end and of stacks
  `X : α → ℕ → ℝ`. The learner uses the stacks observed at this end, completed by `0`
  (`histStack`). In the paper a duel that asks for a missing sample stops and the conditions that
  use it are false; here it goes on with zeros, and these conditions are false because the number of
  samples that they need is larger than the count.

## Main definitions

* `LiftSchedule`, `LiftSchedule.IsSchedule`, `LiftSchedule.IsAdmissible`, `LiftSchedule.period`.
* `Lift.Seed`, `Lift.seedLaw`, `Lift.duelPulls`, `Lift.worseVotes`, `Lift.testCost`,
  `Lift.meanCost`: the chains of the levels and of the pairs of arms, and their sums.
* `Lift.leader`, `Lift.testSize`, `Lift.IsRejected`, `Lift.IsAvailable`, `Lift.target`: the
  decisions.
* `histStack`, `Lift.next`, `lift`: the learner.

## Main statements

* `Lift.testSize_le_iff`: the size of a test is at most `m` if and only if some `n ≤ m` is suitable.
* `Lift.not_isRejected_leader`, `Lift.leader_mem_wellSampled`, `Lift.target_le_maxSamples`.
* `Lift.measurable_next`, `Lift.next_congr`, `isBatched_lift`: the learner is well defined and
  batched on the grid of its schedule.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter

open scoped ENNReal

namespace Incognita.BatchedBandits

/-! ### Schedules -/

/-- The data of a **schedule** of `Lift` [INC-P019, Definition `def:schedule`]; the conditions are
in `LiftSchedule.IsSchedule`. The values at `k = 0` and `t = 0` are not used. -/
structure LiftSchedule where
  /-- The decision ends `s_k`, `k ≥ 1`. -/
  stop : ℕ → ℕ
  /-- The level `λ_t` of the paper's round `t ≥ 1`. -/
  level : ℕ → ℕ
  /-- The level `i_k` of the tests made at `s_k`, `k ≥ 1`. -/
  testLevel : ℕ → ℕ
  /-- The confidence `φ_k`, `k ≥ 1`. -/
  conf : ℕ → ℝ

namespace LiftSchedule

variable {K : ℕ}

/-- The data `D` form a **schedule** on the grid `g` [INC-P019, Definition `def:schedule`]: the
decision ends are ends of `g`, increasing, with `s_1 = t_1`; the levels of the rounds and of the
tests are positive and non-decreasing, with `i_k ≤ λ_{s_k}`; the confidences are in `[0, 1]`. A
learner without a guard has the confidences `0`. -/
structure IsSchedule (g : Grid K) (D : LiftSchedule) : Prop where
  /-- The first decision end is the first end of the grid. -/
  stop_one : D.stop 1 = g.t 1
  /-- The decision ends are increasing. -/
  stop_lt : ∀ k, 1 ≤ k → D.stop k < D.stop (k + 1)
  /-- They are ends of the grid. -/
  stop_mem : ∀ k, 1 ≤ k → D.stop k ∈ Set.range g.t
  /-- The levels of the rounds are positive. -/
  one_le_level : ∀ t, 1 ≤ t → 1 ≤ D.level t
  /-- They are non-decreasing. -/
  level_mono : ∀ s t, 1 ≤ s → s ≤ t → D.level s ≤ D.level t
  /-- The levels of the tests are positive. -/
  one_le_testLevel : ∀ k, 1 ≤ k → 1 ≤ D.testLevel k
  /-- They are non-decreasing. -/
  testLevel_mono : ∀ j k, 1 ≤ j → j ≤ k → D.testLevel j ≤ D.testLevel k
  /-- `i_k ≤ λ_{s_k}`. -/
  testLevel_le : ∀ k, 1 ≤ k → D.testLevel k ≤ D.level (D.stop k)
  /-- The confidences are in `[0, 1]`. -/
  conf_mem : ∀ k, 1 ≤ k → D.conf k ∈ Set.Icc (0 : ℝ) 1

/-- The schedule `D` is **admissible** for `K` arms and the parameter `β₀` [INC-P019, Definition
`def:schedule`]: there are integers `A ≥ 1` (the paper's `α`) and `k₀ ≥ 1` such that, for `k ≥ k₀`,
(S1) `λ_{s_{k+1}} ≤ A i_k` and (S2) more than `K V_{λ_{s_{k+1}}}` rounds `t ∈ (s_k, s_{k+1}]` have
`λ_t ≥ i_{k+1}`; and (S3) for every `δ > 0`, `log s_{k+2} ≤ (1 + δ φ_k) i_k` for `k` large. -/
def IsAdmissible (K : ℕ) (β₀ : ℝ) (D : LiftSchedule) : Prop :=
  (∃ A k₀ : ℕ, 1 ≤ A ∧ 1 ≤ k₀ ∧ ∀ k, k₀ ≤ k →
    D.level (D.stop (k + 1)) ≤ A * D.testLevel k ∧
    K * Lift.maxSamples β₀ (D.level (D.stop (k + 1))) <
      #{t ∈ Ioc (D.stop k) (D.stop (k + 1)) | D.testLevel (k + 1) ≤ D.level t}) ∧
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
    Real.log (D.stop (k + 2)) ≤ (1 + δ * D.conf k) * D.testLevel k

/-- The **period** of the round `n` (the paper's round `t = n + 1`): the largest `k ≥ 1` with
`s_k ≤ n`, that is `s_k < t ≤ s_{k+1}`; it is `0` before the first decision end. -/
noncomputable def period (D : LiftSchedule) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k ↦ 1 ≤ k ∧ D.stop k ≤ n) n

/-- For a schedule, `s_k ≥ k + 1`. -/
lemma IsSchedule.lt_stop {g : Grid K} {D : LiftSchedule} (hD : D.IsSchedule g) {k : ℕ}
    (hk : 1 ≤ k) : k < D.stop k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have := g.two_le_t_one
    rw [hD.stop_one]
    omega
  | succ k hk ih =>
    have := hD.stop_lt k hk
    omega

/-- **Known case**: the period of the round `n` is `k ≥ 1` if and only if `s_k ≤ n < s_{k+1}`. -/
lemma IsSchedule.period_eq_iff {g : Grid K} {D : LiftSchedule} (hD : D.IsSchedule g) {n k : ℕ}
    (hk : 1 ≤ k) : D.period n = k ↔ D.stop k ≤ n ∧ n < D.stop (k + 1) := by
  have hmono : ∀ i j, 1 ≤ i → i ≤ j → D.stop i ≤ D.stop j := fun i j hi hij ↦ by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact ih.trans (hD.stop_lt j (hi.trans hij)).le
  rw [period, Nat.findGreatest_eq_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(h2 (by omega)).2, ?_⟩
    by_contra hlt
    have h4 := hD.lt_stop (show 1 ≤ k + 1 by omega)
    exact h3 (Nat.lt_succ_self k) (by omega) ⟨by omega, not_lt.mp hlt⟩
  · rintro ⟨h1, h2⟩
    refine ⟨((hD.lt_stop hk).trans_le h1).le, fun _ ↦ ⟨hk, h1⟩, fun j hj _ ⟨hj1, hj2⟩ ↦ ?_⟩
    have := hmono (k + 1) j (by omega) hj
    omega

end LiftSchedule

/-! ### The chains of the levels and of the pairs of arms -/

namespace Lift

/-- The **seeds** of the duels: `u (j, c, d, κ)` is the sequence of uniform variables of the duel
`κ` (from `0`) of the chain `(c, d)` of level `j`, the paper's `U_{j,c,d,κ+1}`
[INC-P019, Definition `def:duel`]. -/
abbrev Seed (α : Type*) : Type _ := ℕ × α × α × ℕ → ℕ → unitInterval

/-- The law of the seeds: they are independent and uniform on `[0, 1]`. -/
noncomputable def seedLaw (α : Type*) : Measure (Seed α) :=
  Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ volume

instance (α : Type*) : IsProbabilityMeasure (seedLaw α) := by
  unfold seedLaw
  infer_instance

section Decisions

variable {α : Type*} {K : ℕ} (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ)
  (Ψ : TwoSampleStatistic) (u : Seed α) (X : α → ℕ → ℝ) (N : α → ℕ)

/-- The variable `Ξ_{j,κ+1}(c, d)` [INC-P019, Definition `def:duel`]: the number of pulls of its
first arm by the box, in the duel `κ` of the chain `(c, d)` of level `j`, on the stacks `X`. -/
noncomputable def duelPulls (j : ℕ) (c d : α) (κ : ℕ) : ℕ :=
  chainCost box (duelLength β₀ j) (fun κ ↦ u (j, c, d, κ)) (X c) (X d) κ

/-- The number `∑_{κ ≤ r} Z_{j,κ}(c, d)` of the first `r` duels of the chain `(c, d)` of level `j`
whose verdict is "`c` is worse than `d`" [INC-P019, Definition `def:duel`]. -/
noncomputable def worseVotes (j : ℕ) (c d : α) (r : ℕ) : ℕ :=
  ∑ κ ∈ range r, chainVerdict box (duelLength β₀ j) (fun κ ↦ u (j, c, d, κ)) (X c) (X d) κ

/-- The sum `S_j(c, d) = ∑_{κ ≤ m_j} Ξ_{j,κ}(c, d)` [INC-P019, Definition `def:duel`]. -/
noncomputable def testCost (j : ℕ) (c d : α) : ℕ :=
  ∑ κ ∈ range (numDuels β₀ j), duelPulls box β₀ u X j c d κ

/-- The mean `Ξ̄_j(c, d) = J_j⁻¹ ∑_{κ ≤ J_j} Ξ_{j,κ}(c, d)` [INC-P019, Definition `def:duel`]. -/
noncomputable def meanCost (j : ℕ) (c d : α) : ℝ :=
  (∑ κ ∈ range (numMeanDuels j), (duelPulls box β₀ u X j c d κ : ℝ)) / numMeanDuels j

/-- The set `𝒲_k = {c : N_c(s_k) ≥ V_j}`, for the counts `N` at `s_k` and the level `j` of its tests
[INC-P019, Definition `def:lift`, 1]. -/
def wellSampled (j : ℕ) : Set α := {c | maxSamples β₀ j ≤ N c}

/-- The vote of the arm `c` against the arm `d` [INC-P019, Definition `def:lift`, 1]: for `c` before
`d` in the order of the arms, `c` loses if more than `2 m_j` of the first `4 m_j` duels of the chain
`(c, d)` say that it is worse, and `d` loses otherwise. This is "`c` wins", in both orders. -/
def Beats (j : ℕ) (c d : α) : Prop :=
  if e.symm c < e.symm d then worseVotes box β₀ u X j c d (4 * numDuels β₀ j) ≤ 2 * numDuels β₀ j
  else 2 * numDuels β₀ j < worseVotes box β₀ u X j d c (4 * numDuels β₀ j)

/-- **Known case**: of two different arms, exactly one wins the vote. -/
lemma beats_iff_not_beats {j : ℕ} {c d : α} (h : c ≠ d) :
    Beats e box β₀ u X j c d ↔ ¬ Beats e box β₀ u X j d c := by
  have h' : e.symm c ≠ e.symm d := fun h' ↦ h (e.symm.injective h')
  rcases lt_or_gt_of_ne h' with h1 | h1 <;> simp [Beats, h1, h1.not_gt]

variable [Fintype α]

open Classical in
/-- The number of wins of the arm `c` in the votes against the other arms of `𝒲_k`
[INC-P019, Definition `def:lift`, 1]. -/
noncomputable def wins (j : ℕ) (c : α) : ℕ :=
  ∑ d, if d ∈ wellSampled β₀ N j ∧ d ≠ c ∧ Beats e box β₀ u X j c d then 1 else 0

variable [Nonempty α]

open Classical in
/-- The **leader** `ô_k` [INC-P019, Definition `def:lift`, 1]: the arm of `𝒲_k` with the largest
number of wins, the first one in case of ties, and the first arm if `𝒲_k` is empty. -/
noncomputable def leader (j : ℕ) : α :=
  firstArgmax e fun c ↦ if c ∈ wellSampled β₀ N j then (wins e box β₀ u X N j c : ℝ) else -1

/-- **Known case**: if `𝒲_k` is not empty, the leader is one of its arms. -/
lemma leader_mem_wellSampled {j : ℕ} (h : (wellSampled β₀ N j).Nonempty) :
    leader e box β₀ u X N j ∈ wellSampled β₀ N j := by
  classical
  obtain ⟨c, hc⟩ := h
  by_contra hne
  have h1 := firstArgmax_spec e
    (fun c ↦ if c ∈ wellSampled β₀ N j then (wins e box β₀ u X N j c : ℝ) else -1) c
  rw [leader] at hne
  simp only [hc, hne, ite_true, ite_false] at h1
  have := Nat.cast_nonneg (α := ℝ) (wins e box β₀ u X N j c)
  linarith

/-- The **size** `τ_k(c, d)` of a test [INC-P019, Definition `def:lift`, 2], in `[0, ∞]`, for the
level `j` and the confidence `φ`: `S_j(c, d)` if `φ = 0`; otherwise the smallest integer
`n ≥ max(1, S_j(c, d))` such that `Ψ(X_{c,1}, …, X_{c,n}; X_{d,1}, …, X_{d,V_j}) ≥ φ j`, and `∞` if
there is none. -/
noncomputable def testSize (j : ℕ) (φ : ℝ) (c d : α) : ℕ∞ :=
  if φ = 0 then testCost box β₀ u X j c d
  else sInf ((↑) '' {n : ℕ | max 1 (testCost box β₀ u X j c d) ≤ n ∧
    φ * j ≤ Ψ n (maxSamples β₀ j) (fun i ↦ X c i) (fun i ↦ X d i)})

/-- The arm `c` is **rejected** [INC-P019, Definition `def:lift`, 2]: it is not the leader and there
is an arm `d ≠ c` of `𝒲_k` such that `∑_{κ ≤ m_j} Z_{j,κ}(c, d) ≥ (1 - η_j) m_j` and
`τ_k(c, d) ≤ N_c(s_k)`. -/
def IsRejected (j : ℕ) (φ : ℝ) (c : α) : Prop :=
  c ≠ leader e box β₀ u X N j ∧ ∃ d ∈ wellSampled β₀ N j, d ≠ c ∧
    (1 - eta β₀ j) * numDuels β₀ j ≤ worseVotes box β₀ u X j c d (numDuels β₀ j) ∧
    testSize box β₀ Ψ u X j φ c d ≤ N c

/-- The plan is **available** for the arm `c` at a round of level `i` [INC-P019, Definition
`def:lift`, 3]: `c` is rejected, `J_i Ξ̄_i(c, ô_k) ≤ N_c(s_k)` and `J_i T_i ≤ N_{ô_k}(s_k)`. -/
def IsAvailable (j : ℕ) (φ : ℝ) (i : ℕ) (c : α) : Prop :=
  IsRejected e box β₀ Ψ u X N j φ c ∧
    numMeanDuels i * meanCost box β₀ u X i c (leader e box β₀ u X N j) ≤ N c ∧
    numMeanDuels i * duelLength β₀ i ≤ N (leader e box β₀ u X N j)

open Classical in
/-- The **target** `n_c(t)` of the arm `c` at a round of level `i = λ_t` [INC-P019, Definition
`def:lift`, 3]: `min(V_i, m_i (Ξ̄_i(c, ô_k) + 2))` if the plan is available, and `V_i` otherwise. It
is a real number, as in the paper. -/
noncomputable def target (j : ℕ) (φ : ℝ) (i : ℕ) (c : α) : ℝ :=
  if IsAvailable e box β₀ Ψ u X N j φ i c then
    min (maxSamples β₀ i : ℝ)
      (numDuels β₀ i * (meanCost box β₀ u X i c (leader e box β₀ u X N j) + 2))
  else maxSamples β₀ i

omit [Fintype α] [Nonempty α] in
/-- **Known case**: a test has a size at most `m` if and only if a number `n ≤ m` of samples is
suitable; the size is an attained minimum. -/
lemma testSize_le_iff {j : ℕ} {φ : ℝ} {c d : α} {m : ℕ} :
    testSize box β₀ Ψ u X j φ c d ≤ m ↔ if φ = 0 then testCost box β₀ u X j c d ≤ m
      else ∃ n ≤ m, max 1 (testCost box β₀ u X j c d) ≤ n ∧
        φ * j ≤ Ψ n (maxSamples β₀ j) (fun i ↦ X c i) (fun i ↦ X d i) := by
  unfold testSize
  split_ifs with h
  · exact Nat.cast_le
  constructor
  · intro hle
    rcases Set.eq_empty_or_nonempty {n : ℕ | max 1 (testCost box β₀ u X j c d) ≤ n ∧
      φ * j ≤ Ψ n (maxSamples β₀ j) (fun i ↦ X c i) (fun i ↦ X d i)} with h0 | h0
    · rw [h0, Set.image_empty, sInf_empty, top_le_iff] at hle
      exact absurd hle (ENat.natCast_ne_top m)
    · obtain ⟨n, hn, hn'⟩ := csInf_mem (h0.image ((↑) : ℕ → ℕ∞))
      rw [← hn'] at hle
      exact ⟨n, Nat.cast_le.mp hle, hn⟩
  · rintro ⟨n, hnm, hn⟩
    exact (sInf_le (Set.mem_image_of_mem _ hn)).trans (Nat.cast_le.mpr hnm)

/-- **Exclusion**: the leader is never rejected. -/
lemma not_isRejected_leader (j : ℕ) (φ : ℝ) :
    ¬ IsRejected e box β₀ Ψ u X N j φ (leader e box β₀ u X N j) := fun h ↦ h.1 rfl

/-- **Known case**: a target is at most `V_i`, and it is `V_i` for an arm that is not rejected. -/
lemma target_le_maxSamples (j : ℕ) (φ : ℝ) (i : ℕ) (c : α) :
    target e box β₀ Ψ u X N j φ i c ≤ maxSamples β₀ i ∧ (¬ IsRejected e box β₀ Ψ u X N j φ c →
      target e box β₀ Ψ u X N j φ i c = maxSamples β₀ i) := by
  unfold target
  refine ⟨?_, fun h ↦ ite_eq_right fun h' ↦ h h'.1⟩
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-! ### Measurability of the decisions -/

section Measurability

variable [MeasurableSpace α] [MeasurableSingletonClass α]
  {Ω : Type*} [MeasurableSpace Ω] {u : Ω → Seed α} {X : Ω → α → ℕ → ℝ} {N : Ω → α → ℕ}
  (hu : Measurable u) (hX : Measurable X) (hN : Measurable N)

omit [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

include hu hX

lemma measurable_duelPulls (j : ℕ) (c d : α) (κ : ℕ) :
    Measurable fun ω ↦ duelPulls box β₀ (u ω) (X ω) j c d κ :=
  measurable_chainCost (w := fun ω κ ↦ u ω (j, c, d, κ))
    (fun κ ↦ (measurable_pi_apply (j, c, d, κ)).comp hu) ((measurable_pi_apply c).comp hX)
    ((measurable_pi_apply d).comp hX) κ

lemma measurable_worseVotes (j : ℕ) (c d : α) (r : ℕ) :
    Measurable fun ω ↦ worseVotes box β₀ (u ω) (X ω) j c d r :=
  Finset.measurable_sum _ fun κ _ ↦ measurable_chainVerdict (w := fun ω κ ↦ u ω (j, c, d, κ))
    (fun κ ↦ (measurable_pi_apply (j, c, d, κ)).comp hu) ((measurable_pi_apply c).comp hX)
    ((measurable_pi_apply d).comp hX) κ

lemma measurable_testCost (j : ℕ) (c d : α) :
    Measurable fun ω ↦ testCost box β₀ (u ω) (X ω) j c d :=
  Finset.measurable_sum _ fun κ _ ↦ measurable_duelPulls box β₀ hu hX j c d κ

lemma measurable_meanCost (j : ℕ) (c d : α) :
    Measurable fun ω ↦ meanCost box β₀ (u ω) (X ω) j c d :=
  (Finset.measurable_sum _ fun κ _ ↦
    measurable_from_nat.comp (measurable_duelPulls box β₀ hu hX j c d κ)).div_const _

lemma measurableSet_beats (j : ℕ) (c d : α) :
    MeasurableSet {ω | Beats e box β₀ (u ω) (X ω) j c d} := by
  unfold Beats
  split_ifs
  · exact measurableSet_le (measurable_worseVotes box β₀ hu hX j c d _) measurable_const
  · exact measurableSet_lt measurable_const (measurable_worseVotes box β₀ hu hX j d c _)

include hN

lemma measurableSet_testSize_le (j : ℕ) (φ : ℝ) (c d : α) :
    MeasurableSet {ω | testSize box β₀ Ψ (u ω) (X ω) j φ c d ≤ N ω c} := by
  have hS := measurable_testCost box β₀ hu hX j c d
  have hNc : Measurable fun ω ↦ N ω c := (measurable_pi_apply c).comp hN
  simp only [testSize_le_iff]
  split_ifs
  · exact measurableSet_le hS hNc
  · simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun n ↦ (measurableSet_le measurable_const hNc).inter
      ((measurableSet_le (measurable_const.max hS) measurable_const).inter
        (measurableSet_le measurable_const (measurable_coe_nnreal_real.comp
          ((Ψ.measurable n (maxSamples β₀ j)).comp (Measurable.prodMk ?_ ?_)))))
    · exact Measurable.of_eval fun i ↦ (measurable_pi_apply (i : ℕ)).comp
        ((measurable_pi_apply c).comp hX)
    · exact Measurable.of_eval fun i ↦ (measurable_pi_apply (i : ℕ)).comp
        ((measurable_pi_apply d).comp hX)

variable [Fintype α]

lemma measurable_wins (j : ℕ) (c : α) :
    Measurable fun ω ↦ wins e box β₀ (u ω) (X ω) (N ω) j c := by
  classical
  refine Finset.measurable_sum _ fun d _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le measurable_const ((measurable_pi_apply d).comp hN)).inter
    ((MeasurableSet.const _).inter (measurableSet_beats e box β₀ hu hX j c d))

variable [Nonempty α] [MeasurableSpace α]

lemma measurable_leader (j : ℕ) :
    Measurable fun ω ↦ leader e box β₀ (u ω) (X ω) (N ω) j := by
  classical
  exact measurable_firstArgmax e fun c ↦ Measurable.ite
    (measurableSet_le measurable_const ((measurable_pi_apply c).comp hN))
    (measurable_from_nat.comp (measurable_wins e box β₀ hu hX hN j c)) measurable_const

variable [MeasurableSingletonClass α]

lemma measurableSet_isRejected (j : ℕ) (φ : ℝ) (c : α) :
    MeasurableSet {ω | IsRejected e box β₀ Ψ (u ω) (X ω) (N ω) j φ c} := by
  unfold IsRejected
  simp only [Set.ofPred_and, Set.ofPred_exists]
  refine (measurableSet_eq_fun measurable_const
    (measurable_leader e box β₀ hu hX hN j)).compl.inter (MeasurableSet.iUnion fun d ↦ ?_)
  exact
    (measurableSet_le measurable_const ((measurable_pi_apply d).comp hN)).inter
      ((MeasurableSet.const _).inter ((measurableSet_le measurable_const
        (measurable_from_nat.comp (measurable_worseVotes box β₀ hu hX j c d _))).inter
          (measurableSet_testSize_le box β₀ Ψ hu hX hN j φ c d)))

lemma measurable_target (j : ℕ) (φ : ℝ) (i : ℕ) (c : α) :
    Measurable fun ω ↦ target e box β₀ Ψ (u ω) (X ω) (N ω) j φ i c := by
  classical
  have hL := measurable_leader e box β₀ hu hX hN j
  have hM : Measurable fun ω ↦
      meanCost box β₀ (u ω) (X ω) i c (leader e box β₀ (u ω) (X ω) (N ω) j) :=
    HY.measurable_comp_arm (fun d ↦ measurable_meanCost box β₀ hu hX i c d) hL
  have hNL : Measurable fun ω ↦ N ω (leader e box β₀ (u ω) (X ω) (N ω) j) :=
    HY.measurable_comp_arm (F := fun d ω ↦ N ω d) (fun d ↦ (measurable_pi_apply d).comp hN) hL
  refine Measurable.ite ((measurableSet_isRejected e box β₀ Ψ hu hX hN j φ c).inter
    ((measurableSet_le (measurable_const.mul hM)
      (measurable_from_nat.comp ((measurable_pi_apply c).comp hN))).inter
        (measurableSet_le measurable_const hNL))) ?_ measurable_const
  exact measurable_const.min (measurable_const.mul (hM.add_const 2))

end Measurability

end Decisions

end Lift

/-! ### The learner -/

section Learner

variable {α : Type*} [DecidableEq α] [Nonempty α] {n : ℕ}

/-- The **stacks observed** in the rounds `< s` of a history: `histStack s h c i` is the reward of
the `(i + 1)`-th pull of the arm `c` among these rounds, and `0` if there is none. It is the reward
table `ScreenCore.tableOf` of the history. For `s = n` it is the `TransferBandits.observedStack` of
[INC-P018] (`histStack_eq_observedStack`, in `Incognita.BatchedBandits.RelationsP019`); `lift` needs
the cutoff `s`, since it decides from the rewards read at its last decision end. -/
noncomputable def histStack (s : ℕ) (h : Hist Unit α ℝ n) : α → ℕ → ℝ :=
  StochasticBandits.ScreenCore.tableOf s
    (fun i ↦ if hi : i < n then (h ⟨i, hi⟩).action else Classical.arbitrary α)
    (LMLExplore.Bandits.histReward h)

/-- The observed stacks depend only on the actions and on the rewards of the rounds `< s`. -/
lemma histStack_congr {s : ℕ} {h h' : Hist Unit α ℝ n} (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < s → (h i).feedback = (h' i).feedback) :
    histStack s h = histStack s h' := by
  funext c i
  unfold histStack StochasticBandits.ScreenCore.tableOf
  simp only [ha]
  refine sum_congr rfl fun r hr ↦ ?_
  congr 1
  simp only [LMLExplore.Bandits.histReward_def]
  split_ifs with hrn
  · exact hy ⟨r, hrn⟩ (mem_range.mp hr)
  · rfl

lemma measurable_histStack [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] (s : ℕ) :
    Measurable fun h : Hist Unit α ℝ n ↦ histStack s h :=
  HY.measurable_comp_arm (F := fun (a : Fin n → α) (h : Hist Unit α ℝ n) ↦
      StochasticBandits.ScreenCore.tableOf s
        (fun i ↦ if hi : i < n then a ⟨i, hi⟩ else Classical.arbitrary α)
        (LMLExplore.Bandits.histReward h))
    (G := fun h i ↦ (h i).action)
    (fun _ ↦ (StochasticBandits.ScreenCore.measurable_tableOf s _).comp
      (LMLExplore.Bandits.measurable_histReward n))
    (Measurable.of_eval fun i ↦ Round.measurable_action.comp (measurable_pi_apply i))

namespace Lift

variable [Fintype α] {K : ℕ} (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ)
  (Ψ : TwoSampleStatistic) (D : LiftSchedule)

/-- The arm `c` is **below its target** at the round `n` (the paper's `t = n + 1`), in the period
`k = D.period n ≥ 1`: `N_c(t - 1) < n_c(t)` [INC-P019, Definition `def:lift`, 4]. The decisions use
the counts and the observed stacks at `s_k`. -/
def IsBelowTarget (u : Seed α) (h : Hist Unit α ℝ n) (c : α) : Prop :=
  (pullCount' n h c : ℝ) < target e box β₀ Ψ u (histStack (D.stop (D.period n)) h)
    (HY.count h (D.stop (D.period n))) (D.testLevel (D.period n)) (D.conf (D.period n))
    (D.level (n + 1)) c

/-- The **leader** `ô_k` of the period `k = D.period n ≥ 1` of the round `n`. -/
noncomputable def currentLeader (u : Seed α) (h : Hist Unit α ℝ n) : α :=
  leader e box β₀ u (histStack (D.stop (D.period n)) h) (HY.count h (D.stop (D.period n)))
    (D.testLevel (D.period n))

open Classical in
/-- The arm pulled by `Lift` at the round `n` (the paper's `t = n + 1`), with the seeds `u`, after
the history `h` of the rounds `0, …, n - 1` [INC-P019, Definition `def:lift`]:
* before the first decision end (`t ≤ s_1`), an arm with the smallest count;
* in the period `s_k < t ≤ s_{k+1}`, the arm with the smallest count `N_c(t - 1)` among the arms
  below their targets, if there is one, and the leader `ô_k` otherwise.
Ties are broken by the order of the arms. The value `-(n + 1)` given to the arms that are not below
their targets is smaller than all the others, the counts being at most `n`. -/
noncomputable def next (u : Seed α) (n : ℕ) (h : Hist Unit α ℝ n) : α :=
  if n < D.stop 1 then firstArgmax e fun c ↦ -(pullCount' n h c : ℝ)
  else if ∃ c, IsBelowTarget e box β₀ Ψ D u h c then
    firstArgmax e fun c ↦
      if IsBelowTarget e box β₀ Ψ D u h c then -(pullCount' n h c : ℝ) else -((n : ℝ) + 1)
  else currentLeader e box β₀ D u h

/-- **Known case**: before the first decision end, `Lift` pulls an arm with the smallest count. -/
lemma pullCount'_next_le (u : Seed α) (h : Hist Unit α ℝ n) (hn : n < D.stop 1) (c : α) :
    pullCount' n h (next e box β₀ Ψ D u n h) ≤ pullCount' n h c := by
  have h1 := firstArgmax_spec e (fun c ↦ -(pullCount' n h c : ℝ)) c
  simp only [next, hn, ite_true]
  exact_mod_cast neg_le_neg_iff.mp h1

/-- **Known case**: after the first decision end, if an arm `c` is below its target, `Lift` pulls an
arm below its target whose count is at most that of `c`. -/
lemma isBelowTarget_next (u : Seed α) (h : Hist Unit α ℝ n) (hn : D.stop 1 ≤ n) {c : α}
    (hc : IsBelowTarget e box β₀ Ψ D u h c) :
    IsBelowTarget e box β₀ Ψ D u h (next e box β₀ Ψ D u n h) ∧
      pullCount' n h (next e box β₀ Ψ D u n h) ≤ pullCount' n h c := by
  classical
  have h1 := firstArgmax_spec e (fun c ↦
    if IsBelowTarget e box β₀ Ψ D u h c then -(pullCount' n h c : ℝ) else -((n : ℝ) + 1)) c
  have hle : (pullCount' n h c : ℝ) ≤ n := by
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  have h2 : next e box β₀ Ψ D u n h = firstArgmax e fun c ↦
      if IsBelowTarget e box β₀ Ψ D u h c then -(pullCount' n h c : ℝ) else -((n : ℝ) + 1) := by
    simp only [next, not_lt.mpr hn, ite_false, show ∃ c, IsBelowTarget e box β₀ Ψ D u h c from
      ⟨c, hc⟩, ite_true]
  rw [← h2] at h1
  by_cases hb : IsBelowTarget e box β₀ Ψ D u h (next e box β₀ Ψ D u n h)
  · simp only [hc, hb, ite_true, neg_le_neg_iff, Nat.cast_le] at h1
    exact ⟨hb, h1⟩
  · simp only [hc, hb, ite_true, ite_false] at h1
    linarith

/-- **Known case**: after the first decision end, if no arm is below its target, `Lift` pulls the
leader. -/
lemma next_of_forall_not (u : Seed α) (h : Hist Unit α ℝ n) (hn : D.stop 1 ≤ n)
    (hc : ∀ c, ¬ IsBelowTarget e box β₀ Ψ D u h c) :
    next e box β₀ Ψ D u n h = currentLeader e box β₀ D u h := by
  simp [next, not_lt.mpr hn, hc]

/-- The arm pulled at a round of the period `k` depends only on the actions and on the rewards of
the rounds `< s_k`. -/
lemma next_congr (u : Seed α) {h h' : Hist Unit α ℝ n} (ha : ∀ i, (h i).action = (h' i).action)
    (hy : D.stop 1 ≤ n → ∀ i : Fin n, (i : ℕ) < D.stop (D.period n) →
      (h i).feedback = (h' i).feedback) :
    next e box β₀ Ψ D u n h = next e box β₀ Ψ D u n h' := by
  have h1 : pullCount' n h = pullCount' n h' := funext (HY.pullCount'_congr ha)
  by_cases hn : n < D.stop 1
  · simp only [next, hn, ite_true, h1]
  have h2 := histStack_congr ha (hy (not_lt.mp hn))
  have h3 : HY.count h (D.stop (D.period n)) = HY.count h' (D.stop (D.period n)) :=
    funext (HY.count_congr ha _)
  have h4 : IsBelowTarget e box β₀ Ψ D u h = IsBelowTarget e box β₀ Ψ D u h' := by
    funext c
    rw [IsBelowTarget, IsBelowTarget, h1, h2, h3]
  have h5 : currentLeader e box β₀ D u h = currentLeader e box β₀ D u h' := by
    rw [currentLeader, currentLeader, h2, h3]
  unfold next
  rw [h1, h4, h5]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The arm pulled by `Lift` is a measurable function of the seeds and of the history. -/
lemma measurable_next {Ω : Type*} [MeasurableSpace Ω] {u : Ω → Seed α} {H : Ω → Hist Unit α ℝ n}
    (hu : Measurable u) (hH : Measurable H) :
    Measurable fun ω ↦ next e box β₀ Ψ D (u ω) n (H ω) := by
  classical
  have hX : Measurable fun ω ↦ histStack (D.stop (D.period n)) (H ω) :=
    (measurable_histStack _).comp hH
  have hN : Measurable fun ω ↦ HY.count (H ω) (D.stop (D.period n)) :=
    Measurable.of_eval fun c ↦ (HY.measurable_count _ c).comp hH
  have hp (c : α) : Measurable fun ω ↦ (pullCount' n (H ω) c : ℝ) :=
    measurable_from_nat.comp ((measurable_pullCount' n c).comp hH)
  have hB (c : α) : MeasurableSet {ω | IsBelowTarget e box β₀ Ψ D (u ω) (H ω) c} :=
    measurableSet_lt (hp c) (measurable_target e box β₀ Ψ hu hX hN _ _ _ c)
  unfold next
  refine Measurable.ite (MeasurableSet.const _) (measurable_firstArgmax e fun c ↦ (hp c).neg)
    (Measurable.ite ?_ (measurable_firstArgmax e fun c ↦
      Measurable.ite (hB c) (hp c).neg measurable_const)
      (measurable_leader e box β₀ hu hX hN _))
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion hB

/-- The learner `Lift` for given seeds: a deterministic LML algorithm. -/
noncomputable def seeded (u : Seed α) : Algorithm Unit α ℝ :=
  Algorithm.deterministic (fun n x ↦ next e box β₀ Ψ D u n x.1) fun _ ↦
    measurable_next e box β₀ Ψ D measurable_const measurable_fst

lemma seeded_policy (u : Seed α) (n : ℕ) (x : Hist Unit α ℝ n × Unit) :
    (seeded e box β₀ Ψ D u).policy n x = Measure.dirac (next e box β₀ Ψ D u n x.1) := by
  simp [seeded, Kernel.deterministic_apply]

lemma measurable_seeded_policy (n : ℕ) (a : α) :
    Measurable fun x : Seed α × (Hist Unit α ℝ n × Unit) ↦
      (seeded e box β₀ Ψ D x.1).policy n x.2 {a} := by
  simp only [seeded_policy]
  exact (measurable_of_countable fun b : α ↦ Measure.dirac b {a}).comp
    (measurable_next e box β₀ Ψ D measurable_fst measurable_snd.fst)

/-- For given seeds, `Lift` is batched on the grid of its schedule. -/
lemma isBatched_seeded {g : Grid K} (hD : D.IsSchedule g) (u : Seed α) :
    IsBatched (seeded e box β₀ Ψ D u) g := by
  intro n h h' ha hy
  rw [seeded_policy, seeded_policy, next_congr e box β₀ Ψ D u ha fun hn i hi ↦ hy i ?_]
  -- the last decision end before the round `n` is an end of the grid
  have h1 : 1 ≤ D.period n ∧ D.stop (D.period n) ≤ n :=
    Nat.findGreatest_spec (P := fun k ↦ 1 ≤ k ∧ D.stop k ≤ n)
      ((hD.lt_stop le_rfl).trans_le hn).le ⟨le_rfl, hn⟩
  obtain ⟨ℓ, hℓ⟩ := hD.stop_mem _ h1.1
  have h2 := g.lt_t_batchOf n
  have h3 : ℓ < g.batchOf n := g.strictMono.lt_iff_lt.mp (by rw [hℓ]; omega)
  have h4 := g.strictMono.monotone (show ℓ ≤ g.batchOf n - 1 by omega)
  omega

end Lift

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {K : ℕ}

/-- The learner **`Lift`** [INC-P019, Definition `def:lift`], for the numbering `e` of the arms, the
box `box`, the parameter `β₀`, the guard `Ψ` and the schedule `D`: the seeds of the duels are drawn
from `Lift.seedLaw α` before the first round, then the arm of the round `n` is
`Lift.next e box β₀ Ψ D u n h`. It is one LML algorithm, the mixture over the seeds. The guard is
read only at the ends where the confidence is not `0`; a learner without a guard has `Ψ = 0` and
the confidences `0`. The paper takes `β₀ ≥ 1` and a schedule on a grid
(`LiftSchedule.IsSchedule`). -/
noncomputable def lift (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ)
    (Ψ : TwoSampleStatistic) (D : LiftSchedule) : Algorithm Unit α ℝ :=
  Algorithm.mixture (Lift.seedLaw α) (Lift.seeded e box β₀ Ψ D)
    (Lift.measurable_seeded_policy e box β₀ Ψ D)

/-- **Witness**: `Lift` is batched on the grid of its schedule ("All the quantities used at `s_k`
can be computed from the rewards received up to `s_k`", after Definition `def:lift`). -/
lemma isBatched_lift (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ)
    (Ψ : TwoSampleStatistic) {D : LiftSchedule} {g : Grid K} (hD : D.IsSchedule g) :
    IsBatched (lift e box β₀ Ψ D) g :=
  isBatched_mixture _ _ fun u ↦ Lift.isBatched_seeded e box β₀ Ψ D hD u

end Learner

end Incognita.BatchedBandits
