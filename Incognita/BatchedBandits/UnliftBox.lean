/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StackLearner

/-! # A box made from a batched learner

The box of [INC-P019, Definition `def:unlift`]: a sequential learner for two arms made from a
learner `π` for two arms, batched on a grid `g`. It runs `π` many times up to an end `t_{ℓ+1}`. The
actions of `π` in the batch `ℓ + 2` need no new reward: they are computed, not played, and they give
a verdict.

## Conventions

* The paper's arm `1` is the arm `0`, its arm `2` is the arm `1`, as in `pairBandit`.
* Rounds are numbered from `0`: the batch `ℓ + 2` is the set of the rounds
  `t_{ℓ+1} ≤ s < t_{ℓ+2}`, and the phase `n` the set of the rounds `⌈e^n⌉ ≤ m < ⌈e^{n+1}⌉`.
* A trial is a duel of `π` of length `t_{ℓ+1}` (`Incognita.BatchedBandits.Duels`), with one
  sequence of seeds, and the trials of a level are a chain. For its verdict the run of `π` goes on,
  with the same seeds, up to the round `t_{ℓ+2}`, on the stacks where the elements that the trial
  did not read are replaced by `0`. As `π` is batched on `g`, the law of its actions in this batch
  does not depend on the value chosen for these rewards.

## Main definitions

* `UnliftBox.rank`, `UnliftBox.margin`, `UnliftBox.numTrials`, `UnliftBox.trialLength`: the numbers
  `ℓ(j)`, `η'_j`, `m'_j` and `t_{ℓ(j)+1}`.
* `UnliftBox.verdict`, `UnliftBox.worseTrials`: the verdicts of the trials.
* `UnliftBox.phaseEnd`, `UnliftBox.play`, `UnliftBox.next`: the decisions.
* `unliftBox`: the box `ϖ_π`.

## Main statements (checks)

* `UnliftBox.rank_eq`, `UnliftBox.rank_eq_of_forall`: the two cases of the definition of `ℓ(j)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset

namespace Incognita.BatchedBandits

namespace UnliftBox

variable (g : Grid 2) (π : Algorithm Unit (Fin 2) ℝ) (ℓ₀ : ℕ)

/-! ### The parameters -/

/-- The rank `ℓ(j)` [INC-P019, Definition `def:unlift`]: the largest `ℓ ≥ ℓ₀` with
`t_{ℓ+2} ≤ j^{1/16}`, and `ℓ₀` if there is none. Such an `ℓ` is at most `j`. -/
noncomputable def rank (j : ℕ) : ℕ :=
  max ℓ₀ (Nat.findGreatest (fun ℓ ↦ (g.t (ℓ + 2) : ℝ) ≤ (j : ℝ) ^ (1 / 16 : ℝ)) j)

variable {g ℓ₀} in
/-- **Known case**: `ℓ(j) = ℓ` if `ℓ ≥ ℓ₀` and `t_{ℓ+2} ≤ j^{1/16} < t_{ℓ+3}`. -/
lemma rank_eq {j ℓ : ℕ} (hℓ : ℓ₀ ≤ ℓ) (h1 : (g.t (ℓ + 2) : ℝ) ≤ (j : ℝ) ^ (1 / 16 : ℝ))
    (h2 : (j : ℝ) ^ (1 / 16 : ℝ) < g.t (ℓ + 3)) : rank g ℓ₀ j = ℓ := by
  have hj : 1 ≤ j := by
    by_contra h
    obtain rfl : j = 0 := by omega
    have h3 := g.two_le_t (show 1 ≤ ℓ + 2 by omega)
    norm_num at h1
    omega
  have h3 : (j : ℝ) ^ (1 / 16 : ℝ) ≤ j :=
    Real.rpow_le_self_of_one_le (by exact_mod_cast hj) (by norm_num)
  have h4 : ℓ ≤ j := by
    have h5 : g.t (ℓ + 2) ≤ j := by exact_mod_cast h1.trans h3
    have := g.le_t (ℓ + 2)
    omega
  have h6 : Nat.findGreatest (fun ℓ ↦ (g.t (ℓ + 2) : ℝ) ≤ (j : ℝ) ^ (1 / 16 : ℝ)) j = ℓ := by
    refine Nat.findGreatest_eq_iff.2 ⟨h4, fun _ ↦ h1, fun m hm _ h ↦ ?_⟩
    exact absurd ((g.t_le_t (show ℓ + 3 ≤ m + 2 by omega)).trans h) (not_le.2 h2)
  rw [rank, h6, max_eq_right hℓ]

variable {g ℓ₀} in
/-- **Known case**: `ℓ(j) = ℓ₀` if no `ℓ ≥ ℓ₀` satisfies `t_{ℓ+2} ≤ j^{1/16}`. -/
lemma rank_eq_of_forall {j : ℕ} (h : ∀ ℓ, ℓ₀ ≤ ℓ → (j : ℝ) ^ (1 / 16 : ℝ) < g.t (ℓ + 2)) :
    rank g ℓ₀ j = ℓ₀ := by
  refine max_eq_left (not_lt.1 fun hlt ↦ ?_)
  exact absurd (Nat.findGreatest_of_ne_zero (m := Nat.findGreatest
    (fun ℓ ↦ (g.t (ℓ + 2) : ℝ) ≤ (j : ℝ) ^ (1 / 16 : ℝ)) j) rfl (by omega))
    (not_le.2 (h _ hlt.le))

/-- The margin `η'_j = b_j^{-1/2}`, `b_j = log t_{ℓ(j)+2}` being the logarithm of the horizon of a
trial [INC-P019, Definition `def:unlift`]. -/
noncomputable def margin (j : ℕ) : ℝ := g.logEnd (rank g ℓ₀ j + 2) ^ (-(1 / 2 : ℝ))

/-- The number `m'_j = ⌈(1 + 2 η'_j) j / b_j⌉` of trials of a test of level `j`
[INC-P019, Definition `def:unlift`]. -/
noncomputable def numTrials (j : ℕ) : ℕ :=
  ⌈(1 + 2 * margin g ℓ₀ j) * (j / g.logEnd (rank g ℓ₀ j + 2))⌉₊

/-- The number `t_{ℓ(j)+1}` of rounds played by a trial of level `j` [INC-P019, Definition
`def:unlift`]. -/
noncomputable def trialLength (j : ℕ) : ℕ := g.t (rank g ℓ₀ j + 1)

/-! ### The verdicts -/

/-- The **verdict** of the trial `κ` (from `0`) of rank `ℓ` [INC-P019, Definition `def:unlift`],
for the seeds `w κ` and the stacks `x` and `y`: it is `1` ("the first arm is worse") if at most
`B_{ℓ+2} / 2` of the actions of `π` in the batch `ℓ + 2` are the first arm, and `0` ("the second arm
is worse") otherwise. The trial plays `t_{ℓ+1}` rounds, from the first element of each stack that
the previous trials did not read; the actions of the batch `ℓ + 2` are computed from what it read:
`(Set.Iio a).indicator x` is the stack `x` where the elements after the first `a` are replaced by
`0`. -/
noncomputable def verdict (ℓ : ℕ) (w : ℕ → ℕ → unitInterval) (x y : ℕ → ℝ) (κ : ℕ) : ℕ :=
  if (#{s ∈ Ico (g.t (ℓ + 1)) (g.t (ℓ + 2)) | ArrayModel.action π s (w κ,
      duelArray ((Set.Iio (chainRead π (g.t (ℓ + 1)) w x y (κ + 1)).1).indicator x)
        ((Set.Iio (chainRead π (g.t (ℓ + 1)) w x y (κ + 1)).2).indicator y)
        (chainRead π (g.t (ℓ + 1)) w x y κ)) = 0} : ℝ) ≤ ((g.t (ℓ + 2) : ℝ) - g.t (ℓ + 1)) / 2
  then 1 else 0

/-- The number of the first `r` trials of level `j` whose verdict is "the first arm is worse"
[INC-P019, Definition `def:unlift`]. The seeds are those of the chain `(1, 2)` of level `j`. -/
noncomputable def worseTrials (j : ℕ) (u : Lift.Seed (Fin 2)) (X : Fin 2 → ℕ → ℝ) (r : ℕ) : ℕ :=
  ∑ κ ∈ range r, verdict g π (rank g ℓ₀ j) (fun κ ↦ u (j, 0, 1, κ)) (X 0) (X 1) κ

/-! ### The decisions -/

/-- The round `s'_n = ⌈e^n⌉` at which the phase `n` begins [INC-P019, Definition `def:unlift`]. -/
noncomputable def phaseEnd (n : ℕ) : ℕ := ⌈Real.exp n⌉₊

/-- "To make the first `r` trials of level `j`", then to play `b` [INC-P019, Definition
`def:unlift`]: the arm of the first element that these trials need and that is not known, if there
is one, and `b` otherwise. -/
noncomputable def trialsThen (j : ℕ) (u : Lift.Seed (Fin 2)) (X : Fin 2 → ℕ → ℝ) (N : Fin 2 → ℕ)
    (r : ℕ) (b : Fin 2) : Fin 2 :=
  nextRequest (chainArm π (trialLength g ℓ₀ j) (fun κ ↦ u (j, 0, 1, κ)) (X 0) (X 1)) N
    (r * trialLength g ℓ₀ j) b

open Classical in
/-- The arm pulled in a phase of level `j` [INC-P019, Definition `def:unlift`], for the seeds `u`,
the observed stacks `X` and the counts `N`:
1. make the first `m'_j` trials;
2. if at least `(1 - η'_j) m'_j` verdicts are "the first arm is worse", the leader is the second
   arm; otherwise, if at least `(1 - η'_j) m'_j` are "the second arm is worse", it is the first arm;
   otherwise make the trials up to `4 m'_j`, and the leader is the arm designated as worse in the
   smaller number of these trials, the first arm in case of equality;
3. pull the leader. -/
noncomputable def play (j : ℕ) (u : Lift.Seed (Fin 2)) (X : Fin 2 → ℕ → ℝ) (N : Fin 2 → ℕ) :
    Fin 2 :=
  trialsThen g π ℓ₀ j u X N (numTrials g ℓ₀ j)
    (if (1 - margin g ℓ₀ j) * numTrials g ℓ₀ j ≤ worseTrials g π ℓ₀ j u X (numTrials g ℓ₀ j) then 1
    else if (1 - margin g ℓ₀ j) * numTrials g ℓ₀ j ≤
      (numTrials g ℓ₀ j : ℝ) - worseTrials g π ℓ₀ j u X (numTrials g ℓ₀ j) then 0
    else trialsThen g π ℓ₀ j u X N (4 * numTrials g ℓ₀ j)
      (if 4 * numTrials g ℓ₀ j - worseTrials g π ℓ₀ j u X (4 * numTrials g ℓ₀ j) <
        worseTrials g π ℓ₀ j u X (4 * numTrials g ℓ₀ j) then 1 else 0))

/-- The arm pulled at the round `m` (the paper's `t = m + 1`) [INC-P019, Definition `def:unlift`]:
the first arm for `t ≤ s'_{n₀}`, then `play` at the level `n + 1` in the phase
`s'_n < t ≤ s'_{n+1}`. -/
noncomputable def next (n₀ m : ℕ) (p : Lift.Seed (Fin 2) × (Fin 2 → ℕ → ℝ) × (Fin 2 → ℕ)) :
    Fin 2 :=
  if m < phaseEnd n₀ then 0
  else play g π ℓ₀ (phaseIndex phaseEnd m + 1) p.1 p.2.1 p.2.2

/-! ### Measurability -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {u : Ω → Lift.Seed (Fin 2)} {X : Ω → Fin 2 → ℕ → ℝ}
  {N : Ω → Fin 2 → ℕ}

lemma measurable_indicator_Iio {x : Ω → ℕ → ℝ} (hx : Measurable x) (a : ℕ) :
    Measurable fun ω ↦ (Set.Iio a).indicator (x ω) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Set.indicator_apply]
  split_ifs
  · exact (measurable_pi_apply i).comp hx
  · exact measurable_const

lemma measurable_verdict (ℓ : ℕ) {w : Ω → ℕ → ℕ → unitInterval} {x y : Ω → ℕ → ℝ}
    (hw : ∀ κ, Measurable fun ω ↦ w ω κ) (hx : Measurable x) (hy : Measurable y) (κ : ℕ) :
    Measurable fun ω ↦ verdict g π ℓ (w ω) (x ω) (y ω) κ := by
  have hr := measurable_chainRead (box := π) (T := g.t (ℓ + 1)) hw hx hy
  have ha (s : ℕ) : Measurable fun ω ↦ ArrayModel.action π s (w ω κ,
      duelArray ((Set.Iio (chainRead π (g.t (ℓ + 1)) (w ω) (x ω) (y ω) (κ + 1)).1).indicator (x ω))
        ((Set.Iio (chainRead π (g.t (ℓ + 1)) (w ω) (x ω) (y ω) (κ + 1)).2).indicator (y ω))
        (chainRead π (g.t (ℓ + 1)) (w ω) (x ω) (y ω) κ)) := by
    have hq (q : (ℕ × ℕ) × ℕ × ℕ) : Measurable fun ω ↦ ArrayModel.action π s (w ω κ,
        duelArray ((Set.Iio q.1.1).indicator (x ω)) ((Set.Iio q.1.2).indicator (y ω)) q.2) := by
      refine (ArrayModel.measurable_action π s).comp
        ((hw κ).prodMk (Measurable.of_eval fun i ↦ Measurable.of_eval fun a ↦ ?_))
      fin_cases a
      · exact (measurable_pi_apply (q.2.1 + i)).comp (measurable_indicator_Iio hx q.1.1)
      · exact (measurable_pi_apply (q.2.2 + i)).comp (measurable_indicator_Iio hy q.1.2)
    exact (HY.measurable_comp_arm hq ((hr (κ + 1)).prodMk (hr κ)) :)
  refine Measurable.ite (measurableSet_le (measurable_from_nat.comp ?_) measurable_const)
    measurable_const measurable_const
  simp only [card_filter]
  exact Finset.measurable_sum _ fun s _ ↦
    Measurable.ite (ha s (measurableSet_singleton 0)) measurable_const measurable_const

lemma measurable_worseTrials (hu : Measurable u) (hX : Measurable X) (j r : ℕ) :
    Measurable fun ω ↦ worseTrials g π ℓ₀ j (u ω) (X ω) r :=
  Finset.measurable_sum _ fun κ _ ↦ measurable_verdict g π _ (w := fun ω κ ↦ u ω (j, 0, 1, κ))
    (fun κ ↦ (measurable_pi_apply (j, (0 : Fin 2), (1 : Fin 2), κ)).comp hu)
    ((measurable_pi_apply 0).comp hX) ((measurable_pi_apply 1).comp hX) κ

lemma measurable_trialsThen (hu : Measurable u) (hX : Measurable X) (hN : Measurable N) (j r : ℕ)
    {b : Ω → Fin 2} (hb : Measurable b) :
    Measurable fun ω ↦ trialsThen g π ℓ₀ j (u ω) (X ω) (N ω) r (b ω) :=
  measurable_nextRequest (A := fun ω ↦ chainArm π (trialLength g ℓ₀ j)
      (fun κ ↦ u ω (j, 0, 1, κ)) (X ω 0) (X ω 1))
    (measurable_chainArm (w := fun ω κ ↦ u ω (j, 0, 1, κ))
      (fun κ ↦ (measurable_pi_apply (j, (0 : Fin 2), (1 : Fin 2), κ)).comp hu)
      ((measurable_pi_apply 0).comp hX) ((measurable_pi_apply 1).comp hX)) hN hb _

lemma measurable_play (hu : Measurable u) (hX : Measurable X) (hN : Measurable N) (j : ℕ) :
    Measurable fun ω ↦ play g π ℓ₀ j (u ω) (X ω) (N ω) := by
  classical
  have h1 (r : ℕ) := measurable_worseTrials g π ℓ₀ hu hX j r
  have h2 (r : ℕ) : Measurable fun ω ↦ (worseTrials g π ℓ₀ j (u ω) (X ω) r : ℝ) :=
    measurable_from_nat.comp (h1 r)
  exact measurable_trialsThen g π ℓ₀ hu hX hN j _ (Measurable.ite
    (measurableSet_le measurable_const (h2 _)) measurable_const (Measurable.ite
      (measurableSet_le measurable_const (measurable_const.sub (h2 _))) measurable_const
        (measurable_trialsThen g π ℓ₀ hu hX hN j _ (Measurable.ite
          (measurableSet_lt (measurable_const.sub (h1 _)) (h1 _)) measurable_const
            measurable_const))))

lemma measurable_next (n₀ m : ℕ) : Measurable (next g π ℓ₀ n₀ m) := by
  unfold next
  exact Measurable.ite (MeasurableSet.const _) measurable_const
    (measurable_play g π ℓ₀ measurable_fst measurable_snd.fst measurable_snd.snd _)

end Measurability

end UnliftBox

/-- The **box made from a batched learner** `ϖ_π` [INC-P019, Definition `def:unlift`], for the
learner `π`, batched on the grid `g`, the rank `ℓ₀` from which the batches are long
(`B_{ℓ+2} ≥ t_{ℓ+2} / 2` for `ℓ ≥ ℓ₀`) and the first phase `n₀`, chosen such that every phase
`n ≥ n₀` has at least `4 m'_{n+1} t_{ℓ(n+1)+1}` rounds. The seeds of the trials have the law of
those of `Lift`; only the chains `(1, 2)` are used. -/
noncomputable def unliftBox (g : Grid 2) (π : Algorithm Unit (Fin 2) ℝ) (ℓ₀ n₀ : ℕ) :
    Algorithm Unit (Fin 2) ℝ :=
  stackLearner (Lift.seedLaw (Fin 2)) (UnliftBox.next g π ℓ₀ n₀)
    (UnliftBox.measurable_next g π ℓ₀ n₀)

end Incognita.BatchedBandits
