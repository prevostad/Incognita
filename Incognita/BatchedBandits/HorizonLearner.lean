/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Prepare

/-! # The learner that sees the grid up to a power of the round

The learner `Prepare_{Y,Z}` of [INC-P014, Definition `def:horizonlearner`]: the rules of `Prepare`
(`Incognita.BatchedBandits.Prepare`) on the ends `r_k` of `g` that are followed by a long batch
(`Grid.longEnd`), with a planned logarithm that uses only the ends that the learner is sure to see.

The paper's `r_k = +∞` (there are fewer than `k` such ends) is `g.longEnd k = 0` in Lean. At the
round `n` (the paper's `t = n + 1`), the index `k` with `r_k < t ≤ r_{k+1}` is `g.longIndex n`, the
number of the `r_j` that are at most `n`.

## Main definitions

* `Grid.LongEndLE g k x`: `r_k ≤ x`, false if `r_k = +∞`.
* `Grid.sightBound`, `Grid.horizonTerm`, `Grid.horizonPlan`, `Grid.horizonSpeed`: the numbers `T_k`,
  `ψ°_k`, `ψ_k` and `γ_k`.
* `Grid.longIndex g n`: the index `k` of the round `n`.
* `horizonInput`, `horizonNext`, `prepareHorizon`: the inputs, the arm pulled, and the learner.

## Main statements

* `Grid.longIndex_spec`: `r_k < t ≤ r_{k+1}`.
* `Grid.isPlan_horizon`: `(ψ, γ)` satisfies the conditions of a plan.
* `isBatched_prepareHorizon`: the learner is batched on `g`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

namespace Incognita.BatchedBandits

variable {K : ℕ}

namespace Grid

variable (g : Grid K)

/-- `r_k ≤ x`, for the end `r_k` of [INC-P014, Definition `def:groups`]; it is false if there are
fewer than `k` such ends (`r_k = +∞`, `g.longEnd k = 0`). -/
def LongEndLE (k : ℕ) (x : ℝ) : Prop := g.longEnd k ≠ 0 ∧ (g.longEnd k : ℝ) ≤ x

/-- The bound `T_k = ½ (r_k / 2)^Y` [INC-P014, Definition `def:horizonlearner`]. -/
noncomputable def sightBound (Y : ℝ) (k : ℕ) : ℝ := 1 / 2 * ((g.longEnd k : ℝ) / 2) ^ Y

open Classical in
/-- The number `ψ°_k` [INC-P014, Definition `def:horizonlearner`]: `log r_{k+2}` if `r_{k+2} ≤ T_k`,
`Z log r_{k+1}` if `r_{k+1} ≤ T_k < r_{k+2}`, and `Z² log r_k` if `T_k < r_{k+1}`. -/
noncomputable def horizonTerm (Y Z : ℝ) (k : ℕ) : ℝ :=
  if g.LongEndLE (k + 2) (g.sightBound Y k) then Real.log (g.longEnd (k + 2))
  else if g.LongEndLE (k + 1) (g.sightBound Y k) then Z * Real.log (g.longEnd (k + 1))
  else Z ^ 2 * Real.log (g.longEnd k)

/-- The planned logarithm `ψ_k = max_{1 ≤ i ≤ k} ψ°_i` [INC-P014, Definition `def:horizonlearner`].
The initial value `0` of the maximum changes nothing, since `ψ°_i ≥ 0` for `Z ≥ 0`
(`horizonTerm_nonneg`). -/
noncomputable def horizonPlan (Y Z : ℝ) (k : ℕ) : ℝ :=
  (Finset.Icc 1 k).fold max 0 (g.horizonTerm Y Z)

/-- The speed `γ_k = 1 + log r_{max(k-2,1)}` [INC-P014, Definition `def:horizonlearner`]. -/
noncomputable def horizonSpeed (k : ℕ) : ℝ := 1 + Real.log (g.longEnd (max (k - 2) 1))

open Classical in
/-- The index `k` of the round `n`: the number of the ends `r_j ≤ n`. An end `t_ℓ` is at most `n` if
and only if `ℓ < g.batchOf n`. -/
noncomputable def longIndex (n : ℕ) : ℕ := Nat.count g.IsLongEnd (g.batchOf n)

lemma longRank_lt_batchOf {n k : ℕ} (hk : 1 ≤ k) (h : k ≤ g.longIndex n) :
    g.longRank k < g.batchOf n := by
  classical
  refine Nat.nth_lt_of_lt_count ?_
  have : g.longIndex n = Nat.count g.IsLongEnd (g.batchOf n) := by unfold longIndex; congr
  omega

/-- **Known case** (`r_k < t ≤ r_{k+1}` for the paper's round `t = n + 1`): for the index `k ≥ 1` of
the round `n`, `r_k ≤ n`, and `n < r_{k+1}` if `r_{k+1}` exists. -/
lemma longIndex_spec {n : ℕ} (hk : 1 ≤ g.longIndex n) :
    g.longEnd (g.longIndex n) ≤ n ∧
      (g.longEnd (g.longIndex n + 1) ≠ 0 → n < g.longEnd (g.longIndex n + 1)) := by
  classical
  refine ⟨(g.strictMono.monotone (Nat.le_sub_one_of_lt (g.longRank_lt_batchOf hk le_rfl))).trans
    (g.t_batchOf_sub_one_le n), fun h ↦ (g.lt_t_batchOf n).trans_le (g.strictMono.monotone ?_)⟩
  have hk' : g.longIndex n = Nat.count g.IsLongEnd (g.batchOf n) := by unfold longIndex; congr
  have h0 : Nat.nth g.IsLongEnd (g.longIndex n) ≠ 0 := fun h0 ↦ h (by simp [longEnd, longRank, h0])
  by_contra hlt
  rw [not_le, longRank, Nat.add_sub_cancel] at hlt
  have h1 := Nat.count_strict_mono (Nat.nth_mem_of_ne_zero h0) hlt
  rw [Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero h0)] at h1
  omega

lemma horizonTerm_nonneg {Z : ℝ} (hZ : 0 ≤ Z) (Y : ℝ) (k : ℕ) : 0 ≤ g.horizonTerm Y Z k := by
  have h (j : ℕ) : 0 ≤ Real.log (g.longEnd j) := Real.log_natCast_nonneg _
  unfold horizonTerm
  split_ifs
  exacts [h _, mul_nonneg hZ (h _), mul_nonneg (sq_nonneg Z) (h _)]

/-- **Known case**: `ψ°_i ≤ ψ_k` for `1 ≤ i ≤ k`. -/
lemma horizonTerm_le_horizonPlan (Y Z : ℝ) {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    g.horizonTerm Y Z i ≤ g.horizonPlan Y Z k :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_Icc.mpr ⟨hi, hik⟩, le_rfl⟩)

/-- **Known case**: the maximum `ψ_k`, `k ≥ 1`, is one of the `ψ°_i`. -/
lemma exists_horizonPlan_eq {Z : ℝ} (hZ : 0 ≤ Z) (Y : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ i, 1 ≤ i ∧ i ≤ k ∧ g.horizonPlan Y Z k = g.horizonTerm Y Z i := by
  rcases (Finset.le_fold_max (s := Finset.Icc 1 k) (b := (0 : ℝ)) (f := g.horizonTerm Y Z)
    (g.horizonPlan Y Z k)).mp le_rfl with h | ⟨i, hi, h⟩
  · have h1 := g.horizonTerm_le_horizonPlan Y Z le_rfl hk
    exact ⟨1, le_rfl, hk, le_antisymm (h.trans (g.horizonTerm_nonneg hZ Y 1)) h1⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    exact ⟨i, h1, h2, le_antisymm h (g.horizonTerm_le_horizonPlan Y Z h1 h2)⟩

/-- **Witness** ("the sequences are non-decreasing, `ψ_k > 0` and `γ_k ≥ 1`"): when there are
infinitely many ends `r_k`, `(ψ, γ)` satisfies the conditions of a plan. -/
lemma isPlan_horizon (hg : {ℓ | g.IsLongEnd ℓ}.Infinite) {Z : ℝ} (hZ : 0 < Z) (Y : ℝ) :
    IsPlan (g.horizonPlan Y Z) g.horizonSpeed := by
  have hmono : Monotone g.longEnd := fun i j h ↦
    g.strictMono.monotone (Nat.nth_monotone hg (Nat.sub_le_sub_right h 1))
  have hpos (j : ℕ) : 0 < Real.log (g.longEnd j) := g.logEnd_pos (g.isLongEnd_longRank hg j).1
  refine ⟨fun i _ j _ h ↦ ?_, fun i _ j _ h ↦ ?_, fun k hk ↦ ?_, fun k _ ↦
    le_add_of_nonneg_right (hpos _).le⟩
  · exact (Finset.fold_max_le _).mpr ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun l hl ↦
      g.horizonTerm_le_horizonPlan Y Z (Finset.mem_Icc.mp hl).1 ((Finset.mem_Icc.mp hl).2.trans h)⟩
  · have h1 : (g.longEnd (max (i - 2) 1) : ℝ) ≤ g.longEnd (max (j - 2) 1) := by
      exact_mod_cast hmono (max_le_max_right 1 (Nat.sub_le_sub_right h 2))
    have h2 : (0 : ℝ) < g.longEnd (max (i - 2) 1) := g.t_pos (g.isLongEnd_longRank hg _).1
    exact add_le_add_right (Real.log_le_log h2 h1) 1
  · refine lt_of_lt_of_le ?_ (g.horizonTerm_le_horizonPlan Y Z le_rfl hk)
    unfold horizonTerm
    split_ifs
    exacts [hpos _, mul_pos hZ (hpos _), mul_pos (by positivity) (hpos _)]

end Grid

variable {α : Type*} [DecidableEq α] [Nonempty α]

/-- The inputs of the rules (a)-(d) for the learner of [INC-P014, Definition `def:horizonlearner`]:
the ends `r_k`, the plan `(ψ, γ)`, and no end treated as hurried. The starting rank has then no
effect; it is `1`. -/
noncomputable def horizonInput (g : Grid K) (Y Z : ℝ) : Prepare.Input :=
  ⟨g.longEnd, g.horizonPlan Y Z, g.horizonSpeed, ∅, 1⟩

/-- **Known case**: no end is treated as hurried, so the played arm is the reference. -/
lemma played_horizonInput (e : Fin K ≃ α) (g : Grid K) (Y Z : ℝ) (k : ℕ) {n : ℕ}
    (h : Hist Unit α ℝ n) :
    (horizonInput g Y Z).played e k h = (horizonInput g Y Z).reference e k h := by
  simp [Prepare.Input.played, horizonInput]

/-- The learner uses the rule (d) at the round `n` of index `k` (the paper's `t = n + 1`) [INC-P014,
Definition `def:horizonlearner`]: `r_{k+1} ≤ ½ t^Y`, and `t` is not in the first half of the batch,
`t > r_{k+1} - ½ (r_{k+1} - r_k)`. It is false if `r_{k+1} = +∞`. -/
def Grid.UsesRequests (g : Grid K) (Y : ℝ) (n : ℕ) : Prop :=
  g.LongEndLE (g.longIndex n + 1) (1 / 2 * ((n + 1 : ℕ) : ℝ) ^ Y) ∧
    (g.longEnd (g.longIndex n + 1) : ℝ) -
      1 / 2 * ((g.longEnd (g.longIndex n + 1) : ℝ) - g.longEnd (g.longIndex n)) < (n + 1 : ℕ)

/-- **Known case** ("when the learner uses the rule (d), `t ≥ r_{k+1} / 2`", proof of [INC-P014,
Lemma `lem:sees`]). -/
lemma Grid.UsesRequests.longEnd_lt {g : Grid K} {Y : ℝ} {n : ℕ} (h : g.UsesRequests Y n) :
    (g.longEnd (g.longIndex n + 1) : ℝ) < 2 * (n + 1 : ℕ) := by
  have h1 := h.2
  have h2 : (0 : ℝ) ≤ g.longEnd (g.longIndex n) := Nat.cast_nonneg _
  linarith

/-- **Exclusion** ("if `r_{k+1} = +∞`, only the played arm is used after `r_k`"). -/
lemma Grid.not_usesRequests {g : Grid K} {n : ℕ} (h : g.longEnd (g.longIndex n + 1) = 0) (Y : ℝ) :
    ¬ g.UsesRequests Y n := fun h' ↦ h'.1.1 h

open Classical in
/-- The arm pulled at the round `n` by the learner of [INC-P014, Definition `def:horizonlearner`],
`k = g.longIndex n` being the index of the round:
* the arms in turn if `k = 0` (up to `r_1`, or forever if there is no `r_1`);
* the arm of the rule (d) on the ends `r_k` if `Grid.UsesRequests g Y n`;
* the played arm `d_k` otherwise. -/
noncomputable def horizonNext (e : Fin K ≃ α) (g : Grid K) (Y Z : ℝ) (n : ℕ)
    (h : Hist Unit α ℝ n) : α :=
  if g.longIndex n = 0 then roundRobinArm e n
  else if g.UsesRequests Y n then (horizonInput g Y Z).arm e (g.longIndex n) h
  else (horizonInput g Y Z).played e (g.longIndex n) h

/-- The arm pulled at the round `n` reads only the actions and the rewards of the batches of `g`
before the batch of `n`. -/
lemma horizonNext_congr (e : Fin K ≃ α) (g : Grid K) (Y Z : ℝ) {n : ℕ} {h h' : Hist Unit α ℝ n}
    (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < g.t (g.batchOf n - 1) → (h i).feedback = (h' i).feedback) :
    horizonNext e g Y Z n h = horizonNext e g Y Z n h' := by
  unfold horizonNext
  split_ifs with h0 h1
  · rfl
  all_goals
    have hy' (i : Fin n) (hi : (i : ℕ) < (horizonInput g Y Z).t (g.longIndex n)) :
        (h i).feedback = (h' i).feedback :=
      hy i (hi.trans_le (g.strictMono.monotone (Nat.le_sub_one_of_lt
        (g.longRank_lt_batchOf (Nat.one_le_iff_ne_zero.mpr h0) le_rfl))))
  · exact (horizonInput g Y Z).arm_congr e ha hy'
  · exact (horizonInput g Y Z).played_congr e ha hy'

variable [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

lemma measurable_horizonNext (e : Fin K ≃ α) (g : Grid K) (Y Z : ℝ) (n : ℕ) :
    Measurable (horizonNext e g Y Z n) :=
  Measurable.ite (MeasurableSet.const _) measurable_const (Measurable.ite (MeasurableSet.const _)
    ((horizonInput g Y Z).measurable_arm e _) ((horizonInput g Y Z).measurable_played e _))

/-- The learner **`Prepare_{Y,Z}`** on the grid `g` [INC-P014, Definition `def:horizonlearner`]: the
deterministic LML algorithm whose action at the round `n` is `horizonNext e g Y Z n h`. The learner
for imposed grids is the family `g ↦ prepareHorizon e Y Z g`; the paper takes `Y > 1` and
`Z > 1`. -/
noncomputable def prepareHorizon (e : Fin K ≃ α) (Y Z : ℝ) (g : Grid K) : Algorithm Unit α ℝ :=
  Algorithm.deterministic (fun n x ↦ horizonNext e g Y Z n x.1)
    fun n ↦ (measurable_horizonNext e g Y Z n).comp measurable_fst

/-- **Witness** ("the learner is defined on every grid"): the learner is batched on `g`, for every
grid `g`. -/
lemma isBatched_prepareHorizon (e : Fin K ≃ α) (Y Z : ℝ) (g : Grid K) :
    IsBatched (prepareHorizon e Y Z g) g := by
  intro n h h' ha hy
  simp [prepareHorizon, Kernel.deterministic_apply, horizonNext_congr e g Y Z ha hy]

end Incognita.BatchedBandits
