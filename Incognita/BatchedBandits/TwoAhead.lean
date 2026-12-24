/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.EmpiricalArms

/-! # The learner TwoAhead

The learner `TwoAhead` of [INC-P014, Definition `def:algo`], as a deterministic LML algorithm on a
grid `g`: an explore-then-commit rule restarted at each batch end. Its inputs are **levels**
`lev t` (how much evidence is needed to stop exploring an arm, at the paper's round `t`) and
**nets** `U ℓ` (the largest forced count at the end of batch `ℓ`).

**Rounds are numbered from `0`** (LML, [INC-P006]): the paper's round `t` is the round `n = t - 1`,
whose policy sees the history `h` of the rounds `0, …, n - 1`. The paper's `N_c(t - 1)` is
`pullCount' n h c`, its `N_c(t_ℓ)` is `HY.count h (t ℓ) c`, and the levels keep the paper's rounds:
the level used at the round `n` is `lev (n + 1)`, and `h_ℓ = lev (t ℓ)`.

## Main definitions

* `TwoAhead.IsInput g lev U`: the conditions of the definition on the levels and the nets.
* `TwoAhead.margin g lev ℓ`: `ω_ℓ = h_ℓ ^ (-1/3)`.
* `TwoAhead.leader`, `TwoAhead.kinfHat`, `TwoAhead.IsRejected`, `TwoAhead.target`: the leader `b_ℓ`,
  the divergences `K̂_ℓ(c)`, the rejected arms and the targets `n_{ℓ,c}(t)`.
* `TwoAhead.next`, `twoAhead`: the arm pulled at a round, and the learner.

## Main statements

* `TwoAhead.next_of_lt`, `TwoAhead.next_of_exists`, `TwoAhead.next_of_forall_not`: the three cases
  of the rule.
* `TwoAhead.kinfHat_pos_of_isRejected`, `TwoAhead.target_of_kinfHat_eq_top`: the remarks that follow
  the definition.
* `TwoAhead.measurable_next`: the arm pulled is a measurable function of the history.
* `isBatched_twoAhead`: the learner is batched on its grid.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal

namespace Incognita.BatchedBandits

variable {K : ℕ}

namespace TwoAhead

/-- The conditions on the inputs of `TwoAhead` [INC-P014, Definition `def:algo`]: the levels
`lev t`, `t ≥ t_1`, are at least `1` and non-decreasing; the nets `U ℓ`, `ℓ ≥ 1`, are positive
integers with `U 1 = 1` and `U (ℓ + 1) ≤ ⌈h_ℓ²⌉`, `h_ℓ = lev (t ℓ)`. The learner is defined without
them; they are hypotheses of its properties. -/
structure IsInput (g : Grid K) (lev : ℕ → ℝ) (U : ℕ → ℕ) : Prop where
  /-- The levels are at least `1`. -/
  one_le_level : ∀ t, g.t 1 ≤ t → 1 ≤ lev t
  /-- The levels are non-decreasing. -/
  level_mono : ∀ s t, g.t 1 ≤ s → s ≤ t → lev s ≤ lev t
  /-- The first net is `1`. -/
  net_one : U 1 = 1
  /-- The nets are positive. -/
  one_le_net : ∀ ℓ, 1 ≤ ℓ → 1 ≤ U ℓ
  /-- `U_{ℓ+1} ≤ ⌈h_ℓ²⌉`. -/
  net_succ_le : ∀ ℓ, 1 ≤ ℓ → U (ℓ + 1) ≤ ⌈lev (g.t ℓ) ^ 2⌉₊

/-- The **margin** `ω_ℓ = h_ℓ ^ (-1/3)`, `h_ℓ = lev (t ℓ)` [INC-P014, Definition `def:algo`]. -/
noncomputable def margin (g : Grid K) (lev : ℕ → ℝ) (ℓ : ℕ) : ℝ := lev (g.t ℓ) ^ (-(1 / 3 : ℝ))

variable {α : Type*} [DecidableEq α] [Nonempty α] {n : ℕ}

/-- The **leader** `b_ℓ` [INC-P014, Definition `def:algo`, (a)]: the arm with the largest empirical
mean at `t_ℓ` among the candidates `{c : N_c(t_ℓ) ≥ U_ℓ}`, or among all the arms if there is no
candidate; the first one, in the order `e`, in case of ties. -/
noncomputable def leader (e : Fin K ≃ α) (g : Grid K) (U : ℕ → ℕ) (ℓ : ℕ) (h : Hist Unit α ℝ n) :
    α :=
  bestSampled e h (g.t ℓ) (U ℓ)

/-- The **estimated divergence** `K̂_ℓ(c) = 𝒦_inf(ν̂_c(t_ℓ), m̂_ℓ)`, `m̂_ℓ` being the empirical mean
of the leader [INC-P014, Definition `def:algo`, (b)]. -/
noncomputable def kinfHat (e : Fin K ≃ α) (g : Grid K) (U : ℕ → ℕ) (ℓ : ℕ) (h : Hist Unit α ℝ n)
    (c : α) : ℝ≥0∞ :=
  empKinf h (g.t ℓ) c (HY.pseudoMean 0 h (g.t ℓ) (leader e g U ℓ h))

/-- The arm `c` is **rejected** at `t_ℓ` [INC-P014, Definition `def:algo`, (b)]: it is not the
leader and `N_c(t_ℓ) K̂_ℓ(c) ≥ h_ℓ`. An arm other than the leader that is not rejected is open. -/
def IsRejected (e : Fin K ≃ α) (g : Grid K) (lev : ℕ → ℝ) (U : ℕ → ℕ) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) (c : α) : Prop :=
  c ≠ leader e g U ℓ h ∧
    ENNReal.ofReal (lev (g.t ℓ)) ≤ (HY.count h (g.t ℓ) c : ℝ≥0∞) * kinfHat e g U ℓ h c

open Classical in
/-- The **target** `n_{ℓ,c}(t)` of an arm `c ≠ b_ℓ` at the paper's round `t` of batch `ℓ + 1`
[INC-P014, Definition `def:algo`, (c)]: `U_{ℓ+1}` if `c` is open, and
`min(U_{ℓ+1}, ⌈(1 + ω_ℓ) lev_t / K̂_ℓ(c)⌉ + 2)` if `c` is rejected. If `K̂_ℓ(c) = +∞` the quotient
is `0`, as in the paper (`target_of_kinfHat_eq_top`). -/
noncomputable def target (e : Fin K ≃ α) (g : Grid K) (lev : ℕ → ℝ) (U : ℕ → ℕ) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) (t : ℕ) (c : α) : ℕ :=
  if IsRejected e g lev U ℓ h c then
    min (U (ℓ + 1)) (⌈(1 + margin g lev ℓ) * lev t / (kinfHat e g U ℓ h c).toReal⌉₊ + 2)
  else U (ℓ + 1)

/-- The arm `c` is **below its target** at the round `n` (the paper's `t = n + 1`), in batch
`ℓ + 1`: `c ≠ b_ℓ` and `N_c(t - 1) < n_{ℓ,c}(t)` [INC-P014, Definition `def:algo`, (d)]. -/
def IsBelowTarget (e : Fin K ≃ α) (g : Grid K) (lev : ℕ → ℝ) (U : ℕ → ℕ) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) (c : α) : Prop :=
  c ≠ leader e g U ℓ h ∧ pullCount' n h c < target e g lev U ℓ h (n + 1) c

open Classical in
/-- The arm pulled by `TwoAhead` on the grid `g` at the round `n` (the paper's `t = n + 1`), from
the history `h` of the rounds `0, …, n - 1` [INC-P014, Definition `def:algo`]:
* batch 1 (`n < t 1`): the arms in turn, in the order `e` (`roundRobinArm e n`);
* batch `ℓ + 1`, `ℓ = g.batchOf n - 1 ≥ 1`: the first arm `c ≠ b_ℓ` below its target if there is
  one, and the leader `b_ℓ` otherwise.
The first arm satisfying a condition is the first maximiser of its indicator. -/
noncomputable def next (e : Fin K ≃ α) (g : Grid K) (lev : ℕ → ℝ) (U : ℕ → ℕ) (n : ℕ)
    (h : Hist Unit α ℝ n) : α :=
  if n < g.t 1 then roundRobinArm e n
  else if ∃ c, IsBelowTarget e g lev U (g.batchOf n - 1) h c then
    firstArgmax e fun c ↦ if IsBelowTarget e g lev U (g.batchOf n - 1) h c then 1 else 0
  else leader e g U (g.batchOf n - 1) h

variable (e : Fin K ≃ α) (g : Grid K) (lev : ℕ → ℝ) (U : ℕ → ℕ)

/-- **Known case** ("a rejected arm has `K̂_ℓ(c) > 0`", the remark after Definition `def:algo`): it
holds because the level is positive. -/
lemma kinfHat_pos_of_isRejected {ℓ : ℕ} {h : Hist Unit α ℝ n} {c : α} (hlev : 0 < lev (g.t ℓ))
    (hc : IsRejected e g lev U ℓ h c) : 0 < kinfHat e g U ℓ h c := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have := hc.2
  rw [h0, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  linarith

/-- **Exclusion**: the leader is never rejected. -/
lemma not_isRejected_leader (ℓ : ℕ) (h : Hist Unit α ℝ n) :
    ¬ IsRejected e g lev U ℓ h (leader e g U ℓ h) := fun hc ↦ hc.1 rfl

/-- **Known case** ("the quotient is then `0`", the remark after Definition `def:algo`): the target
of a rejected arm with `K̂_ℓ(c) = +∞` is `min(U_{ℓ+1}, 2)`. -/
lemma target_of_kinfHat_eq_top {ℓ : ℕ} {h : Hist Unit α ℝ n} {c : α} (t : ℕ)
    (hc : IsRejected e g lev U ℓ h c) (htop : kinfHat e g U ℓ h c = ⊤) :
    target e g lev U ℓ h t c = min (U (ℓ + 1)) 2 := by
  simp [target, hc, htop]

/-- **Known case**: in the first batch the arms are pulled in turn. -/
lemma next_of_lt (hn : n < g.t 1) (h : Hist Unit α ℝ n) :
    next e g lev U n h = roundRobinArm e n := by
  simp [next, hn]

/-- **Known case**: after the first batch, if some arm is below its target, `TwoAhead` pulls the
first one. -/
lemma next_of_exists (hn : g.t 1 ≤ n) (h : Hist Unit α ℝ n)
    (hc : ∃ c, IsBelowTarget e g lev U (g.batchOf n - 1) h c) :
    IsBelowTarget e g lev U (g.batchOf n - 1) h (next e g lev U n h) ∧
      ∀ j < e.symm (next e g lev U n h), ¬ IsBelowTarget e g lev U (g.batchOf n - 1) h (e j) := by
  classical
  have hnext : next e g lev U n h = firstArgmax e fun c ↦
      if IsBelowTarget e g lev U (g.batchOf n - 1) h c then (1 : ℝ) else 0 := by
    simp only [next, not_lt.mpr hn, ite_false, hc, ite_true]
  obtain ⟨h1, h2⟩ := (firstArgmax_eq_iff e _ _).mp hnext.symm
  obtain ⟨c, hc'⟩ := hc
  have hU : IsBelowTarget e g lev U (g.batchOf n - 1) h (next e g lev U n h) := by
    by_contra hne
    have := h1 (e.symm c)
    simp only [Equiv.apply_symm_apply, hc', hne, ite_true, ite_false] at this
    linarith
  refine ⟨hU, fun j hj hne ↦ ?_⟩
  have := h2 j hj
  simp [hU, hne] at this

/-- **Known case**: after the first batch, if no arm is below its target, `TwoAhead` pulls the
leader. -/
lemma next_of_forall_not (hn : g.t 1 ≤ n) (h : Hist Unit α ℝ n)
    (hc : ∀ c, ¬ IsBelowTarget e g lev U (g.batchOf n - 1) h c) :
    next e g lev U n h = leader e g U (g.batchOf n - 1) h := by
  simp [next, not_lt.mpr hn, hc]

/-- The arm pulled at the round `n` of batch `ℓ + 1` reads only the actions and the rewards of the
rounds `< t ℓ`. -/
lemma next_congr {h h' : Hist Unit α ℝ n} (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < g.t (g.batchOf n - 1) → (h i).feedback = (h' i).feedback) :
    next e g lev U n h = next e g lev U n h' := by
  have h1 : leader e g U (g.batchOf n - 1) h = leader e g U (g.batchOf n - 1) h' :=
    bestSampled_congr e ha hy _
  have h2 : kinfHat e g U (g.batchOf n - 1) h = kinfHat e g U (g.batchOf n - 1) h' := by
    funext c
    rw [kinfHat, kinfHat, h1, HY.pseudoMean_congr ha hy le_rfl, empKinf_congr ha hy]
  have h3 : IsRejected e g lev U (g.batchOf n - 1) h =
      IsRejected e g lev U (g.batchOf n - 1) h' := by
    funext c
    rw [IsRejected, IsRejected, h1, h2, HY.count_congr ha]
  have h4 : IsBelowTarget e g lev U (g.batchOf n - 1) h =
      IsBelowTarget e g lev U (g.batchOf n - 1) h' := by
    funext c
    unfold IsBelowTarget target
    rw [h1, h2, h3, HY.pullCount'_congr ha]
  unfold next
  rw [h1, h4]

/-! ### Measurability -/

variable [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

lemma measurable_leader (ℓ : ℕ) : Measurable fun h : Hist Unit α ℝ n ↦ leader e g U ℓ h :=
  measurable_bestSampled e _ _

lemma measurable_kinfHat (ℓ : ℕ) (c : α) :
    Measurable fun h : Hist Unit α ℝ n ↦ kinfHat e g U ℓ h c :=
  measurable_empKinf _ c
    (HY.measurable_comp_arm (fun c ↦ HY.measurable_pseudoMean 0 _ c) (measurable_leader e g U ℓ))

lemma measurableSet_isRejected (ℓ : ℕ) (c : α) :
    MeasurableSet {h : Hist Unit α ℝ n | IsRejected e g lev U ℓ h c} :=
  (measurableSet_eq_fun measurable_const (measurable_leader e g U ℓ)).compl.inter
    (measurableSet_le measurable_const
      ((measurable_from_nat.comp (HY.measurable_count _ c)).mul (measurable_kinfHat e g U ℓ c)))

lemma measurable_target (ℓ t : ℕ) (c : α) :
    Measurable fun h : Hist Unit α ℝ n ↦ target e g lev U ℓ h t c := by
  unfold target
  refine Measurable.ite (measurableSet_isRejected e g lev U ℓ c) ?_ measurable_const
  exact measurable_const.min ((Nat.measurable_ceil.comp
    (measurable_const.div (measurable_kinfHat e g U ℓ c).ennreal_toReal)).add_const 2)

lemma measurableSet_isBelowTarget (ℓ : ℕ) (c : α) :
    MeasurableSet {h : Hist Unit α ℝ n | IsBelowTarget e g lev U ℓ h c} :=
  (measurableSet_eq_fun measurable_const (measurable_leader e g U ℓ)).compl.inter
    (measurableSet_lt (measurable_pullCount' n c) (measurable_target e g lev U ℓ _ c))

/-- The arm pulled by `TwoAhead` is a measurable function of the history. -/
lemma measurable_next (n : ℕ) : Measurable (next e g lev U n) := by
  classical
  unfold next
  refine Measurable.ite (MeasurableSet.const _) measurable_const (Measurable.ite ?_ ?_
    (measurable_leader e g U _))
  · simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun c ↦ measurableSet_isBelowTarget e g lev U _ c
  · exact measurable_firstArgmax e fun c ↦
      Measurable.ite (measurableSet_isBelowTarget e g lev U _ c) measurable_const measurable_const

end TwoAhead

variable {α : Type*} [DecidableEq α] [Nonempty α] [Finite α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- The learner **`TwoAhead`** on the grid `g`, with levels `lev` and nets `U` [INC-P014, Definition
`def:algo`]: the deterministic LML algorithm whose action at the round `n` is
`TwoAhead.next e g lev U n h` for the history `h` of the rounds `0, …, n - 1`. The paper's
conditions on the inputs are `TwoAhead.IsInput g lev U`. -/
noncomputable def twoAhead (e : Fin K ≃ α) (g : Grid K) (lev : ℕ → ℝ) (U : ℕ → ℕ) :
    Algorithm Unit α ℝ :=
  Algorithm.deterministic (fun n x ↦ TwoAhead.next e g lev U n x.1)
    fun n ↦ (TwoAhead.measurable_next e g lev U n).comp measurable_fst

lemma twoAhead_policy (e : Fin K ≃ α) (g : Grid K) (lev : ℕ → ℝ) (U : ℕ → ℕ) (n : ℕ)
    (x : Hist Unit α ℝ n × Unit) :
    (twoAhead e g lev U).policy n x = Measure.dirac (TwoAhead.next e g lev U n x.1) := by
  simp [twoAhead, Kernel.deterministic_apply]

/-- **Witness**: `TwoAhead` is batched on its grid [INC-P014, Lemma `lem:member`, first step of the
proof]. -/
lemma isBatched_twoAhead (e : Fin K ≃ α) (g : Grid K) (lev : ℕ → ℝ) (U : ℕ → ℕ) :
    IsBatched (twoAhead e g lev U) g := by
  intro n h h' ha hy
  rw [twoAhead_policy, twoAhead_policy, TwoAhead.next_congr e g lev U ha hy]

end Incognita.BatchedBandits
