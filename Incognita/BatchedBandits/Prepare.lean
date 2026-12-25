/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LastRounds
public import Incognita.BatchedBandits.Plan
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # The learner Prepare

The learner `Prepare` of [INC-P014, Definition `def:prepare`], as a deterministic LML algorithm on a
grid `g`. At each batch end it rejects arms against a reference arm, and it asks for the pulls that
the next end needs; these pulls are made in the last rounds of the batch.

The rules (a)-(d) are stated for an input `P : Prepare.Input`: a sequence of ends, a plan, a set of
ranks treated as hurried and a starting rank. The learner `Prepare` on `g` uses the ends of `g` and
its hurried ends (`Prepare.gridInput`); the learner of [INC-P014, Definition `def:horizonlearner`]
uses the same rules with other ends and no hurried rank.

**Rounds are numbered from `0`**: the paper's round `t` is the round `n = t - 1`, whose policy sees
the history `h` of the rounds `0, …, n - 1`; batch `ℓ + 1` is the set of rounds
`t ℓ ≤ n < t (ℓ + 1)`, and `t (ℓ + 1) - n` rounds of it remain at the round `n`, this one included.

## Main definitions

* `Prepare.Input`, `Prepare.gridInput`: the inputs of the rules, and those of `Prepare` on a grid.
* `Prepare.Input.net`, `Prepare.Input.hurriedNet`: the nets `V_ℓ` and `V⁻_ℓ`.
* `Prepare.Input.reference`, `Prepare.Input.played`: the reference and the played arm, (a).
* `Prepare.Input.kinfHat`, `Prepare.Input.IsRejected`: the rejection, (b).
* `Prepare.Input.request`, `Prepare.Input.missing`: the requests, (c), and the pulls they ask for.
* `Prepare.Input.arm`: the arm pulled at a round, (d).
* `Prepare.Input.Follows`: a trajectory follows the rules from the starting rank.
* `Prepare.next`, `prepare`: the arm pulled by `Prepare`, and the learner.

## Main statements

* `Prepare.Input.sum_missing_le`: the pulls asked for fit in the batch.
* `Prepare.Input.arm_of_isTurn`, `Prepare.Input.arm_of_lt`: the last rounds, and the rounds before.
* `isBatched_prepare`, `ae_follows_prepare`: `Prepare` is batched on its grid, and it follows the
  rules from rank `1` almost surely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal

namespace Incognita.BatchedBandits

variable {K : ℕ}

namespace Prepare

/-- The **inputs of the rules** (a)-(d) of [INC-P014, Definition `def:prepare`]. The paper's
conditions on them (`t` is the sequence of the ends of a grid, `IsPlan ψ γ`, `k₀ ≥ 1`) are
hypotheses of the statements. -/
structure Input where
  /-- The batch ends `t_ℓ`. -/
  t : ℕ → ℕ
  /-- The planned logarithms `ψ_ℓ`. -/
  ψ : ℕ → ℝ
  /-- The speeds `γ_ℓ`. -/
  γ : ℕ → ℝ
  /-- The ranks of the ends treated as hurried. -/
  hurried : Set ℕ
  /-- The starting rank. -/
  k₀ : ℕ

/-- The inputs on the grid `g` with the plan `(ψ, γ)` and the starting rank `k₀`: the ends of `g`,
and its hurried ends (`Grid.IsHurried`). -/
def gridInput (g : Grid K) (ψ γ : ℕ → ℝ) (k₀ : ℕ) : Input :=
  ⟨g.t, ψ, γ, {ℓ | g.IsHurried ψ ℓ}, k₀⟩

namespace Input

variable (P : Input)

/-- The **net** `V_ℓ` for `K` arms [INC-P014, Definition `def:prepare`]: `V_1 = 1` and
`V_ℓ = max(1, min(⌈γ_ℓ ψ_ℓ⌉, ⌊B_ℓ / (2K)⌋))` for `ℓ ≥ 2`. At `ℓ = 0`, which the paper does not use,
it is `1`. -/
noncomputable def net (K ℓ : ℕ) : ℕ :=
  if ℓ ≤ 1 then 1 else max 1 (min ⌈P.γ ℓ * P.ψ ℓ⌉₊ ((P.t ℓ - P.t (ℓ - 1)) / (2 * K)))

/-- The **small net** `V⁻_ℓ` for `K` arms [INC-P014, Definition `def:prepare`]: `V⁻_1 = 1` and
`V⁻_ℓ = min(V_ℓ, ⌈γ_ℓ log t_{ℓ+1}⌉)` for `ℓ ≥ 2`. -/
noncomputable def hurriedNet (K ℓ : ℕ) : ℕ :=
  if ℓ ≤ 1 then 1 else min (P.net K ℓ) ⌈P.γ ℓ * Real.log (P.t (ℓ + 1))⌉₊

lemma one_le_net (K ℓ : ℕ) : 1 ≤ P.net K ℓ := by
  unfold net
  split_ifs
  exacts [le_rfl, le_max_left _ _]

/-- **Known case**: `V⁻_ℓ ≤ V_ℓ`. -/
lemma hurriedNet_le_net (K ℓ : ℕ) : P.hurriedNet K ℓ ≤ P.net K ℓ := by
  unfold hurriedNet
  split_ifs
  exacts [P.one_le_net K ℓ, min_le_left _ _]

/-- **Known case**: a net larger than `1` is at most the length of the batch divided by `2K`. -/
lemma mul_net_le {ℓ : ℕ} (h : 2 ≤ P.net K ℓ) : 2 * K * P.net K ℓ ≤ P.t ℓ - P.t (ℓ - 1) := by
  have h1 : P.net K ℓ ≤ (P.t ℓ - P.t (ℓ - 1)) / (2 * K) := by
    unfold net at h ⊢
    split_ifs at h ⊢ <;> omega
  exact (Nat.mul_le_mul_left _ h1).trans (Nat.mul_div_le _ _)

/-- **Relation to an existing notion**: `V_ℓ` is the net of the learners `TwoAhead` with informed
nets (`Grid.informedNet`), with `γ_ℓ ψ_ℓ` in the place of the square of the level at `t_{ℓ-1}`. -/
lemma net_eq_informedNet (g : Grid K) {ψ γ lev : ℕ → ℝ} {k₀ ℓ : ℕ}
    (h : γ ℓ * ψ ℓ = lev (g.t (ℓ - 1)) ^ 2) :
    (gridInput g ψ γ k₀).net K ℓ = g.informedNet lev ℓ := by
  simp [net, gridInput, Grid.informedNet, h]

variable {α : Type*} [DecidableEq α] [Nonempty α] {n : ℕ}

/-- The **reference** `d°_ℓ` [INC-P014, Definition `def:prepare`, (a)]: the arm with the largest
empirical mean at `t_ℓ` among the arms with `N_c(t_ℓ) ≥ V_ℓ`, or among all the arms if there is
none; the first one, in the order `e`, in case of ties. -/
noncomputable def reference (e : Fin K ≃ α) (ℓ : ℕ) (h : Hist Unit α ℝ n) : α :=
  bestSampled e h (P.t ℓ) (P.net K ℓ)

open Classical in
/-- The **played arm** `d_ℓ` [INC-P014, Definition `def:prepare`, (a)]: the reference if `ℓ = k₀` or
if `t_{ℓ-1}` is not hurried, and otherwise the arm with the largest empirical mean at `t_ℓ` among
all the arms, the first one in case of ties. -/
noncomputable def played (e : Fin K ≃ α) (ℓ : ℕ) (h : Hist Unit α ℝ n) : α :=
  if ℓ = P.k₀ ∨ ℓ - 1 ∉ P.hurried then P.reference e ℓ h
  else firstArgmax e (HY.pseudoMean 0 h (P.t ℓ))

/-- The **estimated divergence** `q̂_ℓ(c)` [INC-P014, Definition `def:prepare`, (b)]: `𝒦_inf` of the
empirical law of `c` at `t_ℓ`, at the empirical mean of the reference. -/
noncomputable def kinfHat (e : Fin K ≃ α) (ℓ : ℕ) (h : Hist Unit α ℝ n) (c : α) : ℝ≥0∞ :=
  empKinf h (P.t ℓ) c (HY.pseudoMean 0 h (P.t ℓ) (P.reference e ℓ h))

/-- The arm `c` is **rejected** at `t_ℓ` [INC-P014, Definition `def:prepare`, (b)]: it is not the
reference and `N_c(t_ℓ) q̂_ℓ(c) ≥ ψ_ℓ`. The other arms are open. The played arm can be rejected,
when it is not the reference. -/
def IsRejected (e : Fin K ≃ α) (ℓ : ℕ) (h : Hist Unit α ℝ n) (c : α) : Prop :=
  c ≠ P.reference e ℓ h ∧
    ENNReal.ofReal (P.ψ ℓ) ≤ (HY.count h (P.t ℓ) c : ℝ≥0∞) * P.kinfHat e ℓ h c

open Classical in
/-- The **request** `ζ_ℓ(c)` of an arm `c ≠ d_ℓ` [INC-P014, Definition `def:prepare`, (c)]:
* `V_{ℓ+1}` if `c` is open;
* `min(V_{ℓ+1}, ⌈(1 + ψ_ℓ^(-1/3)) ψ_{ℓ+1} / q̂_ℓ(c)⌉)` if `c` is rejected and `t_ℓ` is not hurried;
* the maximum of this number and of `V⁻_{ℓ+1}` if `c` is rejected and `t_ℓ` is hurried.
A quotient by `+∞` is `0`, as in the paper. The formula has a value for `d_ℓ` too, which is not
used. -/
noncomputable def request (e : Fin K ≃ α) (ℓ : ℕ) (h : Hist Unit α ℝ n) (c : α) : ℕ :=
  if P.IsRejected e ℓ h c then
    max (min (P.net K (ℓ + 1))
        ⌈(1 + P.ψ ℓ ^ (-(1 / 3 : ℝ))) * P.ψ (ℓ + 1) / (P.kinfHat e ℓ h c).toReal⌉₊)
      (if ℓ ∈ P.hurried then P.hurriedNet K (ℓ + 1) else 0)
  else P.net K (ℓ + 1)

open Classical in
/-- The number of pulls of the arm `c` in the last rounds of batch `ℓ + 1` [INC-P014, Definition
`def:prepare`, (d)]: `max(ζ_ℓ(c) - N_c(t_ℓ), 0)` for `c ≠ d_ℓ` (a subtraction of natural numbers),
and `0` for the played arm. -/
noncomputable def missing (e : Fin K ≃ α) (ℓ : ℕ) (h : Hist Unit α ℝ n) (c : α) : ℕ :=
  if c = P.played e ℓ h then 0 else P.request e ℓ h c - HY.count h (P.t ℓ) c

/-- It is the turn of the arm `c` at the round `n` of batch `ℓ + 1`: in the last rounds of the
batch, the arms are pulled one after the other, by decreasing empirical mean at `t_ℓ`, `c` being
pulled `missing c` times (`LastRounds.IsTurn`). -/
def IsTurn (e : Fin K ≃ α) (ℓ : ℕ) (h : Hist Unit α ℝ n) (c : α) : Prop :=
  LastRounds.IsTurn e (HY.pseudoMean 0 h (P.t ℓ)) (P.missing e ℓ h) (P.t (ℓ + 1) - n) c

open Classical in
/-- The **arm pulled** at the round `n` of batch `ℓ + 1` by the rules (a)-(d) [INC-P014, Definition
`def:prepare`]: the arm whose turn it is, if there is one, and the played arm otherwise. At most one
arm has its turn (`LastRounds.IsTurn.unique`); it is written as the first maximiser of an
indicator. -/
noncomputable def arm (e : Fin K ≃ α) (ℓ : ℕ) (h : Hist Unit α ℝ n) : α :=
  if ∃ c, P.IsTurn e ℓ h c then firstArgmax e fun c ↦ if P.IsTurn e ℓ h c then 1 else 0
  else P.played e ℓ h

/-- The trajectory `ω` **follows the rules from the starting rank** `k₀` [INC-P014, Definition
`def:prepare`]: every arm has at least one pull at `t_{k₀}`, and for every `ℓ ≥ k₀` the arms of
batch `ℓ + 1` are those of the rules (a)-(d). A learner follows `Prepare` from rank `k₀` if its
trajectories do so almost surely, with the input `Prepare.gridInput g ψ γ k₀`. -/
def Follows (e : Fin K ≃ α) (ω : ℕ → Round Unit α ℝ) : Prop :=
  (∀ c, 1 ≤ pullCount IT.action c (P.t P.k₀) ω) ∧
    ∀ ℓ, P.k₀ ≤ ℓ → ∀ n, P.t ℓ ≤ n → n < P.t (ℓ + 1) → IT.action n ω = P.arm e ℓ (IT.hist n ω)

variable (e : Fin K ≃ α) {ℓ : ℕ} {h : Hist Unit α ℝ n} {c : α}

/-- **Known case** ("a rejected arm has `q̂_ℓ(c) > 0`", the remark after Definition
`def:prepare`). -/
lemma kinfHat_pos_of_isRejected (hψ : 0 < P.ψ ℓ) (hc : P.IsRejected e ℓ h c) :
    0 < P.kinfHat e ℓ h c := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have := hc.2
  rw [h0, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  linarith

/-- **Exclusion** ("the other arms, among them the reference, are open"). -/
lemma not_isRejected_reference : ¬ P.IsRejected e ℓ h (P.reference e ℓ h) := fun hc ↦ hc.1 rfl

/-- **Known case**: at the starting rank, the played arm is the reference. -/
lemma played_start : P.played e P.k₀ h = P.reference e P.k₀ h := by simp [played]

/-- **Known case** ("a quotient by `+∞` is `0`"): when `t_ℓ` is not hurried, a rejected arm with
`q̂_ℓ(c) = +∞` requests nothing. -/
lemma request_of_kinfHat_eq_top (hc : P.IsRejected e ℓ h c) (htop : P.kinfHat e ℓ h c = ⊤)
    (hℓ : ℓ ∉ P.hurried) : P.request e ℓ h c = 0 := by
  simp [request, hc, htop, hℓ]

/-- **Known case**: every request is at most `V_{ℓ+1}`. -/
lemma request_le_net : P.request e ℓ h c ≤ P.net K (ℓ + 1) := by
  have := P.hurriedNet_le_net K (ℓ + 1)
  unfold request
  split_ifs <;> omega

/-- **Known case** ("all the requests are met", proof of [INC-P014, Lemma `lem:prep-service`]): when
every arm has a pull at `t_ℓ`, the pulls of the last rounds take at most half of batch `ℓ + 1`. So
(d) can always be followed, and the played arm is pulled first. -/
lemma sum_missing_le (hh : ∀ c, 1 ≤ HY.count h (P.t ℓ) c) :
    2 * ∑ i, P.missing e ℓ h (e i) ≤ P.t (ℓ + 1) - P.t ℓ := by
  have h1 (c : α) : P.missing e ℓ h c ≤ P.net K (ℓ + 1) - 1 := by
    have := hh c
    have := P.request_le_net e (ℓ := ℓ) (h := h) (c := c)
    unfold missing
    split_ifs <;> omega
  have h2 : ∑ i, P.missing e ℓ h (e i) ≤ K * (P.net K (ℓ + 1) - 1) := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ P.missing e ℓ h (e i)) _
      fun i _ ↦ h1 (e i)
  rcases Nat.lt_or_ge (P.net K (ℓ + 1)) 2 with h3 | h3
  · have : P.net K (ℓ + 1) - 1 = 0 := by omega
    rw [this, mul_zero] at h2
    omega
  · have h4 := P.mul_net_le h3
    rw [Nat.add_sub_cancel] at h4
    have h5 : K * (P.net K (ℓ + 1) - 1) ≤ K * P.net K (ℓ + 1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    rw [mul_assoc] at h4
    omega

/-- **Exclusion**: the played arm has no turn in the last rounds. -/
lemma not_isTurn_played : ¬ P.IsTurn e ℓ h (P.played e ℓ h) := by
  rintro ⟨h1, h2⟩
  simp only [missing, ite_true, add_zero] at h1 h2
  omega

/-- **Known case**: the arm whose turn it is is pulled. -/
lemma arm_of_isTurn (hc : P.IsTurn e ℓ h c) : P.arm e ℓ h = c := by
  classical
  rw [arm, ite_eq_left ⟨c, hc⟩]
  refine firstArgmax_eq_of_lt e fun b hb ↦ ?_
  have : ¬ P.IsTurn e ℓ h b := fun hb' ↦ hb (hb'.unique hc)
  simp [hc, this]

/-- **Known case** ("the played arm is pulled first"): while more rounds remain than the pulls asked
for, the played arm is pulled. -/
lemma arm_of_lt (hn : ∑ i, P.missing e ℓ h (e i) < P.t (ℓ + 1) - n) :
    P.arm e ℓ h = P.played e ℓ h := by
  have : ¬ ∃ c, P.IsTurn e ℓ h c := fun hc ↦
    absurd (LastRounds.exists_isTurn_iff.mp hc).2 (not_le.mpr hn)
  simp [arm, this]

/-- The played arm at `t_ℓ` reads only the actions and the rewards of the rounds `< t ℓ`. -/
lemma played_congr {h h' : Hist Unit α ℝ n} (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < P.t ℓ → (h i).feedback = (h' i).feedback) :
    P.played e ℓ h = P.played e ℓ h' := by
  have h1 : HY.pseudoMean 0 h (P.t ℓ) = HY.pseudoMean 0 h' (P.t ℓ) :=
    funext fun c ↦ HY.pseudoMean_congr ha hy le_rfl 0 c
  rw [played, played, reference, reference, bestSampled_congr e ha hy, h1]

/-- The arm pulled in batch `ℓ + 1` reads only the actions and the rewards of the rounds
`< t ℓ`. -/
lemma arm_congr {h h' : Hist Unit α ℝ n} (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < P.t ℓ → (h i).feedback = (h' i).feedback) :
    P.arm e ℓ h = P.arm e ℓ h' := by
  have h0 := P.played_congr e ha hy
  have h1 : HY.pseudoMean 0 h (P.t ℓ) = HY.pseudoMean 0 h' (P.t ℓ) :=
    funext fun c ↦ HY.pseudoMean_congr ha hy le_rfl 0 c
  have h2 : P.reference e ℓ h = P.reference e ℓ h' := bestSampled_congr e ha hy _
  have h3 : P.kinfHat e ℓ h = P.kinfHat e ℓ h' := by
    funext c
    rw [kinfHat, kinfHat, h1, h2, empKinf_congr ha hy]
  have h4 : P.missing e ℓ h = P.missing e ℓ h' := by
    funext c
    unfold missing request IsRejected
    rw [h0, h2, h3, HY.count_congr ha]
  have h5 : P.IsTurn e ℓ h = P.IsTurn e ℓ h' := by
    funext c
    rw [IsTurn, IsTurn, h1, h4]
  rw [arm, arm, h0, h5]

/-! ### Measurability -/

variable [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] (ℓ)

lemma measurable_reference : Measurable fun h : Hist Unit α ℝ n ↦ P.reference e ℓ h :=
  measurable_bestSampled e _ _

lemma measurable_played : Measurable fun h : Hist Unit α ℝ n ↦ P.played e ℓ h :=
  Measurable.ite (MeasurableSet.const _) (P.measurable_reference e ℓ)
    (measurable_firstArgmax e fun c ↦ HY.measurable_pseudoMean 0 _ c)

lemma measurable_kinfHat (c : α) : Measurable fun h : Hist Unit α ℝ n ↦ P.kinfHat e ℓ h c :=
  measurable_empKinf _ c (HY.measurable_comp_arm (fun c ↦ HY.measurable_pseudoMean 0 _ c)
    (P.measurable_reference e ℓ))

lemma measurableSet_isRejected (c : α) :
    MeasurableSet {h : Hist Unit α ℝ n | P.IsRejected e ℓ h c} :=
  (measurableSet_eq_fun measurable_const (P.measurable_reference e ℓ)).compl.inter
    (measurableSet_le measurable_const
      ((measurable_from_nat.comp (HY.measurable_count _ c)).mul (P.measurable_kinfHat e ℓ c)))

lemma measurable_missing (c : α) : Measurable fun h : Hist Unit α ℝ n ↦ P.missing e ℓ h c := by
  refine Measurable.ite (measurableSet_eq_fun measurable_const (P.measurable_played e ℓ))
    measurable_const (Measurable.sub ?_ (HY.measurable_count _ c))
  exact Measurable.ite (P.measurableSet_isRejected e ℓ c) ((measurable_const.min
    (Nat.measurable_ceil.comp (measurable_const.div
      (P.measurable_kinfHat e ℓ c).ennreal_toReal))).max measurable_const) measurable_const

/-- The arm pulled is a measurable function of the history. -/
lemma measurable_arm : Measurable fun h : Hist Unit α ℝ n ↦ P.arm e ℓ h := by
  have hS (c : α) : MeasurableSet {h : Hist Unit α ℝ n | P.IsTurn e ℓ h c} :=
    LastRounds.measurableSet_isTurn (fun c ↦ HY.measurable_pseudoMean 0 _ c)
      (P.measurable_missing e ℓ) _ c
  refine Measurable.ite ?_ (measurable_firstArgmax e fun c ↦
    Measurable.ite (hS c) measurable_const measurable_const) (P.measurable_played e ℓ)
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion hS

end Input

variable {α : Type*} [DecidableEq α] [Nonempty α]

/-- The arm pulled by `Prepare` on the grid `g` at the round `n`, from the history `h` of the rounds
`0, …, n - 1` [INC-P014, Definition `def:prepare`]: the arms in turn in batch 1, and the rules
(a)-(d) with `k₀ = 1` in batch `ℓ + 1`, `ℓ = g.batchOf n - 1 ≥ 1`. -/
noncomputable def next (e : Fin K ≃ α) (g : Grid K) (ψ γ : ℕ → ℝ) (n : ℕ) (h : Hist Unit α ℝ n) :
    α :=
  if n < g.t 1 then roundRobinArm e n else (gridInput g ψ γ 1).arm e (g.batchOf n - 1) h

lemma measurable_next [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] (e : Fin K ≃ α)
    (g : Grid K) (ψ γ : ℕ → ℝ) (n : ℕ) : Measurable (next e g ψ γ n) :=
  Measurable.ite (MeasurableSet.const _) measurable_const
    ((gridInput g ψ γ 1).measurable_arm e _)

end Prepare

variable {α : Type*} [DecidableEq α] [Nonempty α] [Finite α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- The learner **`Prepare`** on the grid `g` with the plan `(ψ, γ)` [INC-P014, Definition
`def:prepare`]: the deterministic LML algorithm whose action at the round `n` is
`Prepare.next e g ψ γ n h`. It is defined for all sequences; the paper's condition is
`IsPlan ψ γ`. -/
noncomputable def prepare (e : Fin K ≃ α) (g : Grid K) (ψ γ : ℕ → ℝ) : Algorithm Unit α ℝ :=
  Algorithm.deterministic (fun n x ↦ Prepare.next e g ψ γ n x.1)
    fun n ↦ (Prepare.measurable_next e g ψ γ n).comp measurable_fst

variable (e : Fin K ≃ α) (g : Grid K) (ψ γ : ℕ → ℝ)

/-- **Witness**: `Prepare` is batched on its grid, for every plan [INC-P014, Lemma
`lem:prep-service`, first claim]. -/
lemma isBatched_prepare : IsBatched (prepare e g ψ γ) g := by
  intro n h h' ha hy
  have h1 : Prepare.next e g ψ γ n h = Prepare.next e g ψ γ n h' := by
    unfold Prepare.next
    rw [(Prepare.gridInput g ψ γ 1).arm_congr e ha hy]
  simp [prepare, Kernel.deterministic_apply, h1]

/-- **Witness** ("the learner `Prepare` is the case `k₀ = 1`"): almost surely, `Prepare` follows the
rules from rank `1`. -/
lemma ae_follows_prepare (ν : Kernel α ℝ) [IsMarkovKernel ν] :
    ∀ᵐ ω ∂(trajMeasure (prepare e g ψ γ) (Environment.bandit ν)),
      (Prepare.gridInput g ψ γ 1).Follows e ω := by
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure (prepare e g ψ γ)
    (Environment.bandit ν)).action_ae_all_eq_deterministic] with ω hω
  refine ⟨fun c ↦ ?_, fun ℓ hℓ n h1 h2 ↦ ?_⟩
  · -- the arm of index `j` is pulled at the round `j < K ≤ t 1`
    have hj : (e.symm c : ℕ) < g.t 1 := (e.symm c).isLt.trans_le g.card_le_t_one
    have h1 : IT.action (e.symm c : ℕ) ω = c := by
      rw [hω]
      simp [Prepare.next, hj, roundRobinArm, Nat.mod_eq_of_lt (e.symm c).isLt]
    have h2 := pullCount_mono (A := IT.action) c (Nat.succ_le_of_lt hj) ω
    rw [Nat.succ_eq_add_one, pullCount_add_one] at h2
    simp only [h1, ite_true] at h2
    exact (Nat.le_add_left 1 _).trans h2
  · have h3 : g.batchOf n = ℓ + 1 := g.batchOf_eq_iff.mpr ⟨h1, h2⟩
    have h4 : ¬ n < g.t 1 := not_lt.mpr ((g.strictMono.monotone hℓ).trans h1)
    rw [hω]
    simp only [Prepare.next, h4, ite_false, h3, Nat.add_sub_cancel]
    rfl

end Incognita.BatchedBandits
