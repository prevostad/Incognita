/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Order.Interval.Finset.Nat

/-! # Pulls placed in the last rounds of a batch

In the last rounds of a batch, the arms are pulled one after the other, by decreasing score `f`
(the first arm in the order `e` in case of ties), and the arm `c` is pulled `m c` times [INC-P014,
Definition `def:prepare`, (d)]. The position in the batch is the number `r` of rounds that remain,
the current one included: `r = 1` at the last round.

## Main definitions

* `LastRounds.IsBefore e f c b`: the arm `c` comes before the arm `b`.
* `LastRounds.roundsAfter e f m c`: the number of pulls of the arms that come after `c`.
* `LastRounds.IsTurn e f m r c`: the arm `c` is pulled when `r` rounds remain.

## Main statements

* `LastRounds.IsTurn.unique`: at most one arm is pulled at each round.
* `LastRounds.exists_isTurn_iff`: some arm is pulled exactly in the last `∑ m` rounds.
* `LastRounds.card_isTurn`: the arm `c` is pulled `m c` times.
* `LastRounds.IsTurn.lt_of_isBefore`: an arm that comes before another one is pulled earlier.
-/

@[expose] public section

open Finset

namespace Incognita.BatchedBandits.LastRounds

variable {α : Type*} {K : ℕ}

/-- The arm `c` comes **before** the arm `b`: it has a larger score, or the same score and a smaller
index in the order `e`. -/
def IsBefore (e : Fin K ≃ α) (f : α → ℝ) (c b : α) : Prop :=
  f b < f c ∨ f b = f c ∧ e.symm c < e.symm b

open Classical in
/-- The number of pulls of the arms that come after `c`, when the arm `b` has `m b` pulls. -/
noncomputable def roundsAfter (e : Fin K ≃ α) (f : α → ℝ) (m : α → ℕ) (c : α) : ℕ :=
  ∑ i, if IsBefore e f c (e i) then m (e i) else 0

/-- It is the **turn** of the arm `c` when `r` rounds remain in the batch, the current one included:
the arms that come after `c` need fewer than `r` rounds, and `c` with them at least `r`. -/
def IsTurn (e : Fin K ≃ α) (f : α → ℝ) (m : α → ℕ) (r : ℕ) (c : α) : Prop :=
  roundsAfter e f m c < r ∧ r ≤ roundsAfter e f m c + m c

variable {e : Fin K ≃ α} {f : α → ℝ} {m : α → ℕ}

lemma not_isBefore_self (c : α) : ¬ IsBefore e f c c := by simp [IsBefore]

lemma IsBefore.trans {a b c : α} (h : IsBefore e f a b) (h' : IsBefore e f b c) :
    IsBefore e f a c := by
  rcases h with h | ⟨h, h1⟩ <;> rcases h' with h' | ⟨h', h1'⟩
  · exact Or.inl (h'.trans h)
  · exact Or.inl (h' ▸ h)
  · exact Or.inl (h ▸ h')
  · exact Or.inr ⟨h'.trans h, h1.trans h1'⟩

/-- Two distinct arms are ordered. -/
lemma isBefore_or_isBefore {c b : α} (h : c ≠ b) : IsBefore e f c b ∨ IsBefore e f b c := by
  rcases lt_trichotomy (f c) (f b) with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases lt_or_gt_of_ne (e.symm.injective.ne h) with h2 | h2
    · exact Or.inl (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inl (Or.inl h1)

/-- The pulls of `b` and of the arms after `b` are among the pulls after `c`, if `c` is before
`b`. -/
lemma roundsAfter_add_le {c b : α} (h : IsBefore e f c b) :
    roundsAfter e f m b + m b ≤ roundsAfter e f m c := by
  classical
  have hb : m b = ∑ i, if e i = b then m (e i) else 0 := by
    rw [Finset.sum_eq_single (e.symm b)] <;> simp +contextual [← Equiv.eq_symm_apply]
  rw [roundsAfter, roundsAfter, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h1 : e i = b
  · simp [h1, h, not_isBefore_self]
  · by_cases h2 : IsBefore e f b (e i)
    · simp [h1, h2, h.trans h2]
    · simp [h1, h2]

/-- The pulls of `c` and of the arms after `c` are among all the pulls. -/
lemma roundsAfter_add_le_sum (c : α) : roundsAfter e f m c + m c ≤ ∑ i, m (e i) := by
  classical
  have hc : m c = ∑ i, if e i = c then m (e i) else 0 := by
    rw [Finset.sum_eq_single (e.symm c)] <;> simp +contextual [← Equiv.eq_symm_apply]
  rw [roundsAfter, hc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h1 : e i = c
  · simp [h1, not_isBefore_self]
  · by_cases h2 : IsBefore e f c (e i) <;> simp [h1, h2]

/-- **Known case** ("one after the other"): an arm that comes before another one is pulled earlier,
when more rounds remain. -/
lemma IsTurn.lt_of_isBefore {r r' : ℕ} {c b : α} (hc : IsTurn e f m r c) (hb : IsTurn e f m r' b)
    (h : IsBefore e f c b) : r' < r :=
  (hb.2.trans (roundsAfter_add_le h)).trans_lt hc.1

/-- At most one arm is pulled at each round. -/
lemma IsTurn.unique {r : ℕ} {c b : α} (hc : IsTurn e f m r c) (hb : IsTurn e f m r b) : c = b := by
  by_contra h
  rcases isBefore_or_isBefore (e := e) (f := f) h with h | h
  · exact (hc.lt_of_isBefore hb h).false
  · exact (hb.lt_of_isBefore hc h).false

/-- **Known case** ("in the last rounds of the batch"): some arm has its turn exactly when at most
`∑ m` rounds remain. -/
lemma exists_isTurn_iff {r : ℕ} : (∃ c, IsTurn e f m r c) ↔ 1 ≤ r ∧ r ≤ ∑ i, m (e i) := by
  classical
  refine ⟨fun ⟨c, h⟩ ↦ ⟨by have := h.1; omega, h.2.trans (roundsAfter_add_le_sum c)⟩, fun hr ↦ ?_⟩
  -- the turns are disjoint intervals of total length `∑ m`
  set S : Fin K → Finset ℕ := fun i ↦
    Ioc (roundsAfter e f m (e i)) (roundsAfter e f m (e i) + m (e i))
  have hS (i : Fin K) (r : ℕ) : r ∈ S i ↔ IsTurn e f m r (e i) := mem_Ioc
  have hdisj : (↑(univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint S := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun r hi hj ↦
      hij (e.injective (((hS i r).mp hi).unique ((hS j r).mp hj)))
  have hsub : univ.biUnion S ⊆ Ioc 0 (∑ i, m (e i)) := fun r h ↦ by
    obtain ⟨i, -, h⟩ := mem_biUnion.mp h
    have h' := (hS i r).mp h
    exact mem_Ioc.mpr ⟨by have := h'.1; omega, h'.2.trans (roundsAfter_add_le_sum _)⟩
  have heq : univ.biUnion S = Ioc 0 (∑ i, m (e i)) := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_biUnion fun i _ j _ hij ↦
      hdisj (mem_coe.mpr (mem_univ i)) (mem_coe.mpr (mem_univ j)) hij]
    simp [S]
  obtain ⟨i, -, h⟩ := mem_biUnion.mp (heq ▸ mem_Ioc.mpr ⟨by omega, hr.2⟩ : r ∈ univ.biUnion S)
  exact ⟨e i, (hS i r).mp h⟩

open Classical in
/-- **Known case** ("`c` is pulled `m c` times"): in a batch of `B ≥ ∑ m` rounds, the arm `c` has
its turn at `m c` rounds. -/
lemma card_isTurn {B : ℕ} (hB : ∑ i, m (e i) ≤ B) (c : α) :
    #{r ∈ Icc 1 B | IsTurn e f m r c} = m c := by
  have h : ({r ∈ Icc 1 B | IsTurn e f m r c} : Finset ℕ) =
      Ioc (roundsAfter e f m c) (roundsAfter e f m c + m c) := by
    ext r
    have := (roundsAfter_add_le_sum (e := e) (f := f) (m := m) c).trans hB
    rw [mem_filter, mem_Icc, mem_Ioc, IsTurn]
    omega
  simp [h]

/-- The turns are measurable, when the scores and the numbers of pulls are. -/
lemma measurableSet_isTurn {X : Type*} [MeasurableSpace X] {F : X → α → ℝ} {M : X → α → ℕ}
    (hF : ∀ c, Measurable fun x ↦ F x c) (hM : ∀ c, Measurable fun x ↦ M x c) (r : ℕ) (c : α) :
    MeasurableSet {x | IsTurn e (F x) (M x) r c} := by
  have h1 (b : α) : MeasurableSet {x | IsBefore e (F x) c b} :=
    (measurableSet_lt (hF b) (hF c)).union
      ((measurableSet_eq_fun (hF b) (hF c)).inter (MeasurableSet.const _))
  have h2 : Measurable fun x ↦ roundsAfter e (F x) (M x) c :=
    Finset.measurable_sum _ fun i _ ↦ Measurable.ite (h1 (e i)) (hM (e i)) measurable_const
  exact (measurableSet_lt h2 measurable_const).inter
    (measurableSet_le measurable_const (h2.add (hM c)))

end Incognita.BatchedBandits.LastRounds
