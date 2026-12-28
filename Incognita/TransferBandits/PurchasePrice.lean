/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic

/-! # The price of `d` goods

The online problem behind the price of an unknown horizon [INC-P018, def:goods] (paper
`P018-structured-prior-data`). At the `i`-th horizon the point `p i` is the cheapest sufficient
purchase, and what suffices later suffices now. A learner that knows the horizon buys `p i`; an
anytime learner owns `z i`, and cannot sell.

## Conventions

* The purchases are vectors `Fin d → ℝ`, with nonnegative coordinates; `|x|_1` is `∑ k, x k`. The
  paper's points `p_1, …, p_m`, `m ≥ 1`, are `p : Fin (n + 1) → Fin d → ℝ`.
* The prices are in `ℝ≥0∞`. The infimum over `β` is not claimed to be attained: this is the remark
  of the paper after the definition, by compactness.

## Main definitions

* `purchaseSet p i` (the set `P_i`), `IsPurchasePath p β z`, `purchasePrice p` (`Γ(p_1, …, p_m)`),
  `priceOfGoods d` (`Γ_d`).

## Main statements

* `purchasePrice_of_monotone` (known case): purchases that only grow have the price `1`.
* `priceOfGoods_one` (known case): `Γ_1 = 1`; `one_le_priceOfGoods`.
-/

@[expose] public section

open scoped ENNReal NNReal Pointwise

namespace Incognita.TransferBandits

variable {m d : ℕ}

/-- The set `P_i` of the purchases that suffice at the `i`-th horizon [INC-P018, def:goods]: the
sum of the convex hull of `{p_i, …, p_m}` and of the orthant `[0, ∞)^d`. -/
def purchaseSet (p : Fin m → Fin d → ℝ) (i : Fin m) : Set (Fin d → ℝ) :=
  convexHull ℝ (p '' Set.Ici i) + Set.Ici 0

/-- A path `z_1 ≤ … ≤ z_m` of purchases that suffice, each of cost at most `β` times that of `p_i`
[INC-P018, def:goods]. -/
structure IsPurchasePath (p : Fin m → Fin d → ℝ) (β : ℝ) (z : Fin m → Fin d → ℝ) : Prop where
  /-- Nothing is sold: the purchases are nondecreasing, coordinatewise. -/
  monotone : Monotone z
  /-- The purchases suffice. -/
  mem : ∀ i, z i ∈ purchaseSet p i
  /-- The cost is at most `β` times the cost of `p_i`. -/
  sum_le : ∀ i, ∑ k, z i k ≤ β * ∑ k, p i k

/-- The price `Γ(p_1, …, p_m)` [INC-P018, def:goods]: the least `β ≥ 1` for which there is a path of
purchases of cost at most `β |p_i|_1`, as an infimum in `ℝ≥0∞`. -/
noncomputable def purchasePrice (p : Fin m → Fin d → ℝ) : ℝ≥0∞ :=
  ⨅ β ∈ {β : ℝ≥0 | 1 ≤ β ∧ ∃ z, IsPurchasePath p β z}, (β : ℝ≥0∞)

/-- The **price of `d` goods** `Γ_d` [INC-P018, def:goods]: the supremum of `Γ(p_1, …, p_m)` over
`m ≥ 1` and over the points of `[0, ∞)^d` with `|p_1|_1 ≤ … ≤ |p_m|_1`. -/
noncomputable def priceOfGoods (d : ℕ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (p ∈ {p : Fin (n + 1) → Fin d → ℝ | 0 ≤ p ∧ Monotone fun i ↦ ∑ k, p i k}),
    purchasePrice p

lemma self_mem_purchaseSet (p : Fin m → Fin d → ℝ) (i : Fin m) : p i ∈ purchaseSet p i :=
  ⟨p i, subset_convexHull ℝ _ ⟨i, Set.self_mem_Ici, rfl⟩, 0, Set.self_mem_Ici, add_zero _⟩

/-- What suffices later suffices now: the sets `P_i` decrease. -/
lemma purchaseSet_antitone (p : Fin m → Fin d → ℝ) : Antitone (purchaseSet p) := fun _ _ h ↦
  Set.add_subset_add_right (convexHull_mono (Set.image_mono (Set.Ici_subset_Ici.2 h)))

lemma one_le_purchasePrice (p : Fin m → Fin d → ℝ) : 1 ≤ purchasePrice p :=
  le_iInf₂ fun _ hβ ↦ by exact_mod_cast hβ.1

/-- Known case: if the cheapest purchases only grow, an anytime learner buys them, and the price is
`1`. -/
lemma purchasePrice_of_monotone {p : Fin m → Fin d → ℝ} (hp : Monotone p) :
    purchasePrice p = 1 := by
  refine le_antisymm ?_ (one_le_purchasePrice p)
  refine (iInf₂_le (1 : ℝ≥0) ⟨le_rfl, p, hp, self_mem_purchaseSet p, fun i ↦ ?_⟩).trans (by simp)
  simp

lemma purchasePrice_le_priceOfGoods {n : ℕ} {p : Fin (n + 1) → Fin d → ℝ} (h0 : 0 ≤ p)
    (hp : Monotone fun i ↦ ∑ k, p i k) : purchasePrice p ≤ priceOfGoods d :=
  le_iSup_of_le n (le_iSup₂_of_le p ⟨h0, hp⟩ le_rfl)

lemma one_le_priceOfGoods (d : ℕ) : 1 ≤ priceOfGoods d :=
  (one_le_purchasePrice (0 : Fin 1 → Fin d → ℝ)).trans
    (purchasePrice_le_priceOfGoods le_rfl fun _ _ _ ↦ le_rfl)

/-- Known case: with one good, ignoring the horizon is free, `Γ_1 = 1` [INC-P018, lem:goods]. -/
lemma priceOfGoods_one : priceOfGoods 1 = 1 := by
  refine le_antisymm (iSup_le fun n ↦ iSup₂_le fun p hp ↦ ?_) (one_le_priceOfGoods 1)
  refine (purchasePrice_of_monotone fun i j hij k ↦ ?_).le
  simpa [Subsingleton.elim k 0] using hp.2 hij

end Incognita.TransferBandits
