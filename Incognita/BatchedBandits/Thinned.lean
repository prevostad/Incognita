/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid

/-! # Thinned grids

For `y > 1` and a grid `g`, the **thinned grid** `g̃` [INC-P011, Definition `def:thinned`] keeps the
first end `t 1` and then, after a kept end `t̃ k`, the first end of `g` that is at least `t̃ k ^ y`:
```
t̃ 0 = 0,   t̃ 1 = t 1,   t̃ (k + 1) = min {t ℓ : ℓ ≥ 1, t ℓ ≥ t̃ k ^ y}   (k ≥ 1).
```
A learner that knows `y` computes `g̃` from the ends of `g` it has seen: it ignores every end that
comes before `t̃ k ^ y`. The **window** of batch `k + 1` of `g̃` is the set of the paper's rounds
`t̃ k < t ≤ T k`, with `T k = ⌈t̃ k ^ y⌉₊` (written inline where it is used).

## Main definitions

* `Incognita.BatchedBandits.Grid.thinSeq g y`: the sequence `t̃` (any `y : ℝ`).
* `Incognita.BatchedBandits.Grid.thin g hy`: the thinned grid, for `1 < y`.

## Main statements

* `Grid.thinSeq_one`, `Grid.thinSeq_succ_succ`, `Grid.rpow_le_thinSeq_succ_succ`: the recursion.
* `Grid.thinSeq_mem_range`: every term of `t̃` is an end of `g` (part of Lemma `lem:thinned`(i),
  frozen as `Incognita.Statements.P011.thinned_grid`).
* `Grid.thin_doublyExp` (**known case**): for `1 < y ≤ 2` the doubly exponential grid is its own
  thinned grid.
* `Grid.thin_sequential_two` (**exclusion** of the identity): for `y = 2`, the thinned grid of the
  sequential grid `𝖲_2` skips the end `3` of `𝖲_2`.
-/

@[expose] public section

namespace Incognita.BatchedBandits

namespace Grid

variable {K : ℕ} (g : Grid K)

/-- For every real `r`, some end `t ℓ` with `ℓ ≥ 1` is at least `r`. -/
lemma exists_le_t (r : ℝ) : ∃ ℓ, 1 ≤ ℓ ∧ r ≤ g.t ℓ :=
  ⟨⌈r⌉₊ + 1, by omega, (Nat.le_ceil r).trans (by
    exact_mod_cast (Nat.le_succ _).trans (g.le_t (⌈r⌉₊ + 1)))⟩

/-- The ends `t̃ k` of the **thinned grid** with exponent `y` [INC-P011, Definition `def:thinned`]:
`t̃ 0 = 0`, `t̃ 1 = t 1` and, for `k ≥ 1`, `t̃ (k + 1) = t ℓ` for the least `ℓ ≥ 1` with
`t̃ k ^ y ≤ t ℓ` (real power), that is the least end of `g` that is at least `t̃ k ^ y`, the ends
being strictly increasing. Defined for every `y : ℝ`; it is a grid when `1 < y` (`Grid.thin`). -/
noncomputable def thinSeq (y : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => g.t 1
  | k + 2 => g.t (Nat.find (g.exists_le_t ((thinSeq y (k + 1) : ℝ) ^ y)))

@[simp]
lemma thinSeq_zero (y : ℝ) : g.thinSeq y 0 = 0 := rfl

@[simp]
lemma thinSeq_one (y : ℝ) : g.thinSeq y 1 = g.t 1 := rfl

lemma thinSeq_succ_succ (y : ℝ) (k : ℕ) :
    g.thinSeq y (k + 2) = g.t (Nat.find (g.exists_le_t ((g.thinSeq y (k + 1) : ℝ) ^ y))) := rfl

/-- `t̃ (k + 1) ≥ t̃ k ^ y` for `k ≥ 1`. -/
lemma rpow_le_thinSeq_succ_succ (y : ℝ) (k : ℕ) :
    (g.thinSeq y (k + 1) : ℝ) ^ y ≤ g.thinSeq y (k + 2) := by
  rw [thinSeq_succ_succ]
  exact (Nat.find_spec (g.exists_le_t _)).2

/-- Every term of `t̃` is an end of `g`. -/
lemma thinSeq_mem_range (y : ℝ) (k : ℕ) : g.thinSeq y k ∈ Set.range g.t := by
  rcases k with _ | _ | k
  · exact ⟨0, g.t_zero⟩
  · exact ⟨1, rfl⟩
  · exact ⟨_, (g.thinSeq_succ_succ y k).symm⟩

/-- The terms `t̃ k`, `k ≥ 1`, are at least `2`. -/
lemma two_le_thinSeq (y : ℝ) {k : ℕ} (hk : 1 ≤ k) : 2 ≤ g.thinSeq y k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases k with _ | k
  · exact g.two_le_t_one
  · rw [show k + 1 + 1 = k + 2 by omega, thinSeq_succ_succ]
    exact g.two_le_t (Nat.find_spec (g.exists_le_t _)).1

/-- For `1 < y`, the terms of `t̃` are strictly increasing. -/
lemma thinSeq_strictMono {y : ℝ} (hy : 1 < y) : StrictMono (g.thinSeq y) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases k with _ | k
  · simpa using (show 0 < g.t 1 by have := g.two_le_t_one; omega)
  · have h2 : (2 : ℝ) ≤ g.thinSeq y (k + 1) := by exact_mod_cast g.two_le_thinSeq y (by omega)
    have hlt : (g.thinSeq y (k + 1) : ℝ) < (g.thinSeq y (k + 1) : ℝ) ^ y := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith) hy
    exact_mod_cast hlt.trans_le (g.rpow_le_thinSeq_succ_succ y k)

/-- The **thinned grid** `g̃` of `g` with exponent `y > 1` [INC-P011, Definition `def:thinned`]: its
ends are `g.thinSeq y` (`t̃ 0 = 0`, `t̃ 1 = t 1`, and `t̃ (k + 1)` the least end of `g` that is at
least `t̃ k ^ y`). -/
noncomputable def thin {y : ℝ} (hy : 1 < y) : Grid K where
  t := g.thinSeq y
  t_zero := rfl
  strictMono := g.thinSeq_strictMono hy
  le_t_one := g.le_t_one

@[simp]
lemma thin_t {y : ℝ} (hy : 1 < y) : (g.thin hy).t = g.thinSeq y := rfl

/-- **Known case**: for `1 < y ≤ 2`, the thinned grid of the doubly exponential grid
`t ℓ = s ^ 2 ^ (ℓ - 1)` is the grid itself (each end is the square of the previous one, hence at
least its `y`-th power, and the previous end is smaller than that power). -/
lemma thin_doublyExp {s : ℕ} {hs : max 2 K ≤ s} {y : ℝ} (hy : 1 < y) (hy2 : y ≤ 2) :
    (doublyExp s hs).thin hy = doublyExp s hs := by
  set g := doublyExp (K := K) s hs
  have hs2 : 2 ≤ s := (le_max_left 2 K).trans hs
  have key : ∀ k, g.thinSeq y (k + 1) = g.t (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [thinSeq_succ_succ, ih]
      congr 1
      set u : ℝ := (g.t (k + 1) : ℝ)
      have hu : (2 : ℝ) ≤ u := by
        simp only [u]
        exact_mod_cast g.two_le_t (ℓ := k + 1) (by omega)
      have hsq : (g.t (k + 2) : ℝ) = u ^ (2 : ℝ) := by
        simp only [u, g, doublyExp_t (show 1 ≤ k + 2 by omega),
          doublyExp_t (show 1 ≤ k + 1 by omega), show k + 2 - 1 = k + 1 by omega,
          show k + 1 - 1 = k by omega, pow_succ, pow_mul, Real.rpow_two]
        push_cast
        ring
      rw [Nat.find_eq_iff]
      refine ⟨⟨by omega, ?_⟩, fun m hm ⟨_, hm2⟩ ↦ ?_⟩
      · rw [hsq]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hy2
      · have hmle : g.t m ≤ g.t (k + 1) := g.strictMono.monotone (by omega)
        have hlt : u < u ^ y := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith) hy
        have : (g.t m : ℝ) ≤ u := by simp only [u]; exact_mod_cast hmle
        linarith
  refine eq_of_forall_one_le_t_eq fun j hj ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact key k

/-- **Exclusion** (the thinned grid is not always the grid): for `y = 2`, the thinned grid of the
sequential grid `𝖲_2` (ends `2, 3, 4, …`) has second end `4 = 2 ^ 2`, not the end `3` of `𝖲_2`. -/
lemma thin_sequential_two (hK : max 2 K ≤ 2) :
    ((sequential 2 hK).thin one_lt_two).t 2 = 4 := by
  set g := sequential (K := K) 2 hK
  rw [thin_t, show (2 : ℕ) = 0 + 2 from rfl, thinSeq_succ_succ, thinSeq_one]
  have h1 : g.t 1 = 2 := sequential_t le_rfl
  have hfind : Nat.find (g.exists_le_t (((g.t 1 : ℕ) : ℝ) ^ (2 : ℝ))) = 3 := by
    rw [Nat.find_eq_iff, h1]
    refine ⟨⟨by omega, ?_⟩, fun m hm ⟨hm1, hm2⟩ ↦ ?_⟩
    · rw [sequential_t (by omega)]
      norm_num
    · rw [sequential_t hm1] at hm2
      have : (m : ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
      norm_num at hm2
      linarith
  rw [hfind, sequential_t (by omega)]

end Grid

end Incognita.BatchedBandits
