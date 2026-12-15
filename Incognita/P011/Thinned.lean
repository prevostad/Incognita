/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Thinned
public import Mathlib.Topology.Order.Basic

/-! # P011, `lem:thinned`: thinned grids

[INC-P011, Lemma `lem:thinned`]: for `y > 1` and a grid `g`, the thinned grid `g̃` keeps ends of
`g`, and `t̃_k < ⌈t̃_k ^ y⌉ ≤ t̃_(k+1)` (i); its ends smaller than a round `t` depend only on the
ends of `g` smaller than `t` (ii); on a grid with ratio limit `x > y`, it is eventually a shift of
`g` (iii).

## Main statements

* `Incognita.P011.isLeast_thinSeq_one`, `Incognita.P011.isLeast_thinSeq_succ_succ`: `t̃ (k + 1)` is
  the least end of `g` that is at least `1` (for `k = 0`) or `t̃ k ^ y` (for `k ≥ 1`).
* `Incognita.P011.eq_of_isLeast_of_inter_Iio`, `Incognita.P011.sep_inter_Iio_eq`: least elements
  of two sets of naturals that agree below `t`.
* `Incognita.P011.thinSeq_eq_of_inter_Iio`: the induction of Step 2 of the paper's proof.
* `Incognita.P011.exists_thinSeq_eq_t`: every `t̃ k` is an end `t ℓ` with `ℓ ≥ k`.
* `Incognita.P011.eventually_rpow_lt_t_succ`: `t ℓ ^ y < t (ℓ + 1)` eventually when `x > y`.
* `Incognita.P011.thinSeq_succ_eq_of_rpow_lt`: the induction step of Step 3.
* `Incognita.P011.thinned_grid`, `Incognita.P011.thinned_ends_lt`,
  `Incognita.P011.thinned_eventually_eq`: the frozen statements.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Incognita.P011

open Incognita.BatchedBandits

variable {K : ℕ}

/-- [INC-P011, Lemma `lem:thinned`(i)] The thinned grid keeps ends of the grid, and
`t̃_k < ⌈t̃_k ^ y⌉ ≤ t̃_(k+1)` for `k ≥ 1`. -/
theorem thinned_grid {K : ℕ} {y : ℝ} (hy : 1 < y)
    (g : Incognita.BatchedBandits.Grid K) :
    (∀ k : ℕ, (g.thin hy).t k ∈ Set.range g.t) ∧
      ∀ k : ℕ, 1 ≤ k →
        (g.thin hy).t k < ⌈((g.thin hy).t k : ℝ) ^ y⌉₊ ∧
          ⌈((g.thin hy).t k : ℝ) ^ y⌉₊ ≤ (g.thin hy).t (k + 1) := by
  refine ⟨fun k ↦ g.thinSeq_mem_range y k, fun k hk ↦ ⟨?_, ?_⟩⟩
  · have h2 : (2 : ℝ) ≤ g.thinSeq y k := by exact_mod_cast g.two_le_thinSeq y hk
    rw [Grid.thin_t, Nat.lt_ceil]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith) hy
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Grid.thin_t, Nat.ceil_le]
    exact g.rpow_le_thinSeq_succ_succ y k

/-- `t̃ 1 = t 1` is the least end of `g` that is at least `1`. -/
lemma isLeast_thinSeq_one (g : Grid K) (y : ℝ) :
    IsLeast {s : ℕ | s ∈ Set.range g.t ∧ (1 : ℝ) ≤ s} (g.thinSeq y 1) := by
  refine ⟨⟨⟨1, rfl⟩, ?_⟩, ?_⟩
  · have := g.two_le_t_one
    rw [Grid.thinSeq_one]
    exact_mod_cast (show 1 ≤ g.t 1 by omega)
  · rintro _ ⟨⟨m, rfl⟩, hm⟩
    rcases m with _ | m
    · norm_num at hm
    · exact g.strictMono.monotone (by omega)

/-- For `k ≥ 1`, `t̃ (k + 1)` is the least end of `g` that is at least `t̃ k ^ y`. -/
lemma isLeast_thinSeq_succ_succ (g : Grid K) (y : ℝ) (k : ℕ) :
    IsLeast {s : ℕ | s ∈ Set.range g.t ∧ (g.thinSeq y (k + 1) : ℝ) ^ y ≤ s}
      (g.thinSeq y (k + 2)) := by
  refine ⟨⟨g.thinSeq_mem_range y (k + 2), g.rpow_le_thinSeq_succ_succ y k⟩, ?_⟩
  rintro _ ⟨⟨m, rfl⟩, hm⟩
  have hpos : (0 : ℝ) < (g.thinSeq y (k + 1) : ℝ) ^ y := by
    have : (2 : ℝ) ≤ g.thinSeq y (k + 1) := by exact_mod_cast g.two_le_thinSeq y (by omega)
    positivity
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · simp at hm; linarith
    · omega
  rw [Grid.thinSeq_succ_succ]
  exact g.strictMono.monotone (Nat.find_min' _ ⟨hm1, hm⟩)

/-- If two sets of naturals agree below `t`, their least elements are equal as soon as one of them
is below `t`. -/
lemma eq_of_isLeast_of_inter_Iio {S S' : Set ℕ} {t s s' : ℕ}
    (h : S ∩ Set.Iio t = S' ∩ Set.Iio t) (hs : IsLeast S s) (hs' : IsLeast S' s')
    (hlt : s < t ∨ s' < t) : s = s' := by
  rcases hlt with hlt | hlt
  · have hS' : s ∈ S' := (h ▸ ⟨hs.1, hlt⟩ : s ∈ S' ∩ Set.Iio t).1
    have hle : s' ≤ s := hs'.2 hS'
    have hS : s' ∈ S := (h.symm ▸ ⟨hs'.1, hle.trans_lt hlt⟩ : s' ∈ S ∩ Set.Iio t).1
    exact le_antisymm (hs.2 hS) hle
  · have hS : s' ∈ S := (h.symm ▸ ⟨hs'.1, hlt⟩ : s' ∈ S ∩ Set.Iio t).1
    have hle : s ≤ s' := hs.2 hS
    have hS' : s ∈ S' := (h ▸ ⟨hs.1, hle.trans_lt hlt⟩ : s ∈ S' ∩ Set.Iio t).1
    exact le_antisymm hle (hs'.2 hS')

/-- Restricting two sets that agree below `t` by one condition keeps them agreeing below `t`. -/
lemma sep_inter_Iio_eq {S S' : Set ℕ} {t : ℕ} (h : S ∩ Set.Iio t = S' ∩ Set.Iio t)
    (P : ℕ → Prop) :
    {s | s ∈ S ∧ P s} ∩ Set.Iio t = {s | s ∈ S' ∧ P s} ∩ Set.Iio t := by
  ext s
  have := Set.ext_iff.1 h s
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio] at this ⊢
  tauto

/-- Step 2 of the paper's proof: if `g, g'` have the same ends smaller than `t`, then `t̃ k = t̃' k`
as soon as one of them is smaller than `t`. -/
lemma thinSeq_eq_of_inter_Iio {y : ℝ} (hy : 1 < y) {g g' : Grid K} {t : ℕ}
    (h : Set.range g.t ∩ Set.Iio t = Set.range g'.t ∩ Set.Iio t) (k : ℕ) :
    g.thinSeq y k < t ∨ g'.thinSeq y k < t → g.thinSeq y k = g'.thinSeq y k := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro hlt
    rcases k with _ | k
    · exact eq_of_isLeast_of_inter_Iio (sep_inter_Iio_eq h _) (isLeast_thinSeq_one g y)
        (isLeast_thinSeq_one g' y) hlt
    · have e : g.thinSeq y (k + 1) = g'.thinSeq y (k + 1) := by
        refine ih ?_
        rcases hlt with hlt | hlt
        · exact Or.inl ((g.thinSeq_strictMono hy (Nat.lt_succ_self _)).trans hlt)
        · exact Or.inr ((g'.thinSeq_strictMono hy (Nat.lt_succ_self _)).trans hlt)
      have h' := isLeast_thinSeq_succ_succ g' y k
      rw [← e] at h'
      exact eq_of_isLeast_of_inter_Iio (sep_inter_Iio_eq h _) (isLeast_thinSeq_succ_succ g y k)
        h' hlt

/-- [INC-P011, Lemma `lem:thinned`(ii)] If two grids have the same ends smaller than `t`, so do
their thinned grids. -/
theorem thinned_ends_lt {K : ℕ} {y : ℝ} (hy : 1 < y)
    (g g' : Incognita.BatchedBandits.Grid K) (t : ℕ)
    (h : Set.range g.t ∩ Set.Iio t = Set.range g'.t ∩ Set.Iio t) :
    Set.range (g.thin hy).t ∩ Set.Iio t = Set.range (g'.thin hy).t ∩ Set.Iio t := by
  ext s
  simp only [Grid.thin_t, Set.mem_inter_iff, Set.mem_range, Set.mem_Iio]
  constructor
  · rintro ⟨⟨k, rfl⟩, hk⟩
    exact ⟨⟨k, (thinSeq_eq_of_inter_Iio hy h k (Or.inl hk)).symm⟩, hk⟩
  · rintro ⟨⟨k, rfl⟩, hk⟩
    exact ⟨⟨k, thinSeq_eq_of_inter_Iio hy h k (Or.inr hk)⟩, hk⟩

/-- Every `t̃ k` is an end `t ℓ` of `g` with `ℓ ≥ k`. -/
lemma exists_thinSeq_eq_t {y : ℝ} (hy : 1 < y) (g : Grid K) (k : ℕ) :
    ∃ ℓ, k ≤ ℓ ∧ g.thinSeq y k = g.t ℓ := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨ℓ, hkℓ, hℓ⟩ := ih
    obtain ⟨m, hm⟩ := g.thinSeq_mem_range y (k + 1)
    have hlt : g.t ℓ < g.t m := hℓ ▸ hm ▸ g.thinSeq_strictMono hy (Nat.lt_succ_self k)
    exact ⟨m, by have := g.strictMono.lt_iff_lt.1 hlt; omega, hm.symm⟩

/-- The induction step of Step 3 of the paper's proof: if `t̃ (k + 1) = t ℓ` and
`t ℓ ^ y < t (ℓ + 1)`, then `t̃ (k + 2) = t (ℓ + 1)`. -/
lemma thinSeq_succ_eq_of_rpow_lt {y : ℝ} (hy : 1 < y) (g : Grid K) {k ℓ : ℕ}
    (hkℓ : g.thinSeq y (k + 1) = g.t ℓ) (hlt : (g.t ℓ : ℝ) ^ y < g.t (ℓ + 1)) :
    g.thinSeq y (k + 2) = g.t (ℓ + 1) := by
  refine (isLeast_thinSeq_succ_succ g y k).unique ⟨⟨⟨ℓ + 1, rfl⟩, hkℓ ▸ hlt.le⟩, ?_⟩
  rintro _ ⟨⟨m, rfl⟩, hm⟩
  refine g.strictMono.monotone (not_lt.1 fun hmℓ ↦ ?_)
  have h2 : (2 : ℝ) ≤ g.t ℓ := by exact_mod_cast hkℓ ▸ g.two_le_thinSeq y (by omega)
  have hle : (g.t m : ℝ) ≤ g.t ℓ := by exact_mod_cast g.strictMono.monotone (by omega)
  have : (g.t ℓ : ℝ) < (g.t ℓ : ℝ) ^ y := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith) hy
  rw [hkℓ] at hm
  linarith

/-- On a grid with ratio limit `x > y`, eventually `t ℓ ^ y < t (ℓ + 1)` (that is `x_(ℓ+1) > y`). -/
lemma eventually_rpow_lt_t_succ {x y : ℝ} (hxy : y < x) (g : Grid K)
    (hg : Tendsto g.ratio atTop (𝓝 x)) :
    ∀ᶠ ℓ in atTop, (g.t ℓ : ℝ) ^ y < g.t (ℓ + 1) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hg.eventually (lt_mem_nhds hxy)),
    eventually_ge_atTop 1] with ℓ hℓ h1
  have hpos := g.logEnd_pos h1
  rw [g.ratio_of_two_le (by omega), Nat.add_sub_cancel, lt_div_iff₀ hpos] at hℓ
  rw [Real.rpow_def_of_pos (g.t_pos h1), ← g.exp_logEnd (by omega : 1 ≤ ℓ + 1),
    Real.exp_lt_exp]
  change y * g.logEnd ℓ < g.logEnd (ℓ + 1) at hℓ
  rw [← Grid.logEnd]
  linarith

/-- [INC-P011, Lemma `lem:thinned`(iii)] On a grid with ratio limit `x > y`, the thinned grid is
eventually the shift `t̃ k = t (k + d)`, hence it has ratio limit `x`. -/
theorem thinned_eventually_eq {K : ℕ} {x y : ℝ} (hy : 1 < y)
    (hxy : y < x) (g : Incognita.BatchedBandits.Grid K)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    (∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∃ d : ℕ, ∀ k : ℕ, k₀ ≤ k → (g.thin hy).t k = g.t (k + d)) ∧
      Filter.Tendsto (g.thin hy).ratio Filter.atTop (nhds x) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 (eventually_rpow_lt_t_succ hxy g hg)
  set k₀ := g.t ℓ₀ + 1 with hk₀
  obtain ⟨ℓ₁, hkℓ₁, hℓ₁⟩ := exists_thinSeq_eq_t hy g k₀
  have hℓ₀ℓ₁ : ℓ₀ ≤ ℓ₁ := by
    have : k₀ ≤ g.thinSeq y k₀ := (g.thinSeq_strictMono hy).id_le k₀
    rw [hℓ₁] at this
    exact (g.strictMono.lt_iff_lt.1 (by omega)).le
  have key : ∀ i, g.thinSeq y (k₀ + i) = g.t (ℓ₁ + i) := by
    intro i
    induction i with
    | zero => exact hℓ₁
    | succ i ih =>
      rw [show k₀ + (i + 1) = g.t ℓ₀ + i + 2 by omega, show ℓ₁ + (i + 1) = ℓ₁ + i + 1 by omega]
      exact thinSeq_succ_eq_of_rpow_lt hy g (by rw [← ih]; congr 1; omega)
        (hℓ₀ _ (by omega))
  have hshift : ∀ k, k₀ ≤ k → (g.thin hy).t k = g.t (k + (ℓ₁ - k₀)) := by
    intro k hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Grid.thin_t, key, show k₀ + i + (ℓ₁ - k₀) = ℓ₁ + i by omega]
  refine ⟨⟨k₀, by omega, ℓ₁ - k₀, hshift⟩, ?_⟩
  refine (hg.comp (tendsto_add_atTop_nat (ℓ₁ - k₀))).congr' ?_
  filter_upwards [eventually_ge_atTop (k₀ + 1)] with k hk
  simp only [Function.comp_apply]
  rw [g.ratio_of_two_le (by omega), Grid.ratio_of_two_le _ (by omega), Grid.logEnd,
    Grid.logEnd, Grid.logEnd, Grid.logEnd, hshift k (by omega), hshift (k - 1) (by omega),
    show k - 1 + (ℓ₁ - k₀) = k + (ℓ₁ - k₀) - 1 by omega]

end Incognita.P011
