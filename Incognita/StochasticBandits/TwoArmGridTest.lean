/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmPolicies

/-! # The batched test-then-commit policy whose grid contains the end of the test

Version 4 of [INC-P001] (erratum E2) changes the batched version `TC_δ(b, S)` of
test-then-commit (Definition `def:K2-tc`): its decision times are the multiples of `δ` in `[0, 1]`
together with the time `4S`, for every batch length `δ` with `1/δ ∈ ℕ`, so that the clock `S` is
always a batch end. The policy `TwoArm.tcBatched` of `TwoArmPolicies` (version 3, uniform grid, for
`4S/δ ∈ ℕ`) is kept unchanged, since frozen statements use it; this file adds the policy of
version 4.

## Main definitions

* `LimitGame.TimeGrid.ofFinset`: the grid whose decision times are the points of a finite set of
  `[0, 1]` containing `0` and `1`, in increasing order.
* `TwoArm.tcGridStat`: the statistic `Ū = (x_1(t_j) - x_2(t_j))/2` read at the batch end `t_j` of
  a grid.
* `TwoArm.tcOnGrid b g L`: test-then-commit on a grid `g`, testing at the batch ends `t_1, …, t_L`.
* `TwoArm.tcGridSet`, `TwoArm.tcGrid`, `TwoArm.tcEndIndex`, `TwoArm.tcBatchedEnd`: the grid
  `{j/N : j ≤ N} ∪ {4S}` and the policy `TC_δ(b, S)` of version 4, `δ = 1/N`.

## Main statements

* `TwoArm.tcBatchedEnd_eq_tcBatched`: when `4SN ∈ ℕ` (and `S ≤ 1/4`), the policy of version 4 is
  `tcBatched` (version 3), as the paper says after Definition `def:K2-tc`.

## Conventions

* Two arms `Fin 2`: arm `1` of the paper is `0`, arm `2` is `1` (as in `TwoArmPolicies`).
* The time `4S` is taken in `[0, 1]` through `Set.projIcc` (a junk value only when `4S > 1`, which
  the paper excludes: `S ≤ 1/4`).
* The test ends at the batch end of index `tcEndIndex S N`, the number of decision times `< 4S`,
  which is the position of `4S` in the increasing enumeration of the grid.
-/

@[expose] public section

open MeasureTheory

open scoped NNReal unitInterval

namespace Incognita.StochasticBandits

namespace LimitGame.TimeGrid

/-- The **grid of a finite set** `s ⊆ [0, 1]` containing `0` and `1`: its decision times are the
points of `s` in increasing order (Mathlib's `Finset.orderEmbOfFin`), so it has `#s - 1` cells. -/
noncomputable def ofFinset (s : Finset I) (h0 : 0 ∈ s) (h1 : 1 ∈ s) : TimeGrid where
  m := s.card - 1
  t := s.orderEmbOfFin (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0⟩)).symm
  t_zero := by
    refine (Finset.orderEmbOfFin_zero _ (Nat.succ_pos _)).trans
      (le_antisymm (Finset.min'_le s 0 h0) ?_)
    exact unitInterval.nonneg' (t := s.min' _)
  t_last := by
    refine ((Finset.orderEmbOfFin_last _ (Nat.succ_pos _)).trans
      (le_antisymm ?_ (Finset.le_max' s 1 h1)))
    exact unitInterval.le_one' (t := s.max' _)
  strictMono := (s.orderEmbOfFin _).strictMono

/-- **Known case**: the decision times of `ofFinset s` are exactly the points of `s`. -/
lemma range_ofFinset_t (s : Finset I) (h0 : 0 ∈ s) (h1 : 1 ∈ s) :
    Set.range (ofFinset s h0 h1).t = s :=
  Finset.range_orderEmbOfFin _ _

/-- **Known case**: a point `x` of `s` is the decision time of index `#{y ∈ s : y < x}` of
`ofFinset s` (the increasing enumeration). -/
lemma ofFinset_t_card_filter_lt (s : Finset I) (h0 : 0 ∈ s) (h1 : 1 ∈ s) {x : I} (hx : x ∈ s) :
    ∃ hi : (s.filter fun y ↦ y < x).card < (ofFinset s h0 h1).m + 1,
      (ofFinset s h0 h1).t ⟨_, hi⟩ = x := by
  set g := ofFinset s h0 h1
  obtain ⟨i, rfl⟩ : x ∈ Set.range g.t := by rw [range_ofFinset_t]; exact hx
  have hs : s = Finset.univ.image g.t := by
    ext y
    rw [Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨j, hj⟩ : y ∈ Set.range g.t := by rw [range_ofFinset_t]; exact hy
      exact ⟨j, Finset.mem_univ _, hj⟩
    · rintro ⟨j, -, rfl⟩
      exact Finset.orderEmbOfFin_mem _ _ _
  have hcard : (s.filter fun y ↦ y < g.t i).card = i := by
    conv_lhs => rw [hs]
    rw [Finset.filter_image, Finset.card_image_of_injective _ g.strictMono.injective]
    simp only [g.strictMono.lt_iff_lt]
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  refine ⟨hcard ▸ i.isLt, ?_⟩
  congr 1
  exact Fin.ext hcard

/-- Two grids are equal when they have the same number of cells and the same decision times. -/
lemma ext_of_t {g g' : TimeGrid} (hm : g.m = g'.m)
    (ht : ∀ i : Fin (g.m + 1), g.t i = g'.t (Fin.cast (by rw [hm]) i)) : g = g' := by
  obtain ⟨m, t, _, _, _⟩ := g
  obtain ⟨m', t', _, _, _⟩ := g'
  obtain rfl : m = m' := hm
  obtain rfl : t = t' := funext ht
  rfl

/-- **Known case**: the grid of the set of decision times of a grid `g` is `g` (the increasing
enumeration of a finite set is unique, `Finset.orderEmbOfFin_unique`). -/
lemma ofFinset_eq_of_range (s : Finset I) (h0 : 0 ∈ s) (h1 : 1 ∈ s) (g : TimeGrid)
    (hs : Set.range g.t = s) : ofFinset s h0 h1 = g := by
  have hcard : s.card = g.m + 1 := by
    have : s = Finset.univ.image g.t := by
      ext y
      rw [Finset.mem_image, ← Finset.mem_coe, ← hs]
      simp
    rw [this, Finset.card_image_of_injective _ g.strictMono.injective, Finset.card_univ,
      Fintype.card_fin]
  have hm : (ofFinset s h0 h1).m = g.m := by
    change s.card - 1 = g.m
    omega
  refine ext_of_t hm fun i ↦ ?_
  have hf := Finset.orderEmbOfFin_unique (s := s) (k := s.card - 1 + 1)
    (f := fun i ↦ g.t (Fin.cast (by omega) i))
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0⟩)).symm
    (fun x ↦ by rw [← Finset.mem_coe, ← hs]; exact Set.mem_range_self _)
    (g.strictMono.comp fun a b h ↦ h)
  exact (congrFun hf i).symm

end LimitGame.TimeGrid

namespace TwoArm

open LimitGame

/-- The statistic `Ū = (x_1(t_j) - x_2(t_j))/2` read by a test-then-commit policy at the batch end
`t_j` of a grid `g`, on the observed path `x` (the value of `Ū` at the clock `t_j/4` while both
arms are pulled at equal rates); `0` for `j > m`. On the uniform grid it is `tcBatchStat`. -/
noncomputable def tcGridStat (g : TimeGrid) (x : C(I, Fin 2 → ℝ)) (j : ℕ) : ℝ :=
  if h : j ≤ g.m then (x (g.t ⟨j, by omega⟩) 0 - x (g.t ⟨j, by omega⟩) 1) / 2 else 0

lemma measurable_tcGridStat (g : TimeGrid) :
    Measurable fun x : C(I, Fin 2 → ℝ) ↦ tcGridStat g x := by
  refine Measurable.of_eval fun j ↦ ?_
  unfold tcGridStat
  split_ifs with h
  · have h0 := (measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousMap.measurable_eval (g.t ⟨j, by omega⟩))
    have h1 := (measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousMap.measurable_eval (g.t ⟨j, by omega⟩))
    exact (h0.sub h1).div_const 2
  · exact measurable_const

/-- **Test-then-commit on a grid** `g`, testing until the batch end `t_L`: on the cell
`[t_i, t_{i+1}]` the proportions are `(½, ½)` while the test goes on and the vertex of the
committed arm after it; the test reads `Ū` at the batch ends `t_1, …, t_i` (`tcGridStat`), stops
at the first batch end `t_j`, `j ≤ L`, where `|Ū| ≥ b`, or at `t_L`, and commits to arm `1` if
`Ū ≥ 0` there and to arm `2` otherwise (`tcState`). -/
noncomputable def tcOnGrid (b : ℝ) (g : TimeGrid) (L : ℕ) : DiscretePolicy (Fin 2) where
  grid := g
  rule i z := tcVec (tcState b L (tcGridStat g z.2) i)
  measurable_rule _ :=
    measurable_tcVec.comp ((measurable_tcState _ _ _).comp
      ((measurable_tcGridStat g).comp measurable_snd))
  rule_mem _ _ := tcVec_mem_simplex _

/-- **Known case**: the batched policy `tcBatched` of version 3 (uniform grid) is test-then-commit
on the uniform grid, testing until the batch end `⌊4SN⌋`. -/
lemma tcBatched_eq_tcOnGrid (b : ℝ) (S : ℝ≥0) (N : ℕ) (hN : 0 < N) :
    tcBatched b S N hN = tcOnGrid b (TimeGrid.uniform N hN) ⌊4 * (S : ℝ) * N⌋₊ :=
  rfl

/-- **Known case**: test-then-commit on a grid is a batched policy (Definition `def:batched`): the
rule of the cell `i` reads only the values of the observed path at the batch ends `t_1, …, t_i`. -/
lemma isBatched_tcOnGrid (b : ℝ) (g : TimeGrid) (L : ℕ) : (tcOnGrid b g L).IsBatched := by
  intro i
  have hi : (i : ℕ) < g.m := i.isLt
  set f : ℝ × (Fin i → Fin 2 → ℝ) → ℕ → ℝ := fun p j ↦
    if h : 1 ≤ j ∧ j ≤ i then (p.2 ⟨j - 1, by omega⟩ 0 - p.2 ⟨j - 1, by omega⟩ 1) / 2 else 0
    with hf
  have hfm : Measurable f := by
    refine Measurable.of_eval fun j ↦ ?_
    simp only [hf]
    split_ifs with h
    · have h0 : Measurable fun p : ℝ × (Fin i → Fin 2 → ℝ) ↦ p.2 ⟨j - 1, by omega⟩ 0 :=
        (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
      have h1 : Measurable fun p : ℝ × (Fin i → Fin 2 → ℝ) ↦ p.2 ⟨j - 1, by omega⟩ 1 :=
        (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
      exact (h0.sub h1).div_const 2
    · exact measurable_const
  refine ⟨fun p ↦ tcVec (tcState b L (f p) i),
    measurable_tcVec.comp ((measurable_tcState _ _ _).comp hfm), fun u x ↦ ?_⟩
  change tcVec (tcState b L (tcGridStat g x) i) = _
  congr 1
  refine tcState_congr _ _ _ fun k hk1 hk2 ↦ ?_
  have hkm : k ≤ g.m := by omega
  have hk : (⟨k - 1 + 1, by omega⟩ : Fin (g.m + 1)) = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
  simp only [tcGridStat, hkm, hf, hk1, hk2, and_self, ↓reduceDIte]
  rw [← hk]
  rfl

/-- The time `4S` as a point of `[0, 1]` (`Set.projIcc`: it is `4S` when `S ≤ 1/4`, as in the
paper). -/
noncomputable def tcEndTime (S : ℝ≥0) : I :=
  Set.projIcc 0 1 zero_le_one (4 * (S : ℝ))

/-- **Known case**: for `S ≤ 1/4`, `tcEndTime S` is the time `4S`. -/
lemma coe_tcEndTime (S : ℝ≥0) (hS : (S : ℝ) ≤ 1 / 4) : (tcEndTime S : ℝ) = 4 * S := by
  rw [tcEndTime, Set.projIcc_of_mem _ ⟨by positivity, by linarith⟩]

/-- The decision times of `TC_δ(b, S)`, `δ = 1/N` [INC-P001, Definition `def:K2-tc`, version 4]:
the multiples `j/N`, `0 ≤ j ≤ N`, of `δ` in `[0, 1]`, together with the time `4S`. -/
noncomputable def tcGridSet (S : ℝ≥0) (N : ℕ) : Finset I :=
  insert (tcEndTime S)
    ((Finset.range (N + 1)).image fun j : ℕ ↦ Set.projIcc 0 1 zero_le_one ((j : ℝ) / N))

lemma zero_mem_tcGridSet (S : ℝ≥0) (N : ℕ) : (0 : I) ∈ tcGridSet S N := by
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, by simp, ?_⟩)
  ext
  simp

lemma one_mem_tcGridSet (S : ℝ≥0) (N : ℕ) (hN : 0 < N) : (1 : I) ∈ tcGridSet S N := by
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨N, by simp, ?_⟩)
  ext
  simp [(Nat.cast_pos.mpr hN).ne']

/-- The **grid of `TC_δ(b, S)`**, `δ = 1/N` [INC-P001, Definition `def:K2-tc`, version 4]: the
times `j/N`, `j ≤ N`, and `4S`, in increasing order. When `4SN ∈ ℕ` it is the uniform grid
(`tcGrid_eq_uniform`); else the two batches adjacent to `4S` are shorter than `δ`. -/
noncomputable def tcGrid (S : ℝ≥0) (N : ℕ) (hN : 0 < N) : TimeGrid :=
  TimeGrid.ofFinset (tcGridSet S N) (zero_mem_tcGridSet S N) (one_mem_tcGridSet S N hN)

/-- The index of the batch end `4S` in the grid `tcGrid S N`: the number of its decision times
`< 4S`. -/
noncomputable def tcEndIndex (S : ℝ≥0) (N : ℕ) : ℕ :=
  ((tcGridSet S N).filter fun p ↦ p < tcEndTime S).card

/-- The batched policy **`TC_δ(b, S)`** of version 4 of the paper, `δ = 1/N` [INC-P001,
Definition `def:K2-tc`]: its decision times are the multiples of `δ` in `[0, 1]` together with
`4S` (`tcGrid`); on each cell the proportions are `(½, ½)` while the test goes on and the vertex
of the committed arm after it; the test reads `Ū` at the batch ends of clock `t_j/4 < S` and at
the clock `S` (the batch end `4S`, of index `tcEndIndex S N`), stops at the first one where
`|Ū| ≥ b`, or at the clock `S`, and commits to arm `1` if `Ū ≥ 0` and to arm `2` otherwise. -/
noncomputable def tcBatchedEnd (b : ℝ) (S : ℝ≥0) (N : ℕ) (hN : 0 < N) : DiscretePolicy (Fin 2) :=
  tcOnGrid b (tcGrid S N hN) (tcEndIndex S N)

/-- **Known case**: `TC_δ(b, S)` is a batched policy (the paper's remark after Definition
`def:K2-tc`). -/
lemma isBatched_tcBatchedEnd (b : ℝ) (S : ℝ≥0) (N : ℕ) (hN : 0 < N) :
    (tcBatchedEnd b S N hN).IsBatched :=
  isBatched_tcOnGrid _ _ _

/-- **Known case**: the time `4S` is a decision time of `TC_δ(b, S)`, for every `N ≥ 1`: the clock
`S` is always a batch end (the point of version 4 of Definition `def:K2-tc`). -/
lemma tcEndTime_mem_range_tcGrid (S : ℝ≥0) (N : ℕ) (hN : 0 < N) :
    tcEndTime S ∈ Set.range (tcGrid S N hN).t := by
  rw [tcGrid, TimeGrid.range_ofFinset_t]
  exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)

/-- **Known case**: the test of `TC_δ(b, S)` ends at the batch end `4S`: the decision time of
index `tcEndIndex S N` of `tcGrid S N` is `4S`. -/
lemma tcGrid_t_tcEndIndex (S : ℝ≥0) (N : ℕ) (hN : 0 < N) :
    ∃ hi : tcEndIndex S N < (tcGrid S N hN).m + 1,
      (tcGrid S N hN).t ⟨tcEndIndex S N, hi⟩ = tcEndTime S :=
  TimeGrid.ofFinset_t_card_filter_lt _ _ _ (Finset.mem_insert_self _ _)

/-- **Known case**: when `4SN ∈ ℕ` (and `S ≤ 1/4`), the time `4S` is already a multiple of
`δ = 1/N`, and the grid of `TC_δ(b, S)` is the uniform grid (the paper's remark after Definition
`def:K2-tc`). -/
lemma tcGrid_eq_uniform {S : ℝ≥0} (hS : (S : ℝ) ≤ 1 / 4) {N L : ℕ} (hN : 0 < N)
    (hL : (L : ℝ) = 4 * S * N) : tcGrid S N hN = TimeGrid.uniform N hN := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLN : L ≤ N := by
    have : (L : ℝ) ≤ N := by rw [hL]; nlinarith [S.coe_nonneg]
    exact_mod_cast this
  have hend : tcEndTime S = Set.projIcc 0 1 zero_le_one ((L : ℝ) / N) := by
    rw [tcEndTime, hL, mul_div_assoc, div_self hN'.ne', mul_one]
  refine TimeGrid.ofFinset_eq_of_range _ _ _ _ ?_
  rw [tcGridSet, Finset.insert_eq_of_mem (Finset.mem_image.mpr ⟨L, by simp; omega, hend.symm⟩)]
  ext x
  simp only [Set.mem_range, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨j, j.isLt, ?_⟩
    ext
    rw [Set.projIcc_of_mem _ ⟨by positivity, div_le_one_of_le₀
      (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt) hN'.le⟩]
    rfl
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    ext
    rw [Set.projIcc_of_mem _ ⟨by positivity, div_le_one_of_le₀
      (by exact_mod_cast Nat.lt_succ_iff.mp hj) hN'.le⟩]
    rfl

/-- **Known case**: when `4SN = L ∈ ℕ` (and `S ≤ 1/4`), the test of `TC_δ(b, S)` ends at the batch
end of index `L`. -/
lemma tcEndIndex_eq {S : ℝ≥0} (hS : (S : ℝ) ≤ 1 / 4) {N L : ℕ} (hN : 0 < N)
    (hL : (L : ℝ) = 4 * S * N) : tcEndIndex S N = L := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have key : ∀ g : TimeGrid, g = TimeGrid.uniform N hN → ∀ (k : ℕ) (hk : k < g.m + 1),
      g.t ⟨k, hk⟩ = tcEndTime S → k = L := by
    rintro g rfl k hk h
    have h' := congrArg Subtype.val h
    rw [coe_tcEndTime S hS] at h'
    change (k : ℝ) / N = 4 * S at h'
    rw [div_eq_iff hN'.ne', ← hL] at h'
    exact_mod_cast h'
  obtain ⟨hk, h⟩ := tcGrid_t_tcEndIndex S N hN
  exact key _ (tcGrid_eq_uniform hS hN hL) _ hk h

/-- **Known case**: when `4SN ∈ ℕ` (and `S ≤ 1/4`), the index of the batch end `4S` is `⌊4SN⌋`,
the end of the test of `tcBatched` (version 3). -/
lemma tcEndIndex_eq_floor {S : ℝ≥0} (hS : (S : ℝ) ≤ 1 / 4) {N L : ℕ} (hN : 0 < N)
    (hL : (L : ℝ) = 4 * S * N) : tcEndIndex S N = ⌊4 * (S : ℝ) * N⌋₊ := by
  rw [tcEndIndex_eq hS hN hL, ← hL, Nat.floor_natCast]

/-- **Known case**: when `4SN ∈ ℕ` (and `S ≤ 1/4`), `TC_δ(b, S)` of version 4 is the policy
`tcBatched` of version 3 (the paper's remark after Definition `def:K2-tc`: the time `4S` is already
a multiple of `δ`). -/
lemma tcBatchedEnd_eq_tcBatched (b : ℝ) {S : ℝ≥0} (hS : (S : ℝ) ≤ 1 / 4) {N L : ℕ} (hN : 0 < N)
    (hL : (L : ℝ) = 4 * S * N) : tcBatchedEnd b S N hN = tcBatched b S N hN := by
  rw [tcBatched_eq_tcOnGrid, tcBatchedEnd, tcGrid_eq_uniform hS hN hL,
    tcEndIndex_eq_floor hS hN hL]

/-- **Known case**: when `4SN ∈ ℕ` (and `S ≤ 1/4`), `TC_δ(b, S)` of version 4 and `tcBatched`
(version 3) have the same risk at every instance. -/
lemma risk_tcBatchedEnd_eq_risk_tcBatched {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Ω → ℝ) (Y : Ω → Fin 2 → C(ℝ≥0, ℝ)) (h : Fin 2 → ℝ) (b : ℝ) {S : ℝ≥0}
    (hS : (S : ℝ) ≤ 1 / 4) {N L : ℕ} (hN : 0 < N) (hL : (L : ℝ) = 4 * S * N) :
    (tcBatchedEnd b S N hN).risk P U Y h = (tcBatched b S N hN).risk P U Y h := by
  rw [tcBatchedEnd_eq_tcBatched b hS hN hL]

end TwoArm

end Incognita.StochasticBandits
