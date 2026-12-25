/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Benchmark
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # The sub-grid of the critical ends

The sub-grid of [INC-P014, Definition `def:subgrid`], for a window `ϑ` (`Grid.IsWindow`). It skips
the ends that are too close to the last kept end, but it keeps every end followed by a long batch
(a critical end). The construction is by recursion on the ranks in `g` of the kept ends.

## Main definitions

* `Grid.skipWidth g θ t`: the length `φ(t)`.
* `Grid.IsCritical g θ ℓ`: the end `t_ℓ` is critical.
* `Grid.farRank`, `Grid.criticalRank`, `Grid.keptStep`: the ranks of `u`, of `u'` and of the next
  kept end.
* `Grid.keptRank g θ k`, `Grid.subGrid g θ`: the rank in `g` of the kept end `t̃_k`, and the grid
  of the kept ends.

## Main statements

* `Grid.isFiner_subGrid`: the kept ends are ends of `g`.
* `Grid.add_skipWidth_le`: `t̃_{k+1} ≥ t̃_k + φ(t̃_k)`.
* `Grid.farRank_eq_endFrom`: the end `u` is the search `Grid.endFrom` of the thinned grids.
* `Grid.subGrid_eq_self`: if every end is critical, every end is kept.
-/

@[expose] public section

namespace Incognita.BatchedBandits.Grid

variable {K : ℕ} (g : Grid K) (θ : ℕ → ℝ)

/-- The length `φ(t) = (log t / 5) min(log t, ϑ_ℓ)`, where `ℓ` is the smallest rank with
`t_ℓ ≥ t / 2` [INC-P014, Definition `def:subgrid`]. The paper takes `t ≥ t_1`; then `ℓ ≥ 1`. -/
noncomputable def skipWidth (t : ℕ) : ℝ :=
  Real.log t / 5 * min (Real.log t) (θ (sInf {ℓ | t ≤ 2 * g.t ℓ}))

/-- The end `t_ℓ`, `ℓ ≥ 1`, is **critical** [INC-P014, Definition `def:subgrid`]:
`t_{ℓ+1} ≥ t_ℓ + φ(t_ℓ)`. -/
def IsCritical (ℓ : ℕ) : Prop := 1 ≤ ℓ ∧ (g.t ℓ : ℝ) + g.skipWidth θ (g.t ℓ) ≤ g.t (ℓ + 1)

/-- The rank of the end `u` of [INC-P014, Definition `def:subgrid`]: the smallest end after `t_m`
with `u ≥ t_m + φ(t_m)`. -/
noncomputable def farRank (m : ℕ) : ℕ :=
  sInf {j | m < j ∧ (g.t m : ℝ) + g.skipWidth θ (g.t m) ≤ g.t j}

/-- The rank of the end `u'` of [INC-P014, Definition `def:subgrid`]: the smallest critical end of
rank at least `i`. It is `0` if there is none. -/
noncomputable def criticalRank (i : ℕ) : ℕ := sInf {j | i ≤ j ∧ g.IsCritical θ j}

open Classical in
/-- The rank of the kept end that follows the kept end `t_m` [INC-P014, Definition `def:subgrid`]:
`u'` if it exists and `u' ≤ u + 2 φ(u)`, and `u` otherwise. -/
noncomputable def keptStep (m : ℕ) : ℕ :=
  if (∃ j, g.farRank θ m ≤ j ∧ g.IsCritical θ j) ∧
      (g.t (g.criticalRank θ (g.farRank θ m)) : ℝ) ≤
        g.t (g.farRank θ m) + 2 * g.skipWidth θ (g.t (g.farRank θ m))
  then g.criticalRank θ (g.farRank θ m) else g.farRank θ m

/-- The rank in `g` of the kept end `t̃_k` [INC-P014, Definition `def:subgrid`]: `t̃_1 = t_1`, and
`Grid.keptStep` gives the next one; the rank `0` is added for `t̃_0 = 0`. -/
noncomputable def keptRank : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => g.keptStep θ (keptRank (k + 1))

/-- The smallest end after `t_m` with `u ≥ t_m + φ(t_m)` exists. -/
lemma farRank_spec (m : ℕ) : m < g.farRank θ m ∧
    (g.t m : ℝ) + g.skipWidth θ (g.t m) ≤ g.t (g.farRank θ m) := by
  refine Nat.sInf_mem (s := {j | m < j ∧ (g.t m : ℝ) + g.skipWidth θ (g.t m) ≤ g.t j}) ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ((g.t m : ℝ) + g.skipWidth θ (g.t m))
  exact ⟨max N (m + 1), by simp, hN.trans (by exact_mod_cast (le_max_left _ _).trans (g.le_t _))⟩

/-- The next kept end is at least `u`. -/
lemma farRank_le_keptStep (m : ℕ) : g.farRank θ m ≤ g.keptStep θ m := by
  unfold keptStep
  split_ifs with h
  exacts [(Nat.sInf_mem (s := {j | g.farRank θ m ≤ j ∧ g.IsCritical θ j}) h.1).1, le_rfl]

lemma keptRank_strictMono : StrictMono (g.keptRank θ) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases k with _ | k
  exacts [Nat.zero_lt_one, (g.farRank_spec θ _).1.trans_le (g.farRank_le_keptStep θ _)]

/-- The **sub-grid** `(t̃_k)` [INC-P014, Definition `def:subgrid`], completed by `t̃_0 = 0`. The
paper's conditions (the ratios of `g` are bounded, `ϑ` is a window that tends to infinity) are
hypotheses of its properties. -/
noncomputable def subGrid : Grid K where
  t k := g.t (g.keptRank θ k)
  t_zero := g.t_zero
  strictMono := g.strictMono.comp (g.keptRank_strictMono θ)
  le_t_one := g.le_t_one

/-- **Witness**: the kept ends are ends of `g`, so that a learner batched on the sub-grid is batched
on `g` (`IsBatched.of_isFiner`). -/
lemma isFiner_subGrid : g.IsFiner (g.subGrid θ) := by
  rintro _ ⟨k, rfl⟩
  exact ⟨g.keptRank θ k, rfl⟩

/-- **Known case** (`t̃_1 = t_1`). -/
lemma subGrid_t_one : (g.subGrid θ).t 1 = g.t 1 := rfl

/-- **Known case** [INC-P014, Lemma `lem:subgrid`(i), first claim]:
`t̃_{k+1} ≥ t̃_k + φ(t̃_k)` for `k ≥ 1`. -/
lemma add_skipWidth_le {k : ℕ} (hk : 1 ≤ k) :
    ((g.subGrid θ).t k : ℝ) + g.skipWidth θ ((g.subGrid θ).t k) ≤ (g.subGrid θ).t (k + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (g.farRank_spec θ _).2.trans (g.t_le_t (g.farRank_le_keptStep θ _))

/-- **Known case** ("`φ(t) ≤ (log t)²`", after Definition `def:subgrid`). -/
lemma skipWidth_le (t : ℕ) : g.skipWidth θ t ≤ Real.log t ^ 2 := by
  have h : 0 ≤ Real.log t := Real.log_natCast_nonneg t
  calc g.skipWidth θ t ≤ Real.log t / 5 * Real.log t :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ ≤ Real.log t ^ 2 := by nlinarith [sq_nonneg (Real.log t)]

/-- **Relation to an existing notion**: when `φ(t_m) > 0`, the end `u` is the first end of `g` that
is at least `⌈t_m + φ(t_m)⌉`, the search `Grid.endFrom` of [INC-P014, Definition `def:thinned`]. -/
lemma farRank_eq_endFrom {m : ℕ} (hm : 0 < g.skipWidth θ (g.t m)) :
    g.t (g.farRank θ m) = g.endFrom ⌈(g.t m : ℝ) + g.skipWidth θ (g.t m)⌉₊ := by
  obtain ⟨h1, h2⟩ := g.farRank_spec θ m
  unfold endFrom
  congr 1
  refine ((Nat.find_eq_iff _).mpr ⟨⟨by omega, ?mem⟩, fun j hj hj' ↦ ?min⟩).symm
  case mem => exact_mod_cast Nat.ceil_le.mpr h2
  case min =>
    have h3 : (g.t m : ℝ) + g.skipWidth θ (g.t m) ≤ g.t j := (Nat.le_ceil _).trans hj'.2
    have h4 : (g.t m : ℝ) < g.t j := by linarith
    have h5 : g.farRank θ m ≤ j :=
      Nat.sInf_le ⟨g.strictMono.lt_iff_lt.mp (by exact_mod_cast h4), h3⟩
    omega

/-- **Known case**: if every end is critical, every end is kept. -/
lemma subGrid_eq_self (h : ∀ ℓ, 1 ≤ ℓ → g.IsCritical θ ℓ) : g.subGrid θ = g := by
  have hstep (m : ℕ) (hm : 1 ≤ m) : g.keptStep θ m = m + 1 := by
    have h1 : g.farRank θ m = m + 1 :=
      le_antisymm (Nat.sInf_le ⟨m.lt_succ_self, (h m hm).2⟩) (g.farRank_spec θ m).1
    have h2 : g.criticalRank θ (m + 1) = m + 1 := le_antisymm
      (Nat.sInf_le ⟨le_rfl, h _ (by omega)⟩)
      (Nat.sInf_mem (s := {j | m + 1 ≤ j ∧ g.IsCritical θ j}) ⟨m + 1, le_rfl, h _ (by omega)⟩).1
    unfold keptStep
    rw [h1, h2, ite_self]
  have hrank (k : ℕ) : g.keptRank θ (k + 1) = k + 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [keptRank, ih, hstep _ (by omega)]
  refine eq_of_forall_one_le_t_eq fun j hj ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact congrArg g.t (hrank j)

end Incognita.BatchedBandits.Grid
