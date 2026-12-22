/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmBayesChange
public import Incognita.P001.TwoArmLipschitzBatched
public import Incognita.P001.TwoArmRelaxPath
public import Incognita.StochasticBandits.TwoArmPolicies

/-! # P001, `lem:K2-dp`, Step 1: the lattice path of a policy of `Π_ε`

A policy of the class `Π_ε` of [INC-P001, Definition `def:K2-rec`] (`TwoArm.IsLatticePolicy n`,
`ε = 1/n`) is at a lattice point `(aε, bε)`, `a, b ≥ 1`, `a + b = i + 1`, at each decision time
`t_i`, `i ≥ 1` (`exists_latticePoint`), and leaves it by a block on one arm. It reads the paths only
through the values of `Ū = U^0` at the lattice points it visits: two families of paths with the same
values of `Ū` at the lattice points `≤ (aε, bε)` give the same run up to a visit of `(aε, bε)`,
the decision there included (`latticeRun_congr`). Three consequences:

* the run does not depend on the common mean `m` of the instance (Step 1 of the paper's proof),
  since `Ū` does not (`statU_drift_eq`);
* the visits of `(aε, bε)` and the decision there are in the σ-field `𝒦_o`, `o = (aε, bε)`, of the
  data observed up to `o` (`measurableSet_obsSigma_latticeStep`), as Cameron–Martin needs;
* they are in `σ(N(p) : p ≤ o, t(p) > 0)` (`measurableSet_noise_of_congr`), as the change of density
  `setLIntegral_exp_diff_eq` and the backward induction need: from the noises `N(p)`, `p ≤ o`, one
  rebuilds the paths up to `o` with the common drift `y_2(o_2)/o_2` removed, which have the same
  statistic `Ū`.

## Main statements

* `Incognita.P001.exists_latticePoint`, `Incognita.P001.latticeAlloc_succ`: the lattice path.
* `Incognita.P001.latticeRun_congr`: the run reads only `Ū` at the visited points.
* `Incognita.P001.measurableSet_noise_of_congr`,
  `Incognita.P001.measurableSet_obsSigma_latticeStep`: the σ-fields of a step.
* `Incognita.P001.alloc_one_eq_sum_indicator`: the time spent on an arm counts its blocks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.TwoArm

section Path

variable {n : ℕ} {π : DiscretePolicy (Fin 2)}

/-- The decision times of a policy of `Π_ε`: `t_i = (i + 1)ε` for `1 ≤ i ≤ n - 1`. -/
lemma latticeTime_eq (hπ : IsLatticePolicy n π) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ π.grid.m) :
    π.grid.time i = ((i : ℝ) + 1) / n := by
  rw [time_eq _ hi, hπ.2.2.1]
  simp [show i ≠ 0 by omega]

/-- The proportions of a policy of `Π_ε` on the later cells: the vertex of one arm. -/
lemma latticeProps_eq (hπ : IsLatticePolicy n π) (u : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)) {i : ℕ}
    (h1 : 1 ≤ i) (hi : i < π.grid.m) :
    π.props u y i = Pi.single 0 1 ∨ π.props u y i = Pi.single 1 1 := by
  obtain ⟨-, -, -, f, -, hf⟩ := hπ
  have := (hf u y).2 ⟨i, hi⟩ h1
  simp only at this
  rw [this]
  generalize f _ _ = k
  fin_cases k <;> simp

/-- At `t_1 = 2ε` the allocation is `(ε, ε)`. -/
lemma latticeAlloc_one (hπ : IsLatticePolicy n π) (hm : 1 ≤ π.grid.m) (u : ℝ)
    (y : Fin 2 → C(ℝ≥0, ℝ)) :
    π.allocFrom (π.props u y) π.grid.m (π.grid.time 1) =
      ![((1 : ℕ) : ℝ) / n, ((1 : ℕ) : ℝ) / n] := by
  obtain ⟨-, -, -, f, -, hf⟩ := id hπ
  ext k
  rw [allocFrom_time_of_balanced π.grid π rfl _ hm fun j hj ↦ by
    rw [Nat.lt_one_iff.1 hj, (hf u y).1], latticeTime_eq hπ le_rfl hm]
  fin_cases k <;> simp <;> ring

/-- A block on the arm `l` moves the lattice point by `ε e_l`. -/
lemma latticeAlloc_succ (hπ : IsLatticePolicy n π) (u : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)) {i : ℕ}
    (h1 : 1 ≤ i) (hi : i < π.grid.m) :
    π.allocFrom (π.props u y) π.grid.m (π.grid.time (i + 1)) =
      π.allocFrom (π.props u y) π.grid.m (π.grid.time i) + (1 / n : ℝ) • π.props u y i := by
  rw [allocFrom_eq_of_mem_cell π _ hi (time_mono _ i.le_succ) le_rfl,
    allocFrom_of_le π _ hi.le le_rfl, latticeTime_eq hπ (by omega) hi, latticeTime_eq hπ h1 hi.le]
  congr 2
  push_cast
  ring

/-- **The lattice path**: at the decision time `t_i`, `1 ≤ i ≤ n - 1`, the allocation of a policy of
`Π_ε` is a lattice point `(aε, bε)` with `a, b ≥ 1` and `a + b = i + 1`. -/
lemma exists_latticePoint (hπ : IsLatticePolicy n π) (u : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)) {i : ℕ}
    (h1 : 1 ≤ i) (hi : i ≤ π.grid.m) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = i + 1 ∧
      π.allocFrom (π.props u y) π.grid.m (π.grid.time i) = ![(a : ℝ) / n, (b : ℝ) / n] := by
  induction i, h1 using Nat.le_induction with
  | base => exact ⟨1, 1, le_rfl, le_rfl, rfl, latticeAlloc_one hπ hi u y⟩
  | succ i h1 ih =>
    obtain ⟨a, b, ha, hb, hab, h⟩ := ih (by omega)
    rcases latticeProps_eq hπ u y h1 hi with hp | hp
    · refine ⟨a + 1, b, by omega, hb, by omega, ?_⟩
      rw [latticeAlloc_succ hπ u y h1 hi, h, hp]
      ext k; fin_cases k <;> simp; ring
    · refine ⟨a, b + 1, ha, by omega, by omega, ?_⟩
      rw [latticeAlloc_succ hπ u y h1 hi, h, hp]
      ext k; fin_cases k <;> simp; ring

/-- A lattice point determines its coordinates. -/
lemma latticePoint_inj (hn : 0 < n) {a b a' b' : ℕ}
    (h : (![(a : ℝ) / n, (b : ℝ) / n] : Fin 2 → ℝ) = ![(a' : ℝ) / n, (b' : ℝ) / n]) :
    a = a' ∧ b = b' := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨by exact_mod_cast (div_left_inj₀ hn').1 h0, by exact_mod_cast (div_left_inj₀ hn').1 h1⟩

/-- The statistic read at a visit of `(aε, bε)` is `Ū(aε, bε)`. -/
lemma decisionStat_eq (u : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)) {i a b : ℕ} (hi : i ≤ π.grid.m)
    (h : π.allocFrom (π.props u y) π.grid.m (π.grid.time i) = ![(a : ℝ) / n, (b : ℝ) / n]) :
    decisionStat π u y ⟨i, by omega⟩ = statU 0 ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] y := by
  have hal : π.alloc u y (π.grid.t ⟨i, by omega⟩) = ![(a : ℝ) / n, (b : ℝ) / n] := by
    rw [← h, time_eq _ hi]
    rfl
  rw [decisionStat, hal]
  congr 1
  ext k
  fin_cases k <;> simp [div_nonneg]

/-- **The run reads only `Ū` at the visited lattice points** [INC-P001, Lemma `lem:K2-dp`, Step 1]:
if the paths `y` and `y'` have the same values of `Ū` at the lattice points `(a'ε, b'ε)`,
`1 ≤ a' ≤ a`, `1 ≤ b' ≤ b`, and the policy run on `y` is at `(aε, bε)` at `t_i`, then run on `y'` it
is there too, after the same decisions, and it takes the same decision there. -/
lemma latticeRun_congr (hπ : IsLatticePolicy n π) (hn : 0 < n) (u : ℝ)
    {y y' : Fin 2 → C(ℝ≥0, ℝ)} {i a b : ℕ} (hi : i ≤ π.grid.m)
    (hy : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' ≤ a → b' ≤ b →
      statU 0 ![(a' : ℝ≥0) / n, (b' : ℝ≥0) / n] y' = statU 0 ![(a' : ℝ≥0) / n, (b' : ℝ≥0) / n] y)
    (h : π.allocFrom (π.props u y) π.grid.m (π.grid.time i) = ![(a : ℝ) / n, (b : ℝ) / n]) :
    π.allocFrom (π.props u y') π.grid.m (π.grid.time i) = ![(a : ℝ) / n, (b : ℝ) / n] ∧
      π.props u y' i = π.props u y i := by
  obtain ⟨-, -, -, f, -, hf⟩ := id hπ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the allocations agree when the earlier proportions do
  have halloc : ∀ j ≤ i, (∀ j' < j, π.props u y' j' = π.props u y j') →
      π.allocFrom (π.props u y') π.grid.m (π.grid.time j) =
        π.allocFrom (π.props u y) π.grid.m (π.grid.time j) := fun j hj hp ↦ by
    rw [allocFrom_of_le π _ (hj.trans hi) le_rfl, allocFrom_of_le π _ (hj.trans hi) le_rfl,
      allocFrom_congr π hp]
  -- hence so do the statistics
  have hstat : ∀ j, 1 ≤ j → ∀ _hj : j ≤ i, (∀ j' < j, π.props u y' j' = π.props u y j') →
      decisionStat π u y' ⟨j, by omega⟩ = decisionStat π u y ⟨j, by omega⟩ := by
    intro j hj1 hj hp
    obtain ⟨a', b', ha', hb', -, he⟩ := exists_latticePoint hπ u y hj1 (hj.trans hi)
    have hle : ∀ k, π.allocFrom (π.props u y) π.grid.m (π.grid.time j) k ≤
        π.allocFrom (π.props u y) π.grid.m (π.grid.time i) k := fun k ↦
      allocFrom_mono π (fun l _ ↦ props_nonneg π u y l k) (time_mono _ hj)
    rw [he, h] at hle
    have h0 := hle 0
    have h1' := hle 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
    rw [decisionStat_eq u y (hj.trans hi) he,
      decisionStat_eq u y' (hj.trans hi) ((halloc j hj hp).trans he)]
    exact hy a' b' ha' hb' (by exact_mod_cast (div_le_div_iff_of_pos_right hn').1 h0)
      (by exact_mod_cast (div_le_div_iff_of_pos_right hn').1 h1')
  -- hence so do the proportions
  have hprops : ∀ j ≤ i, π.props u y' j = π.props u y j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [(hf u y').1, (hf u y).1]
      rcases lt_or_ge j π.grid.m with hjm | hjm
      · rw [(hf u y').2 ⟨j, hjm⟩ hj1, (hf u y).2 ⟨j, hjm⟩ hj1]
        congr 3
        ext l
        exact hstat (l + 1) (by omega) (by have := l.isLt; simp only at this; omega) fun j' hj' ↦
          ih j' (by have := l.isLt; simp only at this; omega)
            (by have := l.isLt; simp only at this; omega)
      · simp only [DiscretePolicy.props]
        rw [propsUpTo_eq_zero π u y' _ j hjm, propsUpTo_eq_zero π u y _ j hjm]
  exact ⟨(halloc i le_rfl fun j hj ↦ hprops j hj.le).trans h, hprops i le_rfl⟩

/-- The event of a visit of `(aε, bε)` followed by a block on `l` only depends on the values of
`Ū` at the lattice points `≤ (aε, bε)`. -/
lemma latticeStep_congr (hπ : IsLatticePolicy n π) (hn : 0 < n) (u : ℝ) {a b : ℕ}
    (hab : 2 ≤ a + b) (habn : a + b ≤ n) (l : Fin 2) {y y' : Fin 2 → C(ℝ≥0, ℝ)}
    (hy : ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → a' ≤ a → b' ≤ b →
      statU 0 ![(a' : ℝ≥0) / n, (b' : ℝ≥0) / n] y' =
        statU 0 ![(a' : ℝ≥0) / n, (b' : ℝ≥0) / n] y) :
    (π.allocFrom (π.props u y') π.grid.m (π.grid.time (a + b - 1)) =
        ![(a : ℝ) / n, (b : ℝ) / n] ∧ π.props u y' (a + b - 1) = Pi.single l 1) ↔
      (π.allocFrom (π.props u y) π.grid.m (π.grid.time (a + b - 1)) =
        ![(a : ℝ) / n, (b : ℝ) / n] ∧ π.props u y (a + b - 1) = Pi.single l 1) := by
  have hm := hπ.2.1
  constructor
  · rintro ⟨h, hp⟩
    have := latticeRun_congr hπ hn u (by omega)
      (fun a' b' h1 h2 h3 h4 ↦ (hy a' b' h1 h2 h3 h4).symm) h
    exact ⟨this.1, this.2.trans hp⟩
  · rintro ⟨h, hp⟩
    have := latticeRun_congr hπ hn u (by omega) hy h
    exact ⟨this.1, this.2.trans hp⟩

/-- The visit of `(aε, bε)` followed by a block on `l` is a Borel event of the data. -/
lemma measurableSet_latticeStep (π : DiscretePolicy (Fin 2)) (s : ℝ) (i : ℕ) (c c' : Fin 2 → ℝ) :
    MeasurableSet {x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) |
      π.allocFrom (π.props x.1 x.2) π.grid.m s = c ∧ π.props x.1 x.2 i = c'} := by
  have hp : Measurable fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦ π.props x.1 x.2 :=
    π.measurable_propsUpTo _
  exact ((Measurable.of_eval fun k ↦ (π.measurable_allocFrom_apply _ s k).comp hp)
    (measurableSet_singleton c)).inter (((measurable_pi_apply i).comp hp)
      (measurableSet_singleton c'))

/-- **The visits of a diagonal are the steps from the previous one**: for `3 ≤ a + b ≤ n`, the path
is at `(aε, bε)` iff it was at `((a-1)ε, bε)` and pulled arm `1`, or at `(aε, (b-1)ε)` and pulled
arm `2`. -/
lemma latticeVisit_iff (hπ : IsLatticePolicy n π) (u : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)) {a b : ℕ}
    (h3 : 3 ≤ a + b) (habn : a + b ≤ n) :
    ((1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ n) ∧
      π.allocFrom (π.props u y) π.grid.m (π.grid.time (a + b - 1)) = ![(a : ℝ) / n, (b : ℝ) / n]) ↔
    ((1 ≤ a - 1 ∧ 1 ≤ b ∧ a - 1 + b < n) ∧
      π.allocFrom (π.props u y) π.grid.m (π.grid.time (a - 1 + b - 1)) =
        ![((a - 1 : ℕ) : ℝ) / n, (b : ℝ) / n] ∧ π.props u y (a - 1 + b - 1) = Pi.single 0 1) ∨
    ((1 ≤ a ∧ 1 ≤ b - 1 ∧ a + (b - 1) < n) ∧
      π.allocFrom (π.props u y) π.grid.m (π.grid.time (a + (b - 1) - 1)) =
        ![(a : ℝ) / n, ((b - 1 : ℕ) : ℝ) / n] ∧ π.props u y (a + (b - 1) - 1) = Pi.single 1 1) := by
  have hm := hπ.2.1
  have e0 : ∀ a' b' : ℕ, (![(a' : ℝ) / n, (b' : ℝ) / n] : Fin 2 → ℝ) + (1 / n : ℝ) • Pi.single 0 1 =
      ![((a' + 1 : ℕ) : ℝ) / n, (b' : ℝ) / n] := fun a' b' ↦ by
    ext k; fin_cases k <;> simp; ring
  have e1 : ∀ a' b' : ℕ, (![(a' : ℝ) / n, (b' : ℝ) / n] : Fin 2 → ℝ) + (1 / n : ℝ) • Pi.single 1 1 =
      ![(a' : ℝ) / n, ((b' + 1 : ℕ) : ℝ) / n] := fun a' b' ↦ by
    ext k; fin_cases k <;> simp; ring
  constructor
  · rintro ⟨⟨ha, hb, -⟩, h⟩
    obtain ⟨a', b', ha', hb', hab, he⟩ :=
      exists_latticePoint hπ u y (i := a + b - 2) (by omega) (by omega)
    have hs := latticeAlloc_succ hπ u y (i := a + b - 2) (by omega) (by omega)
    rw [show a + b - 2 + 1 = a + b - 1 by omega, h, he] at hs
    rcases latticeProps_eq hπ u y (i := a + b - 2) (by omega) (by omega) with hp | hp
    · rw [hp, e0] at hs
      obtain ⟨rfl, rfl⟩ := latticePoint_inj (by omega) hs
      refine Or.inl ⟨by omega, ?_⟩
      rw [show a' + 1 - 1 + b - 1 = a' + 1 + b - 2 by omega]
      exact ⟨he, hp⟩
    · rw [hp, e1] at hs
      obtain ⟨rfl, rfl⟩ := latticePoint_inj (by omega) hs
      refine Or.inr ⟨by omega, ?_⟩
      rw [show a + (b' + 1 - 1) - 1 = a + (b' + 1) - 2 by omega]
      exact ⟨he, hp⟩
  · rintro (⟨⟨ha, hb, hab⟩, he, hp⟩ | ⟨⟨ha, hb, hab⟩, he, hp⟩)
    · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel] at he hp
      rw [show c + 1 + b - 1 = c + b - 1 + 1 by omega,
        latticeAlloc_succ hπ u y (by omega) (by omega), he, hp, e0]
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel] at he hp
      rw [show a + (c + 1) - 1 = a + c - 1 + 1 by omega,
        latticeAlloc_succ hπ u y (by omega) (by omega), he, hp, e1]

end Path

section Sigma

/-- `Ū(p)` is the noise `N(p)` of the same paths at a lattice point `p ≠ 0`. -/
lemma statU_lattice_eq_noiseStat {n : ℕ} (hn : 0 < n) {a b : ℕ} (ha : 1 ≤ a)
    (y : Fin 2 → C(ℝ≥0, ℝ)) :
    statU 0 ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] y = noiseStat ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] y := by
  refine (noiseStat_eq_statU_zero _ _ (ne_of_gt ?_)).symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_div, NNReal.coe_natCast]
  positivity

/-- **An event that reads only `Ū` up to `o` is in `σ(N(p) : p ≤ o, t(p) > 0)`**: let `E` be a Borel
event of the paths that does not change between paths with the same noises `N(p)`, `p ≤ o`,
`t(p) > 0`. Removing from the paths the common drift `y_2(o_2)/o_2` and stopping them at `o` does
not change these noises, and the paths obtained are functions of them. -/
lemma measurableSet_noise_of_congr {Ω : Type*} (Y : Ω → Fin 2 → C(ℝ≥0, ℝ)) {o : Fin 2 → ℝ≥0}
    (h0 : 0 < o 0) (h1 : 0 < o 1) {E : Set (Fin 2 → C(ℝ≥0, ℝ))} (hE : MeasurableSet E)
    (hcongr : ∀ y y' : Fin 2 → C(ℝ≥0, ℝ), (∀ p ≤ o, 0 < (p 0 : ℝ) + p 1 →
      noiseStat p y' = noiseStat p y) → (y' ∈ E ↔ y ∈ E)) :
    MeasurableSet[⨆ (p : Fin 2 → ℝ≥0) (_ : p ≤ o ∧ 0 < (p 0 : ℝ) + p 1),
      MeasurableSpace.comap (fun ω ↦ noiseStat p (Y ω)) inferInstance] (Y ⁻¹' E) := by
  have h0' : (0 : ℝ) < o 0 := h0
  have h1' : (0 : ℝ) < o 1 := h1
  set z : (Fin 2 → C(ℝ≥0, ℝ)) → Fin 2 → C(ℝ≥0, ℝ) := fun y k ↦
    ⟨fun s ↦ y k (min s (o k)) - ((min s (o k) : ℝ≥0) : ℝ) * (y 1 (o 1) / o 1), by fun_prop⟩ with hz
  have hpre : Y ⁻¹' E = (fun ω ↦ z (Y ω)) ⁻¹' E := by
    ext ω
    refine (hcongr (Y ω) (z (Y ω)) fun p hp ht ↦ ?_).symm
    simp only [noiseStat, hz, ContinuousMap.coe_mk, min_eq_left (hp 0), min_eq_left (hp 1)]
    ring
  rw [hpre]
  set 𝒢 : MeasurableSpace Ω := ⨆ (p : Fin 2 → ℝ≥0) (_ : p ≤ o ∧ 0 < (p 0 : ℝ) + p 1),
    MeasurableSpace.comap (fun ω ↦ noiseStat p (Y ω)) inferInstance
  have hN : ∀ p : Fin 2 → ℝ≥0, p ≤ o → 0 < (p 0 : ℝ) + p 1 →
      Measurable[𝒢] fun ω ↦ noiseStat p (Y ω) := fun p hp ht ↦
    Measurable.of_comap_le (le_iSup₂_of_le (f := fun p (_ : p ≤ o ∧ 0 < (p 0 : ℝ) + p 1) ↦
      MeasurableSpace.comap (fun ω ↦ noiseStat p (Y ω)) inferInstance) p ⟨hp, ht⟩ le_rfl)
  refine measurable_pi_continuousMap_of_eval (fun k s ↦ ?_) hE
  fin_cases k
  · set r : ℝ≥0 := min s (o 0) with hr
    have e : (fun ω ↦ z (Y ω) 0 s) = fun ω ↦
        noiseStat ![r, o 1] (Y ω) * (((r : ℝ) + o 1) / o 1) := by
      ext ω
      have : (r : ℝ) + o 1 ≠ 0 := by positivity
      simp only [hz, noiseStat, ContinuousMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← hr]
      field_simp
    change Measurable[𝒢] fun ω ↦ z (Y ω) 0 s
    rw [e]
    refine (hN ![r, o 1] (Fin.forall_fin_two.2 ⟨min_le_right _ _, le_rfl⟩) ?_).mul_const _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    positivity
  · set r : ℝ≥0 := min s (o 1) with hr
    have e : (fun ω ↦ z (Y ω) 1 s) = fun ω ↦
        noiseStat o (Y ω) * ((r : ℝ) / o 1 * (((o 0 : ℝ) + o 1) / o 0)) -
          noiseStat ![o 0, r] (Y ω) * (((o 0 : ℝ) + r) / o 0) := by
      ext ω
      have h2 : (o 0 : ℝ) + r ≠ 0 := by positivity
      have h3 : (o 0 : ℝ) + o 1 ≠ 0 := by positivity
      simp only [hz, noiseStat, ContinuousMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← hr]
      field_simp
      ring
    change Measurable[𝒢] fun ω ↦ z (Y ω) 1 s
    rw [e]
    refine ((hN _ le_rfl (by positivity)).mul_const _).sub
      ((hN ![o 0, r] (Fin.forall_fin_two.2 ⟨le_rfl, min_le_right _ _⟩) ?_).mul_const _)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    positivity

variable {n : ℕ} {π : DiscretePolicy (Fin 2)}

/-- The lattice points `≤ (aε, bε)`. -/
lemma latticePoint_le {a b a' b' : ℕ} (ha : a' ≤ a) (hb : b' ≤ b) :
    (![(a' : ℝ≥0) / n, (b' : ℝ≥0) / n] : Fin 2 → ℝ≥0) ≤ ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] :=
  Fin.forall_fin_two.2 ⟨by simp only [Matrix.cons_val_zero]; gcongr,
    by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; gcongr⟩

/-- **A step of the lattice path is in `𝒦_o`**, `o = (aε, bε)`: the visit of `(aε, bε)` followed by
a block on the arm `l`, for the randomization `u`. -/
lemma measurableSet_obsSigma_latticeStep (hπ : IsLatticePolicy n π) (hn : 0 < n) (u : ℝ) {a b : ℕ}
    (hab : 2 ≤ a + b) (habn : a + b ≤ n) (l : Fin 2) :
    MeasurableSet[obsSigma ![(a : ℝ≥0) / n, (b : ℝ≥0) / n]] {x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) |
      π.allocFrom (π.props u x.2) π.grid.m (π.grid.time (a + b - 1)) =
        ![(a : ℝ) / n, (b : ℝ) / n] ∧ π.props u x.2 (a + b - 1) = Pi.single l 1} := by
  refine measurableSet_obsSigma_of_stop ((measurable_const.prodMk measurable_snd)
    (measurableSet_latticeStep π _ _ _ _)) fun x ↦ ?_
  refine (latticeStep_congr hπ hn u hab habn l fun a' b' _ _ ha hb ↦ ?_).symm
  have hle := latticePoint_le (n := n) ha hb
  simp only [statU, ContinuousMap.coe_mk, min_eq_left (hle 0), min_eq_left (hle 1)]

/-- **A step of the lattice path is in `σ(N(p) : p ≤ o, t(p) > 0)`**, `o = (aε, bε)`. -/
lemma measurableSet_noise_latticeStep (hπ : IsLatticePolicy n π) (hn : 0 < n) (u : ℝ) {Ω : Type*}
    (Y : Ω → Fin 2 → C(ℝ≥0, ℝ)) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habn : a + b ≤ n)
    (l : Fin 2) :
    MeasurableSet[⨆ (p : Fin 2 → ℝ≥0) (_ : p ≤ ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] ∧
        0 < (p 0 : ℝ) + p 1), MeasurableSpace.comap (fun ω ↦ noiseStat p (Y ω)) inferInstance]
      {ω | π.allocFrom (π.props u (Y ω)) π.grid.m (π.grid.time (a + b - 1)) =
        ![(a : ℝ) / n, (b : ℝ) / n] ∧ π.props u (Y ω) (a + b - 1) = Pi.single l 1} := by
  have hn' : (0 : ℝ≥0) < n := by exact_mod_cast hn
  have ha' : (0 : ℝ≥0) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ≥0) < b := by exact_mod_cast hb
  refine measurableSet_noise_of_congr Y (o := ![(a : ℝ≥0) / n, (b : ℝ≥0) / n])
    (E := {y | π.allocFrom (π.props u y) π.grid.m (π.grid.time (a + b - 1)) =
        ![(a : ℝ) / n, (b : ℝ) / n] ∧ π.props u y (a + b - 1) = Pi.single l 1})
    (by simpa using div_pos ha' hn') (by simpa using div_pos hb' hn')
    ((measurable_const.prodMk measurable_id) (measurableSet_latticeStep π _ _ _ _))
    fun y y' hy ↦ latticeStep_congr hπ hn u (by omega) habn l fun a' b' h1 h2 h3 h4 ↦ ?_
  rw [statU_lattice_eq_noiseStat hn h1, statU_lattice_eq_noiseStat hn h1]
  refine hy _ (latticePoint_le h3 h4) ?_
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_div, NNReal.coe_natCast]
  positivity

end Sigma

section Count

variable {n : ℕ} {π : DiscretePolicy (Fin 2)}

/-- **The time spent on an arm counts its blocks** [INC-P001, Lemma `lem:K2-dp`, Step 3]:
`τ_l(1) = ε + ∑_{2 ≤ j < n} ∑_{a ≤ j} ε 1{visit of (aε, (j-a)ε), then a block on l}`. -/
lemma alloc_one_eq_sum_indicator (hπ : IsLatticePolicy n π) (hn : 2 ≤ n) (u : ℝ)
    (y : Fin 2 → C(ℝ≥0, ℝ)) (l : Fin 2) :
    π.alloc u y 1 l = 1 / n + ∑ j ∈ Finset.Ico 2 n, ∑ a ∈ Finset.range (j + 1),
      {y | (1 ≤ a ∧ 1 ≤ j - a ∧ a + (j - a) < n) ∧
        π.allocFrom (π.props u y) π.grid.m (π.grid.time (a + (j - a) - 1)) =
          ![(a : ℝ) / n, ((j - a : ℕ) : ℝ) / n] ∧
        π.props u y (a + (j - a) - 1) = Pi.single l 1}.indicator (fun _ ↦ (1 / n : ℝ)) y := by
  have hm := hπ.2.1
  -- the allocation at `t_k` counts the blocks before `t_k`
  have hsum : ∀ k, 1 ≤ k → k ≤ π.grid.m →
      π.allocFrom (π.props u y) π.grid.m (π.grid.time k) l =
        1 / n + ∑ j ∈ Finset.Ico 2 (k + 1), 1 / n * π.props u y (j - 1) l := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h
      rw [latticeAlloc_one hπ h]
      fin_cases l <;> simp
    | succ k hk ih =>
      intro h
      rw [latticeAlloc_succ hπ u y hk h, Finset.sum_Ico_succ_top (by omega), ← add_assoc,
        ← ih (by omega)]
      simp
  have h1 : π.alloc u y 1 l = π.allocFrom (π.props u y) π.grid.m (π.grid.time π.grid.m) l := by
    rw [time_m]; rfl
  rw [h1, hsum _ (by omega) le_rfl, hm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj2, hjn⟩ := Finset.mem_Ico.1 hj
  obtain ⟨a, b, ha, hb, hab, he⟩ := exists_latticePoint hπ u y (i := j - 1) (by omega) (by omega)
  have hb' : j - a = b := by omega
  rw [Finset.sum_eq_single a]
  · rcases latticeProps_eq hπ u y (i := j - 1) (by omega) (by omega) with hp | hp <;>
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hb', show a + b = j by omega, he, hp, ha,
        hb, hjn, true_and]
      fin_cases l <;> simp [Pi.single_left_inj one_ne_zero]
  · intro a' ha' hne
    refine Set.indicator_of_notMem (fun hmem ↦ hne ?_) _
    have h2 := hmem.2.1
    rw [show a' + (j - a') - 1 = j - 1 by have := Finset.mem_range.1 ha'; omega, he] at h2
    exact (latticePoint_inj (by omega) h2).1.symm
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

end Count

end Incognita.P001
