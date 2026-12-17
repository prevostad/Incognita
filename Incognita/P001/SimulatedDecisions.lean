/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.DiscreteCellLaw
public import Incognita.P001.EmbedGaussian
public import Incognita.P001.Staircase
public import Incognita.StochasticBandits.LimitGameSim
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # P001, `lem:simW`, Step 2: the decisions of the discretized simulated policy are Borel

Step 2 of the proof of [INC-P001, Lemma `lem:simW`] (frozen as `simulated_isLimitPolicy`). On the
uniform grid `(i 2^{-m})_i`, the discretized simulated policy gives the cell `i` to the arm `κ_i`
that the staircase path `Γ(A, ℓ^m)` runs at `t_i`. That arm is the arm of the first round that is
not complete at the own times `o = Γ(A, ℓ^m)(t_i)` (`ϱ^k_{N_k(n)+1} ≤ o_k` fails), and this file
shows that it is, almost surely, a Borel function of `U` and of the path observed up to `t_i`: the
completion events and the rewards of the complete rounds are `𝒢^k_{o_k}`-measurable (`ϱ^k_j` is a
`𝒢^k`-stopping time, `Y_k` has continuous paths), the learner only reads the rewards already
pulled, Doob–Dynkin (`Measurable.exists_eq_measurable_comp`) factors the arm through
`(U, (Y_k(v ∧ o_k))_{k, v})`, and these stopped paths are values of the observed path.

The rest of the proof of `lem:simW` (Steps 1, 3, 4, and the realization of the decisions by a
discrete policy) is the draft `Exploration/P001/SimulatedPolicy.lean`, which has no `sorry` left.

## Main statements

* `action_eq_of_eq_pulled`: in LML's array model, the actions and the pull counts up to the round
  `n` only read the rewards already pulled (from LML's `Bandits.ArrayModel.hist_congr`).
* `allocFrom_eq_staircase`, `staircase_eq_allocFrom_cells`: when the rounds start and end on the
  grid, the allocation of the cell arms is the staircase path.
* `sum_range_lengths_eq`, `findGreatest_first_incomplete`: telescoping of the round lengths; the
  arm of the staircase path at `t_i` is the arm of the first incomplete round.
* `armFiltration_le_comap_stop`: `𝒢^k_{o_k} ≤ σ(U, (Y_j(v ∧ o_j))_{j, v})`.
* `exists_measurable_arm_first_incomplete`: the arm of the first incomplete round is
  `g(U, (Y_k(v ∧ o_k))_{k, v})` for a Borel `g`.
* `exists_measurable_stop_of_obsFrom`: the stopped arm paths are a Borel function of the observed
  path.
* `exists_decisions_round`: the decisions `κ_i` are Borel functions of `U` and of the path observed
  up to `t_i`, almost surely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Pulled

variable {α : Type*} [DecidableEq α] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]

/-- The actions and the pull counts up to the round `n` only read the rewards already pulled. -/
lemma action_eq_of_eq_pulled (alg : Learning.Algorithm Unit α ℝ) (u : ℕ → I) (Z Z' : ℕ → α → ℝ)
    (n : ℕ) (h : ∀ k j, j < Learning.pullCount (Bandits.ArrayModel.action alg) k n (u, Z) →
      Z j k = Z' j k) :
    Bandits.ArrayModel.action alg n (u, Z) = Bandits.ArrayModel.action alg n (u, Z') ∧
      ∀ k, Learning.pullCount (Bandits.ArrayModel.action alg) k n (u, Z) =
        Learning.pullCount (Bandits.ArrayModel.action alg) k n (u, Z') := by
  have hh := Bandits.ArrayModel.hist_congr alg n (ω := (u, Z)) (ω' := (u, Z')) (fun _ _ ↦ rfl)
    fun i a hi ↦ h a i hi
  refine ⟨?_, fun k ↦ ?_⟩
  · simp only [Bandits.ArrayModel.action, hh]
  · rw [Bandits.ArrayModel.pullCount_action_eq, Bandits.ArrayModel.pullCount_action_eq, hh]

end Pulled

section Staircase

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

/-- **The allocation of the cell arms is the staircase path** (Step 2 of [INC-P001, Lemma
`lem:simW`], second part): on the uniform grid `(j / N)_j`, if the rounds of a staircase path
start and end on the grid, the policy that gives the cell `j` to the arm that the staircase path
runs at `t_j` has the staircase path as allocation. -/
lemma allocFrom_eq_staircase {N : ℕ} (hN : 0 < N) (π : DiscretePolicy α)
    (hπ : π.grid = TimeGrid.uniform N hN) {T : ℕ} (hT : 1 ≤ T) (a : Fin (T + 1) → α)
    (ℓ : Fin T → ℝ) (hℓ : ∀ r, 0 ≤ ℓ r)
    (hgrid : ∀ n ≤ T, ∃ c : ℕ, ∑ r : Fin T with r.val < n, ℓ r = c / N) (t : I) :
    π.allocFrom (fun j ↦ Pi.single (a ⟨Nat.findGreatest
        (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (j : ℝ) / N) T,
        Nat.lt_succ_of_le (Nat.findGreatest_le T)⟩) 1) N t = staircase a ℓ t := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set s : ℕ → ℝ := fun n ↦ ∑ r : Fin T with r.val < n, ℓ r with hs_def
  set a' : ℕ → α := fun n ↦ if h : n < T + 1 then a ⟨n, h⟩ else a 0 with ha'
  have ha'_eq : ∀ n (h : n < T + 1), a ⟨n, h⟩ = a' n := fun n h ↦ by
    simp only [ha']
    rw [dite_eq_left h]
  set FG : ℝ → ℕ := fun t ↦ Nat.findGreatest (fun n ↦ s n ≤ t) T with hFG
  set W : ℕ → α → ℝ := fun n ↦ ∑ r : Fin T with r.val < n, ℓ r • Pi.single (a r.castSucc) 1
    with hW
  set κ : ℕ → α := fun j ↦ a' (FG ((j : ℝ) / N)) with hκ
  have hq : (fun j : ℕ ↦ (Pi.single (a ⟨Nat.findGreatest
        (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (j : ℝ) / N) T,
        Nat.lt_succ_of_le (Nat.findGreatest_le T)⟩) 1 : α → ℝ)) =
      fun j ↦ (Pi.single (κ j) 1 : α → ℝ) := by
    funext j
    rw [ha'_eq]
  rw [hq]
  have hstair : ∀ t, staircase a ℓ t = W (FG t) + (t - s (FG t)) • Pi.single (a' (FG t)) 1 :=
    fun t ↦ by
      simp only [staircase]
      rw [ha'_eq]
  -- the partial sums are on the grid
  have hs : ∀ n, ∃ c : ℕ, s n = c / N := fun n ↦ by
    rcases le_or_gt n T with hn | hn
    · exact hgrid n hn
    · obtain ⟨c, hc⟩ := hgrid T le_rfl
      refine ⟨c, ?_⟩
      rw [← hc]
      refine Finset.sum_congr (Finset.filter_congr fun r _ ↦ ?_) fun _ _ ↦ rfl
      have := r.isLt
      constructor <;> intro <;> omega
  -- inside a cell, the staircase path runs one arm
  have hkey : ∀ i : ℕ, ∀ t : ℝ, (i : ℝ) / N ≤ t → t < ((i : ℝ) + 1) / N →
      ∀ n, (s n ≤ t ↔ s n ≤ (i : ℝ) / N) := by
    intro i t h1 h2 n
    obtain ⟨c, hc⟩ := hs n
    rw [hc]
    refine ⟨fun h ↦ ?_, fun h ↦ h.trans h1⟩
    have h3 : (c : ℝ) / N < ((i : ℝ) + 1) / N := h.trans_lt h2
    rw [div_lt_div_iff_of_pos_right hNpos] at h3
    have h4 : c < i + 1 := by exact_mod_cast h3
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 h4) hNpos.le
  have hcell : ∀ i : ℕ, ∀ t : ℝ, (i : ℝ) / N ≤ t → t < ((i : ℝ) + 1) / N →
      staircase a ℓ t = staircase a ℓ ((i : ℝ) / N) + (t - (i : ℝ) / N) • Pi.single (κ i) 1 := by
    intro i t h1 h2
    have hFGeq : FG t = FG ((i : ℝ) / N) := by
      simp only [hFG, hkey i t h1 h2]
    rw [hstair t, hstair ((i : ℝ) / N), hFGeq, add_assoc, ← add_smul]
    congr 2
    ring
  -- the allocation of the policy inside a cell
  set G : ℝ → α → ℝ := fun t ↦ π.allocFrom (fun j ↦ Pi.single (κ j) 1) N t with hGdef
  have hG : ∀ i < N, ∀ t : ℝ, (i : ℝ) / N ≤ t → t ≤ ((i : ℝ) + 1) / N →
      G t = G ((i : ℝ) / N) + (t - (i : ℝ) / N) • Pi.single (κ i) 1 := by
    intro i hi t h1 h2
    have hterm : ∀ j ∈ Finset.range N,
        π.grid.cellTime j t • (Pi.single (κ j) 1 : α → ℝ) =
          π.grid.cellTime j ((i : ℝ) / N) • Pi.single (κ j) 1 +
            if j = i then (t - (i : ℝ) / N) • Pi.single (κ i) 1 else 0 := by
      intro j hj
      have hjN : j < N := Finset.mem_range.1 hj
      have htj : π.grid.time j = j / N := by
        rw [hπ]
        exact time_of_uniform (T := N) _ rfl (fun _ ↦ rfl) hjN.le
      have htj1 : π.grid.time (j + 1) = ((j : ℝ) + 1) / N := by
        rw [hπ, time_of_uniform (T := N) _ rfl (fun _ ↦ rfl) hjN]
        push_cast
        ring
      rcases lt_trichotomy j i with hji | rfl | hji
      · have hle : ((j : ℝ) + 1) / N ≤ (i : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hji) hNpos.le
        rw [cellTime_of_ge _ (by rw [htj1]; exact hle.trans h1),
          cellTime_of_ge _ (by rw [htj1]; exact hle), ite_eq_right hji.ne, add_zero]
      · rw [cellTime_of_mem _ (by rw [htj]; exact h1) (by rw [htj1]; exact h2),
          cellTime_of_le _ (by rw [htj]), htj, ite_eq_left rfl, zero_smul, zero_add]
      · have hle : ((i : ℝ) + 1) / N ≤ (j : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hji) hNpos.le
        have hle' : (i : ℝ) / N ≤ (j : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hji.le) hNpos.le
        rw [cellTime_of_le _ (by rw [htj]; exact h2.trans hle),
          cellTime_of_le _ (by rw [htj]; exact hle'), ite_eq_right hji.ne', add_zero]
    simp only [hGdef, DiscretePolicy.allocFrom]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.2 hi)]
  -- at the time `0`
  have hF0 : staircase a ℓ 0 = 0 := by
    obtain ⟨τ, hτ, hτeq⟩ := (staircase_properties T hT a ℓ hℓ).2.2.2.1
    have h := hτeq 0
    rw [hτ.2.1] at h
    simpa using h.symm
  have hG0 : G 0 = 0 := by
    simp only [hGdef, DiscretePolicy.allocFrom]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [cellTime_of_le _ (by simp only [TimeGrid.time]; exact (π.grid.t _).property.1), zero_smul]
  -- at the decision times
  have hpts : ∀ i ≤ N, G ((i : ℝ) / N) = staircase a ℓ ((i : ℝ) / N) := by
    intro i
    induction i with
    | zero => intro _; simp [hG0, hF0]
    | succ i ih =>
      intro hi
      have hiN : i < N := hi
      have hlt : (i : ℝ) / N < ((i : ℝ) + 1) / N :=
        div_lt_div_of_pos_right (by linarith) hNpos
      have hcast : ((i + 1 : ℕ) : ℝ) / N = ((i : ℝ) + 1) / N := by push_cast; ring
      rw [hcast, hG i hiN _ hlt.le le_rfl, ih hiN.le]
      -- the staircase path at the end of the cell, by continuity
      have hcont : ContinuousOn (staircase a ℓ) (Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) :=
        (staircase_properties T hT a ℓ hℓ).1.mono fun x hx ↦
          (div_nonneg (Nat.cast_nonneg _) hNpos.le).trans hx.1
      have hEq : Set.EqOn (staircase a ℓ)
          (fun t ↦ staircase a ℓ ((i : ℝ) / N) + (t - (i : ℝ) / N) • Pi.single (κ i) 1)
          (Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) :=
        Set.EqOn.of_subset_closure
          (s := Set.Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N)) (fun t ht ↦ hcell i t ht.1 ht.2) hcont
          (by fun_prop) Set.Ico_subset_Icc_self (by rw [closure_Ico hlt.ne])
      exact (hEq ⟨hlt.le, le_rfl⟩).symm
  -- every time
  rcases eq_or_lt_of_le t.property.2 with h1 | h1
  · have hN1 : (t : ℝ) = (N : ℝ) / N := by rw [h1, div_self hNpos.ne']
    rw [hN1]
    exact hpts N le_rfl
  · set i := ⌊(t : ℝ) * N⌋₊ with hi
    have ht0 : 0 ≤ (t : ℝ) * N := mul_nonneg t.property.1 hNpos.le
    have hi1 : (i : ℝ) / N ≤ t := by
      rw [div_le_iff₀ hNpos]
      exact Nat.floor_le ht0
    have hi2 : (t : ℝ) < ((i : ℝ) + 1) / N := by
      rw [lt_div_iff₀ hNpos]
      exact Nat.lt_floor_add_one _
    have hiN : i < N := by
      have : (i : ℝ) < N := (Nat.floor_le ht0).trans_lt (by nlinarith)
      exact_mod_cast this
    change G t = _
    rw [hG i hiN t hi1 hi2.le, hpts i hiN.le, ← hcell i t hi1 hi2]

/-- At the decision time `t_i = i / N`, the staircase path is the allocation of the first `i` cell
arms at the end (`allocFrom_eq_staircase`, and the cells from `i` on have not started). -/
lemma staircase_eq_allocFrom_cells {N : ℕ} (hN : 0 < N) (π : DiscretePolicy α)
    (hπ : π.grid = TimeGrid.uniform N hN) {T : ℕ} (hT : 1 ≤ T) (a : Fin (T + 1) → α)
    (ℓ : Fin T → ℝ) (hℓ : ∀ r, 0 ≤ ℓ r)
    (hgrid : ∀ n ≤ T, ∃ c : ℕ, ∑ r : Fin T with r.val < n, ℓ r = c / N) {i : ℕ} (hi : i ≤ N) :
    staircase a ℓ ((i : ℝ) / N) = π.allocFrom (fun j ↦ Pi.single (a ⟨Nat.findGreatest
        (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (j : ℝ) / N) T,
        Nat.lt_succ_of_le (Nat.findGreatest_le T)⟩) 1) i 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hti : π.grid.time i = (i : ℝ) / N := by
    rw [hπ]
    exact time_of_uniform (T := N) _ rfl (fun _ ↦ rfl) hi
  have h0 : (0 : ℝ) ≤ (i : ℝ) / N := by positivity
  have h1 : (i : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi) hNpos.le
  have h := allocFrom_eq_staircase hN π hπ hT a ℓ hℓ hgrid ⟨(i : ℝ) / N, h0, h1⟩
  dsimp only at h
  rw [← h, allocFrom_of_le π _ hi hti.ge, ← hti, ← allocFrom_of_ge π _ (π.grid.t _).property.2]

end Staircase

section Rounds

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype α] [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- **Telescoping** (Step 1 of [INC-P001, Lemma `lem:simW`]): the round `r` runs the arm `A_r`
from its mark number `N_{A_r}(r)` to the next one, so the rounds before `n` last
`∑_k ρ(k, N_k(n))` in total, for any marks `ρ` with `ρ(k, 0) = 0`. -/
lemma sum_range_lengths_eq [Fintype α] {X : Type*} (A : ℕ → X → α) (x : X) (ρ : α → ℕ → ℝ)
    (hρ0 : ∀ k, ρ k 0 = 0) (n : ℕ) :
    ∑ r ∈ Finset.range n, (ρ (A r x) (Learning.pullCount A (A r x) r x + 1) -
        ρ (A r x) (Learning.pullCount A (A r x) r x)) =
      ∑ k, ρ k (Learning.pullCount A k n x) := by
  induction n with
  | zero => simp [hρ0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : ∀ k, ρ k (Learning.pullCount A k (n + 1) x) = ρ k (Learning.pullCount A k n x) +
        if A n x = k then ρ k (Learning.pullCount A k n x + 1) - ρ k (Learning.pullCount A k n x)
        else 0 := fun k ↦ by
      rw [Learning.pullCount_add_one]
      split_ifs <;> simp
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ### Step 2: the arm of a cell is the arm of the first incomplete round -/

omit [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- **Telescoping for one arm**: the rounds of the arm `k` before `n` last `ρ(k, N_k(n))` in
total. -/
lemma sum_range_lengths_arm [DecidableEq α] {X : Type*} (A : ℕ → X → α) (x : X)
    (ρ : α → ℕ → ℝ) (hρ0 : ∀ k, ρ k 0 = 0) (k : α) (n : ℕ) :
    ∑ r ∈ Finset.range n, (if A r x = k then ρ k (Learning.pullCount A k r x + 1) -
        ρ k (Learning.pullCount A k r x) else 0) = ρ k (Learning.pullCount A k n x) := by
  induction n with
  | zero => simp [hρ0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Learning.pullCount_add_one]
    split_ifs <;> simp

omit [Fintype α] [Nontrivial α] [MeasurableSingletonClass α] in
/-- **The arm of the staircase path at a decision time is the arm of the first incomplete round**
(Step 2 of [INC-P001, Lemma `lem:simW`]): with the marks `ϱ` rounded up to `2^{-m} ℕ` (here
`1/N ℕ`), let `n_i` be the round that the staircase path `Γ(A, ℓ^m)` runs at `t_i = i/N` and `o`
its own times there. Every round before `n_i` is complete (`ϱ^k_{N_k(n)+1} ≤ o_k` for its arm
`k`), and the round `n_i`, if `n_i < T`, is not. -/
lemma findGreatest_first_incomplete [StandardBorelSpace α] [Nonempty α] {N : ℕ} (hN : 0 < N)
    {T : ℕ} (alg : Learning.Algorithm Unit α ℝ) (x : Bandits.ArrayModel.ProbSpace α ℝ)
    (ϱr : α → ℕ → ℝ) (hϱr0 : ∀ k, ϱr k 0 = 0) (hϱr_nonneg : ∀ k j, 0 ≤ ϱr k j)
    (hϱr_mono : ∀ k j, j < T → ϱr k j ≤ ϱr k (j + 1))
    (a : Fin (T + 1) → α)
    (ha : ∀ n (hn : n < T), a ⟨n, by omega⟩ = Bandits.ArrayModel.action alg n x)
    (ℓ : Fin T → ℝ) (hℓ : ∀ n : Fin T, ℓ n =
      (⌈(N : ℝ) * ϱr (Bandits.ArrayModel.action alg n x) (Learning.pullCount
        (Bandits.ArrayModel.action alg) (Bandits.ArrayModel.action alg n x) n x + 1)⌉₊ : ℝ) / N -
      (⌈(N : ℝ) * ϱr (Bandits.ArrayModel.action alg n x) (Learning.pullCount
        (Bandits.ArrayModel.action alg) (Bandits.ArrayModel.action alg n x) n x)⌉₊ : ℝ) / N)
    (i : ℕ) :
    (∀ n < Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (i : ℝ) / N) T,
      ϱr (Bandits.ArrayModel.action alg n x) (Learning.pullCount (Bandits.ArrayModel.action alg)
          (Bandits.ArrayModel.action alg n x) n x + 1) ≤
        staircase a ℓ ((i : ℝ) / N) (Bandits.ArrayModel.action alg n x)) ∧
    (Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (i : ℝ) / N) T < T →
      ¬ ϱr (Bandits.ArrayModel.action alg
          (Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (i : ℝ) / N) T) x)
          (Learning.pullCount (Bandits.ArrayModel.action alg) (Bandits.ArrayModel.action alg
            (Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (i : ℝ) / N) T) x)
            (Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (i : ℝ) / N) T) x + 1) ≤
        staircase a ℓ ((i : ℝ) / N) (Bandits.ArrayModel.action alg
          (Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓ r ≤ (i : ℝ) / N) T) x)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set Act : ℕ → Bandits.ArrayModel.ProbSpace α ℝ → α := Bandits.ArrayModel.action alg with hAct
  set pc : α → ℕ → ℕ := fun k n ↦ Learning.pullCount Act k n x with hpc
  set ρ : α → ℕ → ℝ := fun k j ↦ (⌈(N : ℝ) * ϱr k j⌉₊ : ℝ) / N with hρ
  have hρ0 : ∀ k, ρ k 0 = 0 := fun k ↦ by simp [hρ, hϱr0]
  have hρ_ge : ∀ k j, ϱr k j ≤ ρ k j := fun k j ↦ by
    rw [hρ, le_div_iff₀ hNpos, mul_comm]
    exact Nat.le_ceil _
  have hρ_mono : ∀ k j j', j ≤ j' → j' ≤ T → ρ k j ≤ ρ k j' := by
    intro k j j' hjj' hj'
    induction j', hjj' using Nat.le_induction with
    | base => exact le_rfl
    | succ j' hj ih =>
      refine (ih (by omega)).trans ?_
      simp only [hρ]
      gcongr
      exact hϱr_mono k j' (by omega)
  set t : ℝ := (i : ℝ) / N with ht
  have ht0 : 0 ≤ t := by positivity
  set s : ℕ → ℝ := fun n ↦ ∑ r : Fin T with r.val < n, ℓ r with hs
  set ni := Nat.findGreatest (fun n ↦ s n ≤ t) T with hni
  have hniT : ni ≤ T := Nat.findGreatest_le T
  have hℓ_nonneg : ∀ r, 0 ≤ ℓ r := fun r ↦ by
    rw [hℓ r, sub_nonneg]
    exact hρ_mono _ _ _ (Nat.le_succ _)
      ((Learning.pullCount_le (A := Act) _ _ _).trans_lt r.isLt)
  -- the partial sums: `s n = ∑_k ρ(k, N_k(n))`, and per arm
  have hsum : ∀ n ≤ T, s n = ∑ r ∈ Finset.range n, (ρ (Act r x) (pc (Act r x) r + 1) -
      ρ (Act r x) (pc (Act r x) r)) := fun n hn ↦ by
    rw [← sum_filter_lt_eq_sum_range (fun _ ↦ rfl) hn (L :=
      fun r ↦ ρ (Act r x) (pc (Act r x) r + 1) - ρ (Act r x) (pc (Act r x) r))]
    exact Finset.sum_congr rfl fun r _ ↦ hℓ r
  have hs_mono : Monotone s := fun n n' h ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (fun r hr ↦ by
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, hr.2.trans_le h⟩)
    fun r _ _ ↦ hℓ_nonneg r
  have hs_ni : s ni ≤ t :=
    Nat.findGreatest_spec (P := fun n ↦ s n ≤ t) (Nat.zero_le _) (by simp [hs, ht0])
  -- the own times at `t`
  have hown : ∀ k, staircase a ℓ t k =
      ρ k (pc k ni) + if a ⟨ni, by omega⟩ = k then t - s ni else 0 := by
    intro k
    have e1 : staircase a ℓ t = (∑ r : Fin T with r.val < ni, ℓ r • Pi.single (a r.castSucc) 1) +
        (t - s ni) • Pi.single (a ⟨ni, by omega⟩) 1 := rfl
    rw [e1, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    · have e2 : ∀ r : Fin T, (ℓ r • (Pi.single (a r.castSucc) 1 : α → ℝ)) k =
          if Act r x = k then ρ k (pc k r + 1) - ρ k (pc k r) else 0 := fun r ↦ by
        have har : a r.castSucc = Act r x := ha r r.isLt
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, har]
        by_cases hk : Act r x = k
        · rw [ite_eq_left hk.symm, ite_eq_left hk, mul_one, hℓ r]
          subst hk
          rfl
        · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk, mul_zero]
      rw [Finset.sum_congr rfl fun r _ ↦ e2 r, sum_filter_lt_eq_sum_range (fun _ ↦ rfl) hniT (L :=
        fun r ↦ if Act r x = k then ρ k (pc k r + 1) - ρ k (pc k r) else 0)]
      exact sum_range_lengths_arm Act x ρ hρ0 k ni
    · simp only [Pi.single_apply]
      by_cases hk : a ⟨ni, by omega⟩ = k
      · rw [ite_eq_left hk.symm, ite_eq_left hk, mul_one]
      · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk, mul_zero]
  have hown_ge : ∀ k, ρ k (pc k ni) ≤ staircase a ℓ t k := fun k ↦ by
    rw [hown k]
    split_ifs
    · linarith
    · linarith
  have hpc_ni : ∀ k, pc k ni ≤ T := fun k ↦
    (Learning.pullCount_le (A := Act) _ _ _).trans hniT
  refine ⟨fun n hn ↦ ?_, fun hni_lt hle ↦ ?_⟩
  · -- a round before `n_i` is complete
    set k := Act n x
    have h1 : pc k (n + 1) = pc k n + 1 := Learning.pullCount_action_eq_pullCount_add_one n x
    have h2 : pc k (n + 1) ≤ pc k ni :=
      Learning.pullCount_mono (A := Act) k (Nat.succ_le_of_lt hn) x
    calc ϱr k (pc k n + 1) ≤ ρ k (pc k n + 1) := hρ_ge _ _
      _ ≤ ρ k (pc k ni) := hρ_mono k _ _ (h1 ▸ h2) (hpc_ni k)
      _ ≤ staircase a ℓ t k := hown_ge k
  · -- the round `n_i` is not complete
    set k := Act ni x with hk
    have hak : a ⟨ni, by omega⟩ = k := ha ni hni_lt
    have hok : staircase a ℓ t k = ρ k (pc k ni) + (t - s ni) := by
      rw [hown k, ite_eq_left hak]
    have hnext : ¬ s (ni + 1) ≤ t :=
      Nat.findGreatest_is_greatest (P := fun n ↦ s n ≤ t) (Nat.lt_succ_self ni)
        (Nat.succ_le_of_lt hni_lt)
    have hsucc : s (ni + 1) = s ni + (ρ k (pc k ni + 1) - ρ k (pc k ni)) := by
      rw [hsum _ hni_lt, hsum _ hniT, Finset.sum_range_succ]
    have hlt : staircase a ℓ t k < ρ k (pc k ni + 1) := by
      rw [hok]
      linarith [not_le.1 hnext]
    -- the own time is on the grid
    set D : ℤ := (⌈(N : ℝ) * ϱr k (pc k ni)⌉₊ : ℤ) + i -
      ∑ r ∈ Finset.range ni, ((⌈(N : ℝ) * ϱr (Act r x) (pc (Act r x) r + 1)⌉₊ : ℤ) -
        ⌈(N : ℝ) * ϱr (Act r x) (pc (Act r x) r)⌉₊) with hD
    have hDo : staircase a ℓ t k = (D : ℝ) / N := by
      rw [hok, hsum _ hniT, hD, ht]
      simp only [hρ]
      push_cast
      rw [eq_div_iff hNpos.ne']
      have hS : ∑ r ∈ Finset.range ni,
          ((⌈(N : ℝ) * ϱr (Act r x) (pc (Act r x) r + 1)⌉₊ : ℝ) / N -
            (⌈(N : ℝ) * ϱr (Act r x) (pc (Act r x) r)⌉₊ : ℝ) / N) =
          (∑ r ∈ Finset.range ni, ((⌈(N : ℝ) * ϱr (Act r x) (pc (Act r x) r + 1)⌉₊ : ℝ) -
            (⌈(N : ℝ) * ϱr (Act r x) (pc (Act r x) r)⌉₊ : ℝ))) / N := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun r _ ↦ (sub_div _ _ _).symm
      rw [hS]
      field_simp
      ring
    have hD0 : (0 : ℝ) ≤ D := by
      have : 0 ≤ staircase a ℓ t k := (hρ_ge k _).trans' (hϱr_nonneg _ _) |>.trans (hown_ge k)
      rw [hDo] at this
      exact (div_nonneg_iff.1 this).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_le.2 hNpos)
    have hceil : (⌈(N : ℝ) * ϱr k (pc k ni + 1)⌉₊ : ℝ) ≤ D := by
      have hy : (N : ℝ) * ϱr k (pc k ni + 1) ≤ D := by
        rw [hDo, le_div_iff₀ hNpos, mul_comm] at hle
        exact hle
      have h1 : ⌈(N : ℝ) * ϱr k (pc k ni + 1)⌉ ≤ D := Int.ceil_le.2 hy
      rw [← Int.natCast_ceil_eq_ceil (mul_nonneg hNpos.le (hϱr_nonneg _ _))] at h1
      exact_mod_cast h1
    have : ρ k (pc k ni + 1) ≤ staircase a ℓ t k := by
      rw [hDo]
      exact div_le_div_of_nonneg_right hceil hNpos.le
    exact absurd hlt (not_lt.2 this)

end Rounds

section Measurability

variable {α : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The arm filtration at the own time `o_k` is contained in the σ-algebra of `U` and of the arm
paths stopped at `o`: `𝒢^k_{o_k} ≤ σ(U, (Y_j(v ∧ o_j))_{j, v})`. -/
lemma armFiltration_le_comap_stop (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ)) (hU : Measurable U)
    (hY : Measurable Y) (o : α → ℝ≥0) (k : α) :
    armFiltration U Y hU hY k (o k) ≤
      MeasurableSpace.comap (fun ω ↦ (U ω, fun j (v : ℝ≥0) ↦ Y ω j (min v (o j))))
        inferInstance := by
  simp only [armFiltration, Filtration.natural]
  refine iSup₂_le fun v hv ↦ ?_
  have h : (fun ω ↦ (U ω, Y ω k v)) =
      (fun p : ℝ × (α → ℝ≥0 → ℝ) ↦ (p.1, p.2 k v)) ∘
        (fun ω ↦ (U ω, fun j (v : ℝ≥0) ↦ Y ω j (min v (o j)))) := by
    funext ω
    simp [min_eq_left hv]
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))

variable [Countable α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [StandardBorelSpace α]

/-- **The arm of the first incomplete round is a Borel function of the stopped paths** (Step 2 of
[INC-P001, Lemma `lem:simW`]). Fix own times `o`. There is a Borel `g` such that, whenever the
rounds `r < n` of the simulated learner are complete at `o` (`ϱ^k_{N_k(r)+1} ≤ o_k` for their arm
`k`) and the round `n`, if `n < T`, is not, the simulated arm `A_n` (`k₀` if `n = T`) is
`g(U, (Y_k(v ∧ o_k))_{k, v})`.

Proof: the completion events and the rewards of the complete rounds are `𝒢^k_{o_k}`-measurable
(stopping times, and the stopped process of a continuous adapted process), so the arm of the first
incomplete round computed on the rewards truncated to the complete rounds is measurable for
`σ(U, Y(· ∧ o))`; it is the true arm since the learner only reads the rewards already pulled
(`action_eq_of_eq_pulled`), and Doob–Dynkin factors it. -/
lemma exists_measurable_arm_first_incomplete (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ))
    (hU : Measurable U) (hY : Measurable Y) (T : ℕ) (alg : Learning.Algorithm Unit α ℝ) (k₀ : α)
    (ϱ : α → ℕ → Ω → WithTop ℝ≥0) (hϱ_mono : ∀ k j, j < T → ∀ ω, ϱ k j ω ≤ ϱ k (j + 1) ω)
    (hϱ_stop : ∀ k j, j ≤ T → IsStoppingTime (armFiltration U Y hU hY k) (ϱ k j))
    (z : ℝ × ℝ → ℝ) (hz : Measurable z) (u₀ : ℝ → ℕ → I) (hu₀ : Measurable u₀)
    (u' : α → ℕ → ℝ → ℝ) (hu' : ∀ k j, Measurable (u' k j)) (o : α → ℝ≥0) :
    ∃ g : ℝ × (α → ℝ≥0 → ℝ) → α, Measurable g ∧ ∀ ω (n : ℕ) (hn : n ≤ T),
      (∀ r < n, ϱ (Bandits.ArrayModel.action alg r (u₀ (U ω), simReward T U Y ϱ z u' ω))
          (Learning.pullCount (Bandits.ArrayModel.action alg)
            (Bandits.ArrayModel.action alg r (u₀ (U ω), simReward T U Y ϱ z u' ω)) r
            (u₀ (U ω), simReward T U Y ϱ z u' ω) + 1) ω ≤
        (o (Bandits.ArrayModel.action alg r (u₀ (U ω), simReward T U Y ϱ z u' ω)) :
          WithTop ℝ≥0)) →
      (n < T → ¬ ϱ (Bandits.ArrayModel.action alg n (u₀ (U ω), simReward T U Y ϱ z u' ω))
          (Learning.pullCount (Bandits.ArrayModel.action alg)
            (Bandits.ArrayModel.action alg n (u₀ (U ω), simReward T U Y ϱ z u' ω)) n
            (u₀ (U ω), simReward T U Y ϱ z u' ω) + 1) ω ≤
        (o (Bandits.ArrayModel.action alg n (u₀ (U ω), simReward T U Y ϱ z u' ω)) :
          WithTop ℝ≥0)) →
      simArms T alg k₀ U Y ϱ z u₀ u' ω ⟨n, Nat.lt_succ_of_le hn⟩ =
        g (U ω, fun k v ↦ Y ω k (min v (o k))) := by
  classical
  set G : Ω → ℝ × (α → ℝ≥0 → ℝ) := fun ω ↦ (U ω, fun k v ↦ Y ω k (min v (o k))) with hG
  set mG : MeasurableSpace Ω := MeasurableSpace.comap G inferInstance with hmG
  have hle : ∀ k, armFiltration U Y hU hY k (o k) ≤ mG := armFiltration_le_comap_stop U Y hU hY o
  have hGm : Measurable[mG] G := Measurable.of_comap_le le_rfl
  have hUG : Measurable[mG] U := measurable_fst.comp hGm
  -- the completion events
  set C : α → ℕ → Set Ω := fun k j ↦ {ω | j < T ∧ ϱ k (j + 1) ω ≤ (o k : WithTop ℝ≥0)} with hC
  have hCm : ∀ k j, MeasurableSet[mG] (C k j) := by
    intro k j
    by_cases hj : j < T
    · simp only [hC, hj, true_and]
      exact hle k _ ((hϱ_stop k (j + 1) hj).measurableSet_le (o k))
    · simp [hC, hj]
  -- the stopped values
  set SP : α → ℕ → Ω → ℝ := fun k l ↦ stoppedProcess (fun v ω ↦ Y ω k v) (ϱ k l) (o k) with hSP
  have hSPm : ∀ k l, l ≤ T → Measurable[mG] (SP k l) := by
    intro k l hl
    have hadapt : StronglyAdapted (armFiltration U Y hU hY k) (fun v ω ↦ Y ω k v) := by
      intro v
      have h1 : Measurable[armFiltration U Y hU hY k v] (fun ω ↦ (U ω, Y ω k v)) := by
        exact Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ≤ v) ↦
          MeasurableSpace.comap (fun ω ↦ (U ω, Y ω k j)) inferInstance) v le_rfl)
      exact (measurable_snd.comp h1).stronglyMeasurable
    have h := (hadapt.stoppedProcess (fun ω ↦ (Y ω k).continuous) (hϱ_stop k l hl)) (o k)
    exact h.measurable.mono (hle k) le_rfl
  -- the rewards truncated to the complete rounds
  set Zo : Ω → ℕ → α → ℝ := fun ω j k ↦
    if ω ∈ C k j then simReward T U Y ϱ z u' ω j k else 0 with hZo
  have hZo_eq : ∀ ω j k, Zo ω j k = if ω ∈ C k j then
      z (Real.sqrt T * (SP k (j + 1) ω - SP k j ω), u' k j (U ω)) else 0 := by
    intro ω j k
    simp only [hZo]
    by_cases hω : ω ∈ C k j
    · rw [ite_eq_left hω, ite_eq_left hω]
      obtain ⟨hj, hle'⟩ := hω
      have hne : ϱ k (j + 1) ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle'
      have hle'' : ϱ k j ω ≤ (o k : WithTop ℝ≥0) := (hϱ_mono k j hj ω).trans hle'
      have hne' : ϱ k j ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle''
      simp only [simReward, ite_eq_left hne, hSP, stoppedProcess, min_eq_right hle',
        min_eq_right hle'']
      congr 4
      · lift ϱ k (j + 1) ω to ℝ≥0 using hne with r
        rfl
      · lift ϱ k j ω to ℝ≥0 using hne' with r
        rfl
    · rw [ite_eq_right hω, ite_eq_right hω]
  have hZom : Measurable[mG] Zo := by
    rw [measurable_pi_iff]
    intro j
    rw [measurable_pi_iff]
    intro k
    have h : (fun ω ↦ Zo ω j k) = fun ω ↦ if ω ∈ C k j then
        z (Real.sqrt T * (SP k (j + 1) ω - SP k j ω), u' k j (U ω)) else 0 :=
      funext fun ω ↦ hZo_eq ω j k
    rw [h]
    by_cases hj : j < T
    · exact Measurable.ite (hCm k j) (hz.comp ((measurable_const.mul ((hSPm k (j + 1) hj).sub
        (hSPm k j hj.le))).prodMk ((hu' k j).comp hUG))) measurable_const
    · have : ∀ ω, ω ∉ C k j := fun ω hω ↦ hj hω.1
      simp only [this, ite_false]
      exact measurable_const
  -- the arms and the pull counts on the truncated rewards
  set xo : Ω → Bandits.ArrayModel.ProbSpace α ℝ := fun ω ↦ (u₀ (U ω), Zo ω) with hxo
  have hxom : Measurable[mG] xo := (hu₀.comp hUG).prodMk hZom
  set Ao : ℕ → Ω → α := fun n ω ↦ Bandits.ArrayModel.action alg n (xo ω) with hAo
  have hAom : ∀ n, Measurable[mG] (Ao n) := fun n ↦
    (Bandits.ArrayModel.measurable_action alg n).comp hxom
  set Po : ℕ → Ω → ℕ := fun n ω ↦ Learning.pullCount (Bandits.ArrayModel.action alg)
    (Bandits.ArrayModel.action alg n (xo ω)) n (xo ω) with hPo
  have hPom : ∀ n, Measurable[mG] (Po n) := fun n ↦
    (Bandits.ArrayModel.measurable_pullCount_action alg n).comp hxom
  -- the first incomplete round
  set Q : ℕ → Ω → Prop := fun n ω ↦ n = T ∨ (n < T ∧ ω ∉ C (Ao n ω) (Po n ω)) with hQ
  have hQex : ∀ ω, ∃ n, Q n ω := fun ω ↦ ⟨T, Or.inl rfl⟩
  have hQm : ∀ n, MeasurableSet[mG] {ω | Q n ω} := by
    intro n
    have h : {ω | ω ∈ C (Ao n ω) (Po n ω)} =
        ⋃ (a : α) (j : ℕ), ({ω | Ao n ω = a} ∩ {ω | Po n ω = j}) ∩ C a j := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨a, j, ⟨ha, hj⟩, h⟩ ↦ ha ▸ hj ▸ h⟩
    have hm : MeasurableSet[mG] {ω | ω ∈ C (Ao n ω) (Po n ω)} := by
      rw [h]
      exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun j ↦
        (((hAom n) (measurableSet_singleton a)).inter ((hPom n) (measurableSet_singleton j))).inter
          (hCm a j)
    by_cases hn : n = T
    · simp [hQ, hn]
    · have hset : {ω | Q n ω} = if n < T then {ω | ω ∈ C (Ao n ω) (Po n ω)}ᶜ else ∅ := by
        ext ω
        by_cases hnT : n < T <;> simp [hQ, hn, hnT]
      rw [hset]
      split_ifs
      · exact hm.compl
      · exact MeasurableSet.empty
  set F : ℕ → Ω → α := fun n ω ↦ if n < T then Ao n ω else k₀ with hF
  have hFm : ∀ n, Measurable[mG] (F n) := by
    intro n
    by_cases hn : n < T
    · simp only [hF, hn, ite_true]
      exact hAom n
    · simp only [hF, hn, ite_false]
      exact measurable_const
  have hKm : Measurable[mG] fun ω ↦ F (Nat.find (hQex ω)) ω := Measurable.find hFm hQm hQex
  obtain ⟨g, hg, hgK⟩ := hKm.exists_eq_measurable_comp
  refine ⟨g, hg, fun ω n hn hcomp hinc ↦ ?_⟩
  have hgω : F (Nat.find (hQex ω)) ω = g (G ω) := congrFun hgK ω
  rw [← hgω]
  -- the pulled entries before `n` are complete rounds
  set x : Bandits.ArrayModel.ProbSpace α ℝ := (u₀ (U ω), simReward T U Y ϱ z u' ω) with hx
  have hpulled : ∀ r ≤ n, ∀ k j,
      j < Learning.pullCount (Bandits.ArrayModel.action alg) k r x → ω ∈ C k j := by
    intro r
    induction r with
    | zero => intro _ k j hj; simp at hj
    | succ r ih =>
      intro hr k j hj
      rw [Learning.pullCount_add_one] at hj
      by_cases hjr : j < Learning.pullCount (Bandits.ArrayModel.action alg) k r x
      · exact ih (by omega) k j hjr
      · have hak : Bandits.ArrayModel.action alg r x = k := by
          by_contra hne
          rw [ite_eq_right hne] at hj
          omega
        rw [ite_eq_left hak] at hj
        have hjeq : j = Learning.pullCount (Bandits.ArrayModel.action alg) k r x := by omega
        refine ⟨?_, ?_⟩
        · have := Learning.pullCount_le (A := Bandits.ArrayModel.action alg) k r x
          omega
        · have h := hcomp r (by omega)
          rw [hjeq, ← hak]
          exact h
  have hagree : ∀ r ≤ n, Bandits.ArrayModel.action alg r x = Ao r ω ∧
      ∀ k, Learning.pullCount (Bandits.ArrayModel.action alg) k r x =
        Learning.pullCount (Bandits.ArrayModel.action alg) k r (xo ω) := by
    intro r hr
    refine action_eq_of_eq_pulled alg (u₀ (U ω)) _ (Zo ω) r fun k j hj ↦ ?_
    simp only [hZo, ite_eq_left (hpulled r hr k j hj)]
  have hAP : ∀ r ≤ n, Ao r ω = Bandits.ArrayModel.action alg r x ∧
      Po r ω = Learning.pullCount (Bandits.ArrayModel.action alg)
        (Bandits.ArrayModel.action alg r x) r x := by
    intro r hr
    obtain ⟨h1, h2⟩ := hagree r hr
    refine ⟨h1.symm, ?_⟩
    rw [h2]
    change Learning.pullCount _ (Ao r ω) r (xo ω) = _
    rw [← h1]
  have hfind : Nat.find (hQex ω) = n := by
    rw [Nat.find_eq_iff]
    refine ⟨?_, fun r hr hQr ↦ ?_⟩
    · rcases eq_or_lt_of_le hn with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, fun hC' ↦ hinc h ?_⟩
        have h3 : ϱ (Ao n ω) (Po n ω + 1) ω ≤ (o (Ao n ω) : WithTop ℝ≥0) := hC'.2
        rw [(hAP n le_rfl).2, (hAP n le_rfl).1] at h3
        exact h3
    · rcases hQr with h | ⟨h, hnot⟩
      · omega
      · apply hnot
        change Po r ω < T ∧ ϱ (Ao r ω) (Po r ω + 1) ω ≤ (o (Ao r ω) : WithTop ℝ≥0)
        rw [(hAP r hr.le).2, (hAP r hr.le).1]
        refine ⟨?_, hcomp r hr⟩
        have := Learning.pullCount_le (A := Bandits.ArrayModel.action alg)
          (Bandits.ArrayModel.action alg r x) r x
        omega
  rw [hfind]
  simp only [hF, simArms]
  split_ifs with h
  · exact (hagree n le_rfl).1
  · rfl

end Measurability

section Paths

variable {α : Type*} [Fintype α]

/-- The allocation of the first `j` cells is that of the first `i ≥ j` cells stopped at `t_j`. -/
lemma allocFrom_eq_allocFrom_min (π : DiscretePolicy α) (q : ℕ → α → ℝ) {j i : ℕ} (hji : j ≤ i)
    (s : ℝ) : π.allocFrom q j s = π.allocFrom q i (min s (π.grid.time j)) := by
  rw [allocFrom_of_le π q hji (min_le_right _ _)]
  rcases le_total s (π.grid.time j) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, allocFrom_of_ge π q h]

/-- The path observed up to `t_j` is the path observed up to `t_i ≥ t_j` stopped at `t_j`. -/
lemma obsFrom_eq_obsFrom_min (π : DiscretePolicy α) (y : α → C(ℝ≥0, ℝ)) (q : ℕ → α → ℝ)
    {j i : ℕ} (hji : j ≤ i) (s : I) :
    π.obsFrom y q j s = π.obsFrom y q i
      (Set.projIcc 0 1 zero_le_one (min (s : ℝ) (π.grid.time j))) := by
  have h0 : 0 ≤ min (s : ℝ) (π.grid.time j) := le_min s.property.1 (π.grid.t _).property.1
  have h1 : min (s : ℝ) (π.grid.time j) ≤ 1 := (min_le_left _ _).trans s.property.2
  ext k
  simp only [DiscretePolicy.obsFrom, ContinuousMap.coe_mk, Set.projIcc_of_mem _ ⟨h0, h1⟩]
  rw [allocFrom_eq_allocFrom_min π q hji]

/-- **The arm paths stopped at the own times are a Borel function of the observed path**: for
nonnegative proportions `q`, there is a Borel `Ψ` with
`Ψ(X) = (y_k(v ∧ o_k))_{k, v}` for the path `X = obsFrom y q i` observed up to `t_i` and the own
times `o = τ(t_i)` (here `τ(1)` of the first `i` cells, the same). Each `y_k(w)`, `w ≤ o_k`, is a
value of `X_k`, at a time where the own time of `k` is `w` (intermediate value theorem). -/
lemma exists_measurable_stop_of_obsFrom (π : DiscretePolicy α) (q : ℕ → α → ℝ)
    (hq : ∀ j k, 0 ≤ q j k) (i : ℕ) :
    ∃ Ψ : C(I, α → ℝ) → (α → ℝ≥0 → ℝ), Measurable Ψ ∧ ∀ y : α → C(ℝ≥0, ℝ),
      Ψ (π.obsFrom y q i) = fun k v ↦ y k (min v (π.allocFrom q i 1 k).toNNReal) := by
  set f : α → ℝ → ℝ := fun k s ↦ π.allocFrom q i s k with hf
  have hfc : ∀ k, Continuous (f k) := fun k ↦
    (continuous_apply k).comp (π.continuous_allocFrom q i)
  have hf0 : ∀ k, f k 0 = 0 := fun k ↦ by
    simp only [hf, DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [cellTime_of_le _ (π.grid.t _).property.1, zero_mul]
  have hf1 : ∀ k, 0 ≤ f k 1 := fun k ↦ by
    simp only [hf, DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (cellTime_nonneg _ _ _) (hq l k)
  have hex : ∀ k (w : ℝ), ∃ s : I, w ∈ Set.Icc 0 (f k 1) → f k s = w := by
    intro k w
    by_cases hw : w ∈ Set.Icc 0 (f k 1)
    · rw [← hf0 k] at hw
      obtain ⟨s, hs, hsw⟩ := intermediate_value_Icc zero_le_one (hfc k).continuousOn hw
      exact ⟨⟨s, hs⟩, fun _ ↦ hsw⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose sel hsel using hex
  refine ⟨fun x k v ↦ x (sel k (min v (f k 1).toNNReal : ℝ≥0)) k, ?_, fun y ↦ ?_⟩
  · refine Measurable.of_eval fun k ↦ Measurable.of_eval fun v ↦ ?_
    exact (measurable_pi_apply k).comp (ContinuousMap.measurable_eval _)
  · funext k v
    have hw : ((min v (f k 1).toNNReal : ℝ≥0) : ℝ) ∈ Set.Icc 0 (f k 1) := by
      refine ⟨NNReal.coe_nonneg _, ?_⟩
      calc ((min v (f k 1).toNNReal : ℝ≥0) : ℝ) ≤ ((f k 1).toNNReal : ℝ) :=
            NNReal.coe_le_coe.2 (min_le_right _ _)
        _ = f k 1 := Real.coe_toNNReal _ (hf1 k)
    change y k (Real.toNNReal (f k (sel k _))) = _
    rw [hsel k _ hw, Real.toNNReal_coe]

end Paths

/-- On finite marks, the comparison of a mark with a nonnegative own time is the same in `ℝ` and
in `WithTop ℝ≥0`. -/
private lemma coe_untopD_le_iff {x : WithTop ℝ≥0} (hx : x ≠ ⊤) {S : ℝ} (hS : 0 ≤ S) :
    ((WithTop.untopD 0 x : ℝ≥0) : ℝ) ≤ S ↔ x ≤ ((S.toNNReal : ℝ≥0) : WithTop ℝ≥0) := by
  rw [← Real.le_toNNReal_iff_coe_le hS, WithTop.untopD_le_iff hx]

section Decisions

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Ω : Type*} [MeasurableSpace Ω]

/-- **Step 2 of [INC-P001, Lemma `lem:simW`], the measurability of the decisions**: on the uniform
grid `(i 2^{-m})_i`, the arm `κ_i` that the staircase path `Γ(A, ℓ^m)` runs at `t_i` (`A` the
simulated arms, `ℓ^m` the round lengths of the marks rounded up to `2^{-m} ℕ`) is, almost surely, a
Borel function `f_i` of `U` and of the path observed up to `t_i` when the cells `0, …, i - 1` are
given to `κ_0, …, κ_{i-1}`.

Proof, on the event that the marks are finite, by induction on `i`. When the cells before `i` went
to the arms `c`, the own times at `t_i` are a deterministic `o(c)`, the arm paths stopped at `o(c)`
are a Borel function `Ψ_c` of the observed path (`exists_measurable_stop_of_obsFrom`), and `κ_i` is
the arm of the first round not complete at `o(c)` (`findGreatest_first_incomplete`,
`staircase_eq_allocFrom_cells`), a Borel function `g_c` of `U` and of the stopped paths
(`exists_measurable_arm_first_incomplete`). The rule is `f_i(u, x) = g_c(u, Ψ_c(x))` with
`c = (f_j(u, x stopped at t_j))_{j < i}`. -/
lemma exists_decisions_round (P : Measure Ω) (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ))
    (hM : IsStrongModel α P U Y) (T : ℕ) (hT : 1 ≤ T) (alg : Learning.Algorithm Unit α ℝ)
    (k₀ : α) (ϱ : α → ℕ → Ω → WithTop ℝ≥0) (hϱ0 : ∀ k ω, ϱ k 0 ω = 0)
    (hϱ_mono : ∀ k j, j < T → ∀ ω, ϱ k j ω ≤ ϱ k (j + 1) ω)
    (hϱ_stop : ∀ k j, j ≤ T →
      IsStoppingTime (armFiltration U Y hM.measurable_U hM.measurable_Y k) (ϱ k j))
    (hϱ_fin : ∀ k j, j ≤ T → ∀ᵐ ω ∂P, ϱ k j ω ≠ ⊤)
    (z : ℝ × ℝ → ℝ) (hz : Measurable z) (u₀ : ℝ → ℕ → I) (hu₀ : Measurable u₀)
    (u' : α → ℕ → ℝ → ℝ) (hu' : ∀ k j, Measurable (u' k j)) (m : ℕ)
    (ℓm : Ω → Fin T → ℝ) (hℓm : ∀ ω n, ℓm ω n =
      let ap : Bandits.ArrayModel.ProbSpace α ℝ := (u₀ (U ω), simReward T U Y ϱ z u' ω)
      let k := Bandits.ArrayModel.action alg n.val ap
      let cnt := Learning.pullCount (Bandits.ArrayModel.action alg) k n.val ap
      (⌈(2 : ℝ) ^ m * ((WithTop.untopD 0 (ϱ k (cnt + 1) ω) : ℝ≥0) : ℝ)⌉₊ : ℝ) / 2 ^ m -
        (⌈(2 : ℝ) ^ m * ((WithTop.untopD 0 (ϱ k cnt ω) : ℝ≥0) : ℝ)⌉₊ : ℝ) / 2 ^ m)
    (π₀ : DiscretePolicy α) (hπ₀ : π₀.grid = TimeGrid.uniform (2 ^ m) (by positivity)) :
    ∃ f : Fin π₀.grid.m → ℝ × C(I, α → ℝ) → α, (∀ i, Measurable (f i)) ∧
      ∀ᵐ ω ∂P, ∀ i : Fin π₀.grid.m,
        simArms T alg k₀ U Y ϱ z u₀ u' ω ⟨Nat.findGreatest
            (fun n ↦ ∑ r : Fin T with r.val < n, ℓm ω r ≤ ((i : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ)) T,
            Nat.lt_succ_of_le (Nat.findGreatest_le T)⟩ =
          f i (U ω, π₀.obsFrom (Y ω) (fun j ↦ Pi.single (simArms T alg k₀ U Y ϱ z u₀ u' ω
            ⟨Nat.findGreatest
              (fun n ↦ ∑ r : Fin T with r.val < n, ℓm ω r ≤ (j : ℝ) / ((2 ^ m : ℕ) : ℝ)) T,
              Nat.lt_succ_of_le (Nat.findGreatest_le T)⟩) 1) i) := by
  classical
  have hN : 0 < 2 ^ m := by positivity
  have hm : π₀.grid.m = 2 ^ m := by rw [hπ₀]; rfl
  set A := fun ω ↦ simArms T alg k₀ U Y ϱ z u₀ u' ω with hA
  set κ : ℕ → Ω → α := fun j ω ↦ A ω ⟨Nat.findGreatest
      (fun n ↦ ∑ r : Fin T with r.val < n, ℓm ω r ≤ (j : ℝ) / ((2 ^ m : ℕ) : ℝ)) T,
      Nat.lt_succ_of_le (Nat.findGreatest_le T)⟩ with hκ
  set Fset : Set Ω := {ω | ∀ k j, j ≤ T → ϱ k j ω ≠ ⊤} with hFset
  have hF : ∀ᵐ ω ∂P, ω ∈ Fset := by
    have h : ∀ᵐ ω ∂P, ∀ k j, j ≤ T → ϱ k j ω ≠ ⊤ := by
      refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ ?_
      by_cases hj : j ≤ T
      · filter_upwards [hϱ_fin k j hj] with ω h _ using h
      · exact ae_of_all _ fun ω h ↦ absurd h hj
    exact h
  -- the proportions and the own times of a sequence `c` of cell arms
  set qc : (i : ℕ) → (Fin i → α) → ℕ → α → ℝ := fun i c l ↦
    if h : l < i then Pi.single (c ⟨l, h⟩) 1 else 0 with hqc
  have hqc_nonneg : ∀ i c l k, 0 ≤ qc i c l k := by
    intro i c l k
    simp only [hqc]
    split_ifs
    · simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · exact le_rfl
  have hS_nonneg : ∀ i c k, 0 ≤ π₀.allocFrom (qc i c) i 1 k := fun i c k ↦ by
    simp only [DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (cellTime_nonneg _ _ _) (hqc_nonneg i c l k)
  set oc : (i : ℕ) → (Fin i → α) → α → ℝ≥0 := fun i c k ↦
    (π₀.allocFrom (qc i c) i 1 k).toNNReal with hoc
  -- the factorizations
  have hg := fun i c ↦ exists_measurable_arm_first_incomplete U Y hM.measurable_U
    hM.measurable_Y T alg k₀ ϱ hϱ_mono hϱ_stop z hz u₀ hu₀ u' hu' (oc i c)
  choose g hgm hgeq using hg
  have hΨ := fun i c ↦ exists_measurable_stop_of_obsFrom π₀ (qc i c) (hqc_nonneg i c) i
  choose Ψ hΨm hΨeq using hΨ
  -- the key identity on the good event
  have hkey : ∀ ω ∈ Fset, ∀ i ≤ 2 ^ m, ∀ c : Fin i → α, (∀ l : Fin i, κ l ω = c l) →
      κ i ω = g i c (U ω, fun k v ↦ Y ω k (min v (oc i c k))) := by
    intro ω hω i hi c hc
    set x : Bandits.ArrayModel.ProbSpace α ℝ := (u₀ (U ω), simReward T U Y ϱ z u' ω) with hx
    have hmono : ∀ k j, j < T → ((WithTop.untopD 0 (ϱ k j ω) : ℝ≥0) : ℝ) ≤
        ((WithTop.untopD 0 (ϱ k (j + 1) ω) : ℝ≥0) : ℝ) := fun k j hj ↦ by
      exact_mod_cast WithTop.untopD_mono (hω k (j + 1) hj) (hϱ_mono k j hj ω)
    have hcnt : ∀ n : Fin T, Learning.pullCount (Bandits.ArrayModel.action alg)
        (Bandits.ArrayModel.action alg n.val x) n.val x < T := fun n ↦
      (Learning.pullCount_le _ _ _).trans_lt n.isLt
    have hℓ : ∀ r, 0 ≤ ℓm ω r := fun r ↦ by
      rw [hℓm]
      exact sub_nonneg.2 (by gcongr; exact hmono _ _ (hcnt r))
    set ρ : α → ℕ → ℝ := fun k j ↦
      (⌈(2 : ℝ) ^ m * ((WithTop.untopD 0 (ϱ k j ω) : ℝ≥0) : ℝ)⌉₊ : ℝ) / 2 ^ m with hρ
    have hρ0 : ∀ k, ρ k 0 = 0 := fun k ↦ by simp [hρ, hϱ0]
    have hgrid : ∀ n ≤ T, ∃ c : ℕ,
        ∑ r : Fin T with r.val < n, ℓm ω r = c / ((2 ^ m : ℕ) : ℝ) := by
      intro n hn
      refine ⟨∑ k, ⌈(2 : ℝ) ^ m * ((WithTop.untopD 0 (ϱ k
        (Learning.pullCount (Bandits.ArrayModel.action alg) k n x) ω) : ℝ≥0) : ℝ)⌉₊, ?_⟩
      have hsum : ∑ r : Fin T with r.val < n, ℓm ω r = ∑ r : Fin T with r.val < n,
          (ρ (Bandits.ArrayModel.action alg r x) (Learning.pullCount
            (Bandits.ArrayModel.action alg) (Bandits.ArrayModel.action alg r x) r x + 1) -
          ρ (Bandits.ArrayModel.action alg r x) (Learning.pullCount
            (Bandits.ArrayModel.action alg) (Bandits.ArrayModel.action alg r x) r x)) :=
        Finset.sum_congr rfl fun r _ ↦ hℓm ω r
      rw [hsum, sum_filter_lt_eq_sum_range (fun _ ↦ rfl) hn
          (L := fun r ↦ ρ (Bandits.ArrayModel.action alg r x)
          (Learning.pullCount (Bandits.ArrayModel.action alg) (Bandits.ArrayModel.action alg r x)
            r x + 1) - ρ (Bandits.ArrayModel.action alg r x)
          (Learning.pullCount (Bandits.ArrayModel.action alg) (Bandits.ArrayModel.action alg r x)
            r x)),
        sum_range_lengths_eq (Bandits.ArrayModel.action alg) x ρ hρ0 n]
      simp only [hρ]
      push_cast
      rw [Finset.sum_div]
    -- the staircase path at `t_i` is the allocation of the cell arms `c`
    have hst : staircase (A ω) (ℓm ω) ((i : ℝ) / ((2 ^ m : ℕ) : ℝ)) =
        π₀.allocFrom (qc i c) i 1 := by
      rw [staircase_eq_allocFrom_cells hN π₀ hπ₀ hT (A ω) (ℓm ω) hℓ hgrid hi]
      refine allocFrom_congr π₀ (fun l hl ↦ ?_) 1
      simp only [hqc, dite_eq_left hl]
      rw [← hc ⟨l, hl⟩]
    have hℓ' : ∀ n : Fin T, ℓm ω n =
        (⌈((2 ^ m : ℕ) : ℝ) * ((WithTop.untopD 0 (ϱ (Bandits.ArrayModel.action alg n x)
          (Learning.pullCount (Bandits.ArrayModel.action alg)
            (Bandits.ArrayModel.action alg n x) n x + 1) ω) : ℝ≥0) : ℝ)⌉₊ : ℝ) /
          ((2 ^ m : ℕ) : ℝ) -
        (⌈((2 ^ m : ℕ) : ℝ) * ((WithTop.untopD 0 (ϱ (Bandits.ArrayModel.action alg n x)
          (Learning.pullCount (Bandits.ArrayModel.action alg)
            (Bandits.ArrayModel.action alg n x) n x) ω) : ℝ≥0) : ℝ)⌉₊ : ℝ) /
          ((2 ^ m : ℕ) : ℝ) := fun n ↦ by
      rw [hℓm]
      push_cast
      rfl
    obtain ⟨hcomp, hinc⟩ := findGreatest_first_incomplete hN alg x
      (fun k j ↦ ((WithTop.untopD 0 (ϱ k j ω) : ℝ≥0) : ℝ)) (fun k ↦ by simp [hϱ0])
      (fun k j ↦ NNReal.coe_nonneg _) hmono (A ω)
      (fun n hn ↦ by simp only [hA, simArms, hn, ite_true]; rfl) (ℓm ω) hℓ' i
    rw [hst] at hcomp hinc
    set nI := Nat.findGreatest (fun n ↦ ∑ r : Fin T with r.val < n, ℓm ω r ≤
      (i : ℝ) / ((2 ^ m : ℕ) : ℝ)) T with hnI
    have hnIT : nI ≤ T := Nat.findGreatest_le T
    refine hgeq i c ω nI hnIT (fun r hr ↦ ?_) (fun hn hle ↦ hinc hn ?_)
    · have hle : Learning.pullCount (Bandits.ArrayModel.action alg)
          (Bandits.ArrayModel.action alg r x) r x + 1 ≤ T := by
        have := Learning.pullCount_le (A := Bandits.ArrayModel.action alg)
          (Bandits.ArrayModel.action alg r x) r x
        omega
      exact (coe_untopD_le_iff (hω _ _ hle) (hS_nonneg i c _)).1 (hcomp r hr)
    · have hle' : Learning.pullCount (Bandits.ArrayModel.action alg)
          (Bandits.ArrayModel.action alg nI x) nI x + 1 ≤ T := by
        have := Learning.pullCount_le (A := Bandits.ArrayModel.action alg)
          (Bandits.ArrayModel.action alg nI x) nI x
        omega
      exact (coe_untopD_le_iff (hω _ _ hle') (hS_nonneg i c _)).2 hle
  -- the path observed up to `t_i`, stopped at `t_j`
  set stop : ℕ → C(I, α → ℝ) → C(I, α → ℝ) := fun j x ↦ x.comp
    ⟨fun s ↦ Set.projIcc 0 1 zero_le_one (min (s : ℝ) (π₀.grid.time j)), by fun_prop⟩ with hstop
  have hstopm : ∀ j, Measurable (stop j) := fun j ↦
    (ContinuousMap.continuous_precomp _).measurable
  have hstop_eq : ∀ ω j i, j ≤ i →
      stop j (π₀.obsFrom (Y ω) (fun l ↦ Pi.single (κ l ω) 1) i) =
        π₀.obsFrom (Y ω) (fun l ↦ Pi.single (κ l ω) 1) j := by
    intro ω j i hji
    ext s k
    simp only [hstop, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [obsFrom_eq_obsFrom_min π₀ (Y ω) _ hji s]
  -- the rules, by induction on the cells
  have hind : ∀ i ≤ 2 ^ m, ∃ f : ℕ → ℝ × C(I, α → ℝ) → α, (∀ j, Measurable (f j)) ∧
      ∀ ω ∈ Fset, ∀ j < i,
        κ j ω = f j (U ω, π₀.obsFrom (Y ω) (fun l ↦ Pi.single (κ l ω) 1) j) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ ⟨fun _ _ ↦ k₀, fun _ ↦ measurable_const,
        fun ω _ j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ i ih =>
      intro hi
      obtain ⟨f, hfm, hf⟩ := ih (by omega)
      set fi : ℝ × C(I, α → ℝ) → α := fun p ↦
        g i (fun l : Fin i ↦ f l (p.1, stop l p.2))
          (p.1, Ψ i (fun l : Fin i ↦ f l (p.1, stop l p.2)) p.2) with hfi
      have hfim : Measurable fi := by
        have h1 : Measurable fun p : (ℝ × C(I, α → ℝ)) × (Fin i → α) ↦
            g i p.2 (p.1.1, Ψ i p.2 p.1.2) :=
          measurable_from_prod_countable_left fun c ↦
            (hgm i c).comp (measurable_fst.prodMk ((hΨm i c).comp measurable_snd))
        have h2 : Measurable fun p : ℝ × C(I, α → ℝ) ↦ (fun l : Fin i ↦ f l (p.1, stop l p.2)) :=
          Measurable.of_eval fun l ↦
            (hfm l).comp (measurable_fst.prodMk ((hstopm l).comp measurable_snd))
        exact h1.comp (measurable_id.prodMk h2)
      refine ⟨Function.update f i fi, fun j ↦ ?_, fun ω hω j hj ↦ ?_⟩
      · by_cases hj : j = i
        · rw [hj, Function.update_self]
          exact hfim
        · rw [Function.update_of_ne hj]
          exact hfm j
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [Function.update_of_ne hj.ne]
          exact hf ω hω j hj
        · rw [Function.update_self]
          set c : Fin j → α := fun l ↦ κ l ω with hc
          have hcf : (fun l : Fin j ↦ f l (U ω,
              stop l (π₀.obsFrom (Y ω) (fun l ↦ Pi.single (κ l ω) 1) j))) = c := by
            funext l
            rw [hstop_eq ω l j l.isLt.le]
            exact (hf ω hω l l.isLt).symm
          have hobs : π₀.obsFrom (Y ω) (fun l ↦ Pi.single (κ l ω) 1) j =
              π₀.obsFrom (Y ω) (qc j c) j :=
            obsFrom_congr π₀ (Y ω) fun l hl ↦ by simp only [hqc, dite_eq_left hl, hc]
          change κ j ω = g j (fun l : Fin j ↦ f l (U ω,
            stop l (π₀.obsFrom (Y ω) (fun l ↦ Pi.single (κ l ω) 1) j)))
              (U ω, Ψ j (fun l : Fin j ↦ f l (U ω,
                stop l (π₀.obsFrom (Y ω) (fun l ↦ Pi.single (κ l ω) 1) j)))
                (π₀.obsFrom (Y ω) (fun l ↦ Pi.single (κ l ω) 1) j))
          rw [hcf, hobs, hΨeq j c (Y ω)]
          exact hkey ω hω j (by omega) c fun l ↦ rfl
  obtain ⟨f, hfm, hf⟩ := hind (2 ^ m) le_rfl
  refine ⟨fun i ↦ f i, fun i ↦ hfm i, ?_⟩
  filter_upwards [hF] with ω hω i
  exact hf ω hω i (hm ▸ i.isLt)

end Decisions

end Incognita.P001
