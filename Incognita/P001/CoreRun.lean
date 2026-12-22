/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.Stacks
public import Incognita.P001.BridgeBatched
public import Incognita.P001.DenseRefine
public import Incognita.P001.TransferContinuous
public import Incognita.StochasticBandits.ScreenCorePolicy
public import Mathlib.Topology.Algebra.Order.Floor

/-! # P001: the discretization of a batched policy follows the policy, path by path

The deterministic part of the proof of `thm:u-transfer`(ii) [INC-P001, Steps 1 to 3]. The
discretization `π_T[m₀, σ]` (`ScreenCore.coreArm`) of a policy `π` is run on rewards read on an
array `x` (the `(i + 1)`-th pull of `k` returns `x k i`). No probability appears here: the reward
array, its interpolated and rescaled partial sums `ẑ`, and the limit `z` are arbitrary.

* In a batch of `R` rounds with proportions `p`, each arm `k` is pulled `p_k R` times up to `K`
  (`abs_card_batchArm_sub_le`, `abs_pullCount_coreArmOf_sub_le`).
* The proportions of the batch `n` are the rule `F_n` applied to the path observed before it
  (`coreProps_eq_rule`); the arm of the round `s` depends only on earlier rewards (`coreArm_congr`).
* The observed path is an observed path of the limit game, on the paths `ẑ`, for the proportions
  `(N(t_{i+1}) - N(t_i)) / (T (t_{i+1} - t_i))` of the pulls (`obsPathOf_eq_obsFrom`).
* If `T → ∞` and `ẑ → z` uniformly on compact sets, then `N_k(T)/T → τ_k(1)`, `τ` the allocation of
  `π` on the paths `z` (`tendsto_pullCount_coreArm`).
-/

@[expose] public section

open Filter Finset Learning Topology

open scoped NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.ScreenCore

section Batches

variable {α : Type*} [Fintype α] (π : DiscretePolicy α)

lemma batchStart_zero (T : ℕ) : batchStart π T 0 = 0 := by simp [batchStart, time_zero]

lemma batchStart_m (T : ℕ) : batchStart π T π.grid.m = T := by simp [batchStart, time_m]

/-- The batch of a round `s` between the starts of the batches `i` and `i + 1` is `i`. -/
lemma batchIndex_eq {T s i : ℕ} (hi : i < π.grid.m) (h1 : batchStart π T i ≤ s)
    (h2 : i + 1 < π.grid.m → s < batchStart π T (i + 1)) : batchIndex π T s = i := by
  have h : (Ico 1 π.grid.m).filter (fun j ↦ batchStart π T j ≤ s) = Ico 1 (i + 1) := by
    ext j
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨hj1, hj⟩, hs⟩
      refine ⟨hj1, ?_⟩
      by_contra hc
      have h3 := (batchStart_mono π T (show i + 1 ≤ j by omega)).trans hs
      have h4 := h2 (by omega)
      omega
    · rintro ⟨hj1, hj⟩
      exact ⟨⟨hj1, by omega⟩, (batchStart_mono π T (by omega)).trans h1⟩
  rw [batchIndex, h, Nat.card_Ico, Nat.add_sub_cancel]

/-- The batch of the round `s` is a batch that starts at or before `s`. -/
lemma batchIndex_spec (T s : ℕ) :
    batchIndex π T s < π.grid.m ∧ batchStart π T (batchIndex π T s) ≤ s := by
  have hm : π.grid.m ≠ 0 := fun h ↦ by simpa [h, time_zero] using time_m π.grid
  set i := Nat.findGreatest (fun j ↦ batchStart π T j ≤ s) (π.grid.m - 1)
  have hi : i ≤ π.grid.m - 1 := Nat.findGreatest_le _
  have h1 : batchStart π T i ≤ s :=
    Nat.findGreatest_spec (P := fun j ↦ batchStart π T j ≤ s) (Nat.zero_le _)
      (by rw [batchStart_zero]; exact Nat.zero_le _)
  rw [batchIndex_eq π (by omega) h1 fun h ↦ not_le.1 (Nat.findGreatest_is_greatest
    (P := fun j ↦ batchStart π T j ≤ s) (Nat.lt_succ_self i) (by omega))]
  exact ⟨by omega, h1⟩

/-- A round before the start of the batch `n` belongs to a batch `< n`. -/
lemma batchIndex_lt {T s n : ℕ} (hs : s < batchStart π T n) : batchIndex π T s < n := by
  by_contra h
  exact absurd ((batchStart_mono π T (not_lt.1 h)).trans (batchIndex_spec π T s).2)
    (not_le.2 hs)

end Batches

section Counts

variable {α : Type*} [Fintype α] [Nonempty α] (e : α ≃ Fin (Fintype.card α))

/-- In a batch of `R ≥ ∑ c` rounds, the arm `k` is pulled at least `c k` times. -/
lemma le_card_batchArm [DecidableEq α] {c : α → ℕ} {R : ℕ} (hc : ∑ k, c k ≤ R) (k : α) :
    c k ≤ ((range R).filter fun o ↦ batchArm e c o = k).card := by
  set S := ∑ k' ∈ univ.filter (fun k' ↦ e k' < e k), c k' with hS
  have hsum : ∑ k' ∈ univ.filter (fun k' ↦ e k' ≤ e k), c k' = c k + S := by
    rw [show univ.filter (fun k' ↦ e k' ≤ e k) = insert k (univ.filter fun k' ↦ e k' < e k) by
      ext j; simp [le_iff_eq_or_lt], sum_insert (by simp)]
  have hle : c k + S ≤ R := hsum ▸ (sum_le_sum_of_subset (filter_subset _ _)).trans hc
  -- `k` is pulled at the offsets `o ∈ [S, S + c k)`
  calc c k = (Ico S (S + c k)).card := by simp
    _ ≤ _ := card_le_card fun o ho ↦ by
      rw [mem_Ico] at ho
      refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
      have hmem : e k ∈ (univ.filter fun j ↦
          o < ∑ k' ∈ univ.filter (fun k' ↦ e k' ≤ e j), c k').image e :=
        mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, by rw [hsum]; omega⟩)
      unfold batchArm firstIn
      rw [dite_eq_left ⟨_, hmem⟩, Equiv.symm_apply_eq]
      refine le_antisymm (min'_le _ _ hmem) (le_min' _ _ _ fun j hj ↦ ?_)
      obtain ⟨j, hj', rfl⟩ := mem_image.1 hj
      by_contra hlt
      refine absurd ((mem_filter.1 hj').2) (not_lt.2 (le_trans ?_ ho.1))
      exact sum_le_sum_of_subset (monotone_filter_right _ fun k' _ h ↦ h.trans_lt (not_le.1 hlt))

/-- **Pulls of a batch**: in a batch of `R` rounds with proportions `p` in the simplex, where each
arm `j` is assigned `⌊p_j R⌋` pulls, the number of pulls of `k` is `p_k R` up to `K`. -/
lemma abs_card_batchArm_sub_le [DecidableEq α] {p : α → ℝ} (hp : p ∈ LMLExplore.simplex α) (R : ℕ)
    (k : α) :
    |(((range R).filter fun o ↦ batchArm e (fun j ↦ ⌊p j * R⌋₊) o = k).card : ℝ) - p k * R| ≤
      Fintype.card α := by
  obtain ⟨hp0, hp1⟩ := LMLExplore.mem_simplex_iff.1 hp
  set n : α → ℕ := fun j ↦ ((range R).filter fun o ↦ batchArm e (fun j ↦ ⌊p j * R⌋₊) o = j).card
    with hn
  have hc : ∑ j, ⌊p j * R⌋₊ ≤ R := by
    have : ((∑ j, ⌊p j * R⌋₊ : ℕ) : ℝ) ≤ R := by
      push_cast
      calc ∑ j, (⌊p j * R⌋₊ : ℝ) ≤ ∑ j, p j * R :=
            sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg (hp0 j) (Nat.cast_nonneg _))
        _ = R := by rw [← sum_mul, hp1, one_mul]
    exact_mod_cast this
  have hlow : ∀ j, 0 ≤ (n j : ℝ) - p j * R + 1 := fun j ↦ by
    have h1 : ((⌊p j * R⌋₊ : ℕ) : ℝ) ≤ n j := Nat.cast_le.2 (le_card_batchArm e hc j)
    linarith [Nat.lt_floor_add_one (p j * (R : ℝ))]
  have hsum : ∑ j, ((n j : ℝ) - p j * R + 1) = Fintype.card α := by
    have h1 : ∑ j, n j = R := by
      rw [← card_eq_sum_card_fiberwise (fun _ _ ↦ mem_coe.2 (mem_univ _)), card_range]
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hp1, ← Nat.cast_sum, h1]; simp
  have hup := single_le_sum (fun j _ ↦ hlow j) (mem_univ k)
  rw [hsum] at hup
  have hcard : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  exact abs_le.2 ⟨by linarith [hlow k], by linarith⟩

variable [DecidableEq α] (π : DiscretePolicy α)

/-- The pulls of `k` in the batch `i`, of `R_i` rounds, are `q_{i,k} R_i` up to `K`. -/
lemma abs_pullCount_coreArmOf_sub_le {T i : ℕ} (hi : i < π.grid.m) {q : ℕ → α → ℝ}
    (hq : q i ∈ LMLExplore.simplex α) (k : α) :
    |((pullCount (fun j (_ : Unit) ↦ coreArmOf e π T q j) k (batchStart π T (i + 1)) () : ℝ) -
        pullCount (fun j (_ : Unit) ↦ coreArmOf e π T q j) k (batchStart π T i) ()) -
      q i k * (batchStart π T (i + 1) - batchStart π T i : ℕ)| ≤ Fintype.card α := by
  set a := batchStart π T i with ha
  set R := batchStart π T (i + 1) - a with hR
  have hb : batchStart π T (i + 1) = a + R := by
    have : a ≤ batchStart π T (i + 1) := batchStart_mono π T (Nat.le_succ i)
    omega
  have hcount : pullCount (fun j (_ : Unit) ↦ coreArmOf e π T q j) k (a + R) () =
      pullCount (fun j (_ : Unit) ↦ coreArmOf e π T q j) k a () +
        ((range R).filter fun o ↦ batchArm e (fun j ↦ ⌊q i j * R⌋₊) o = k).card := by
    simp only [pullCount, card_filter]
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun o ho ↦ ?_
    have hidx : batchIndex π T (a + o) = i :=
      batchIndex_eq π hi (Nat.le_add_right _ _) fun _ ↦ by
        rw [hb]; exact Nat.add_lt_add_left (mem_range.1 ho) a
    simp only [coreArmOf, hidx, ← ha, ← hR, Nat.add_sub_cancel_left]
  rw [hb, hcount, Nat.cast_add, add_sub_cancel_left]
  exact abs_card_batchArm_sub_le e hq R k

end Counts

section Recursion

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (e : α ≃ Fin (Fintype.card α))
  (π : DiscretePolicy α)

lemma coreProps_of_lt (T : ℕ) (m₀ sc u : ℝ) (y : ℕ → α → ℝ) {j n N : ℕ} (hj : j < n)
    (hnN : n ≤ N) : coreProps e π T m₀ sc u y N j = coreProps e π T m₀ sc u y n j := by
  induction N, hnN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [← ih]
    simp [coreProps, (hj.trans_le hN).ne]

/-- The proportions of the batch `n` are the rule `F_n` applied to the path observed before it. -/
lemma coreProps_eq_rule (T : ℕ) (m₀ sc u : ℝ) (y : ℕ → α → ℝ) {n : ℕ} (hn : n < π.grid.m) :
    coreProps e π T m₀ sc u y π.grid.m n =
      π.rule ⟨n, hn⟩ (u, obsPathOf π T m₀ sc y (coreArm e π T m₀ sc u y) n) := by
  rw [coreProps_of_lt e π T m₀ sc u y (Nat.lt_succ_self n) hn]
  simp only [coreProps, ite_true, hn, dite_true]
  congr 2
  exact obsPathOf_congr π T m₀ sc y fun s hs ↦ by
    simp only [coreArm, coreArmOf, coreProps_of_lt e π T m₀ sc u y (batchIndex_lt π hs) hn.le]

/-- The proportions of the batches `≤ n` depend only on the rewards of the batches `< n`. -/
lemma coreProps_congr (T : ℕ) (m₀ sc u : ℝ) {y y' : ℕ → α → ℝ} {n : ℕ}
    (h : ∀ s < batchStart π T n, y s = y' s) :
    coreProps e π T m₀ sc u y (n + 1) = coreProps e π T m₀ sc u y' (n + 1) := by
  have hprev : coreProps e π T m₀ sc u y n = coreProps e π T m₀ sc u y' n := by
    cases n with
    | zero => rfl
    | succ n =>
      exact coreProps_congr T m₀ sc u fun s hs ↦
        h s (hs.trans_le (batchStart_mono π T (Nat.le_succ n)))
  have hobs : ∀ v, obsPathOf π T m₀ sc y v n = obsPathOf π T m₀ sc y' v n := fun v ↦ by
    ext t k
    exact congrArg _ (sum_congr rfl fun s hs ↦ by rw [h s (mem_range.1 (mem_filter.1 hs).1)])
  funext j
  simp only [coreProps, hprev, hobs]

/-- **Causality**: the arm of the round `s` depends only on the rewards of the rounds `< s`. -/
lemma coreArm_congr (T : ℕ) (m₀ sc u : ℝ) {y y' : ℕ → α → ℝ} {s : ℕ}
    (h : ∀ s' < s, y s' = y' s') : coreArm e π T m₀ sc u y s = coreArm e π T m₀ sc u y' s := by
  have hi := (batchIndex_spec π T s).1
  simp only [coreArm, coreArmOf]
  rw [coreProps_of_lt e π T m₀ sc u y (Nat.lt_succ_self _) hi,
    coreProps_of_lt e π T m₀ sc u y' (Nat.lt_succ_self _) hi,
    coreProps_congr e π T m₀ sc u fun s' hs' ↦
      h s' (hs'.trans_le (batchIndex_spec π T s).2)]

end Recursion

section Path

variable {α : Type*} [Fintype α] [DecidableEq α] (π : DiscretePolicy α)

/-- The clock lies between `0` and the proportion of the pulls before the batch `n`. -/
lemma clockOf_mem_Icc (T : ℕ) (v : ℕ → α) (n : ℕ) (t : ℝ) (k : α) :
    clockOf π T v n t k ∈
      Set.Icc 0 ((pullCount (fun j (_ : Unit) ↦ v j) k (batchStart π T n) () : ℝ) / T) := by
  set N : ℕ → ℝ := fun i ↦ pullCount (fun j (_ : Unit) ↦ v j) k (batchStart π T i) () with hN
  have hD : ∀ i, 0 ≤ (N (i + 1) - N i) / T := fun i ↦ div_nonneg (sub_nonneg.2 (Nat.cast_le.2
    (monotone_pullCount k () (batchStart_mono π T (Nat.le_succ i))))) (Nat.cast_nonneg _)
  have hΔ : ∀ i, 0 ≤ π.grid.time (i + 1) - π.grid.time i := fun i ↦
    sub_nonneg.2 (time_mono _ (Nat.le_succ i))
  constructor
  · exact sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (cellTime_nonneg _ _ _) (hΔ i)) (hD i)
  · calc clockOf π T v n t k ≤ ∑ i ∈ range n, (N (i + 1) - N i) / T :=
          sum_le_sum fun i _ ↦ mul_le_of_le_one_left (hD i)
            (div_le_one_of_le₀ (cellTime_le _ _ _) (hΔ i))
      _ = N n / T := by
          rw [← sum_div, sum_range_sub, show N 0 = 0 by simp [hN, batchStart_zero], sub_zero]

/-- **The observed path of the discretization is an observed path of the limit game.** Let the
rounds `s < T` pull `v s` and return the entry `x k i` of an array at the `(i + 1)`-th pull of `k`,
and let `z_k` be a continuous path equal to the interpolated and rescaled partial sums of
`x_k - m₀` on `[0, 1]`. The path `X̂` observed before the batch `n` is the path `z ∘ τ` of the limit
game, for the proportions of the pulls. -/
lemma obsPathOf_eq_obsFrom {T : ℕ} (hT : 0 < T) {m₀ sc : ℝ} {x : α → ℕ → ℝ} {y : ℕ → α → ℝ}
    {v : ℕ → α}
    (hy : ∀ s < T, y s (v s) = x (v s) (pullCount (fun j (_ : Unit) ↦ v j) (v s) s ()))
    {z : α → C(ℝ≥0, ℝ)} (hz : ∀ k, ∀ c : ℝ≥0, c ≤ 1 → z k c =
      (sc * √T)⁻¹ * ∑ i ∈ range T, (x k i - m₀) * min (max ((c : ℝ) * T - i) 0) 1)
    {n : ℕ} (hn : n ≤ π.grid.m) :
    obsPathOf π T m₀ sc y v n = π.obsFrom z (fun i k ↦
      ((pullCount (fun j (_ : Unit) ↦ v j) k (batchStart π T (i + 1)) () : ℝ) -
        pullCount (fun j (_ : Unit) ↦ v j) k (batchStart π T i) ()) / T /
          (π.grid.time (i + 1) - π.grid.time i)) n := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hbn : batchStart π T n ≤ T := (batchStart_mono π T hn).trans (batchStart_m π T).le
  ext t k
  simp only [obsPathOf, DiscretePolicy.obsFrom, ContinuousMap.coe_mk]
  -- the clock is the allocation of the limit game for the proportions of the pulls
  rw [show π.allocFrom _ n t k = clockOf π T v n t k by
    simp only [clockOf, DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun i _ ↦ by ring]
  obtain ⟨hc0, hc1⟩ := clockOf_mem_Icc π T v n t k
  set c := clockOf π T v n t k with hc
  set N := pullCount (fun j (_ : Unit) ↦ v j) k (batchStart π T n) () with hN
  have hNT : N ≤ T := (pullCount_le k _ ()).trans hbn
  have hc1' : c ≤ 1 := hc1.trans (div_le_one_of_le₀ (Nat.cast_le.2 hNT) hTpos.le)
  rw [hz k _ (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc0]; exact hc1'),
    Real.coe_toNNReal _ hc0]
  congr 1
  set g : ℕ → ℝ := fun i ↦ (x k i - m₀) * min (max (c * T - i) 0) 1 with hg
  have h1 := Incognita.P000.sum_filter_eq_sum_range_pullCount (A := fun j (_ : Unit) ↦ v j)
    (Y := fun s _ ↦ g (pullCount (fun j (_ : Unit) ↦ v j) (v s) s ())) (ω := ())
    (fun _ i ↦ g i) (fun _ ↦ rfl) (fun r ↦ r) k (batchStart π T n)
  have h2 : ∑ i ∈ range N, g i = ∑ i ∈ range T, g i := by
    refine sum_subset (range_mono hNT) fun i _ hi ↦ ?_
    have hi' : (N : ℝ) ≤ i := Nat.cast_le.2 (not_lt.1 fun h ↦ hi (mem_range.2 h))
    simp [hg, max_eq_right (sub_nonpos.2 (((le_div_iff₀ hTpos).1 hc1).trans hi'))]
  rw [← h2, ← h1]
  refine sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hs1, rfl⟩ := mem_filter.1 hs
  rw [hy s ((mem_range.1 hs1).trans_le hbn)]

end Path

section Convergence

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (e : α ≃ Fin (Fintype.card α))
  (π : DiscretePolicy α)

/-- **The discretization follows the policy, path by path** [INC-P001, proof of `thm:u-transfer`,
Step 3]. Let `u` be a randomization at which every rule of `π` is continuous in the stopped observed
path. Along a filter with `T → ∞`, let the discretization `π_T[m₀, σ]` be run with `u` on rewards
read on an array `x`, and let the interpolated and rescaled partial sums `ẑ` of `x - m₀` converge to
`z`, uniformly on compact sets. Then the proportion of the pulls of `k` converges to `τ_k(1)`, the
allocation of `π` run with `u` on the paths `z`. The proof is by induction on the batches. -/
lemma tendsto_pullCount_coreArm {u : ℝ}
    (hu : ∀ i : Fin π.grid.m, Continuous fun x : C(I, α → ℝ) ↦
      π.rule i (u, x.comp ⟨fun s ↦ min s (π.grid.t i.castSucc), by fun_prop⟩))
    {ι : Type*} {L : Filter ι} {T : ι → ℕ} (hT : Tendsto T L atTop) {m₀ sc : ι → ℝ}
    {x : ι → α → ℕ → ℝ} {y : ι → ℕ → α → ℝ} {v : ι → ℕ → α}
    (hv : ∀ l, v l = coreArm e π (T l) (m₀ l) (sc l) u (y l))
    (hy : ∀ l, ∀ s < T l, y l s (v l s) =
      x l (v l s) (pullCount (fun j (_ : Unit) ↦ v l j) (v l s) s ()))
    {zT : ι → α → C(ℝ≥0, ℝ)} (hzT : ∀ᶠ l in L, ∀ k, ∀ c : ℝ≥0, c ≤ 1 → zT l k c =
      (sc l * √(T l))⁻¹ * ∑ i ∈ range (T l), (x l k i - m₀ l) * min (max ((c : ℝ) * T l - i) 0) 1)
    {z : α → C(ℝ≥0, ℝ)} (hz : Tendsto zT L (𝓝 z)) (k : α) :
    Tendsto (fun l ↦ (pullCount (fun j (_ : Unit) ↦ v l j) k (T l) () : ℝ) / T l) L
      (𝓝 (π.alloc u z 1 k)) := by
  set N : ι → ℕ → α → ℝ := fun l i k ↦
    pullCount (fun j (_ : Unit) ↦ v l j) k (batchStart π (T l) i) () with hN
  set q : ι → ℕ → α → ℝ := fun l i k ↦
    (N l (i + 1) k - N l i k) / T l / (π.grid.time (i + 1) - π.grid.time i) with hq
  have hTpos : ∀ᶠ l in L, 0 < T l := hT.eventually_gt_atTop 0
  have hTr : Tendsto (fun l ↦ (T l : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp hT
  -- the proportions of the pulls converge, batch after batch
  have key : ∀ i < π.grid.m, Tendsto (fun l ↦ q l i) L (𝓝 (π.props u z i)) := fun i ↦ by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    intro hi
    have hΔ : 0 < π.grid.time (i + 1) - π.grid.time i := sub_pos.2 (time_lt_time_succ _ hi)
    -- the observed paths converge
    have hobs : Tendsto (fun l ↦ π.obsFrom (zT l) (q l) i) L
        (𝓝 (π.obsFrom z (π.props u z) i)) := by
      have h1 : Tendsto (fun l j ↦ if j < i then q l j else 0) L
          (𝓝 fun j ↦ if j < i then π.props u z j else 0) := by
        refine tendsto_pi_nhds.2 fun j ↦ ?_
        by_cases hj : j < i
        · simpa only [hj, ite_true] using ih j hj (hj.trans hi)
        · simpa only [hj, ite_false] using tendsto_const_nhds
      have h2 := ((continuous_obsFrom π i).tendsto _).comp (hz.prodMk_nhds h1)
      rw [obsFrom_congr π z (q' := π.props u z) fun j hj ↦ by simp only [hj, ite_true]] at h2
      exact h2.congr fun l ↦ obsFrom_congr π (zT l) fun j hj ↦ by simp only [hj, ite_true]
    -- so do the proportions chosen by the rule
    have hstop : ∀ (w : α → C(ℝ≥0, ℝ)) (p : ℕ → α → ℝ),
        π.rule ⟨i, hi⟩ (u, π.obsFrom w p i) = π.rule ⟨i, hi⟩ (u, (π.obsFrom w p i).comp
          ⟨fun s ↦ min s (π.grid.t (⟨i, hi⟩ : Fin π.grid.m).castSucc), by fun_prop⟩) := by
      intro w p
      conv_lhs => rw [obsFrom_eq_stop π w p le_rfl hi.le]
      rfl
    have hrule : Tendsto (fun l ↦ coreProps e π (T l) (m₀ l) (sc l) u (y l) π.grid.m i) L
        (𝓝 (π.props u z i)) := by
      rw [props_of_lt π u z hi, hstop]
      refine (((hu ⟨i, hi⟩).tendsto _).comp hobs).congr' ?_
      filter_upwards [hTpos, hzT] with l hl hzl
      rw [coreProps_eq_rule e π (T l) _ _ u (y l) hi, ← hv l,
        obsPathOf_eq_obsFrom π hl (hy l) hzl hi.le, hstop]
      rfl
    refine tendsto_pi_nhds.2 fun k ↦ ?_
    -- the batch has `(t_{i+1} - t_i) T` rounds
    have hR : Tendsto (fun l ↦
        ((batchStart π (T l) (i + 1) - batchStart π (T l) i : ℕ) : ℝ) / T l) L
        (𝓝 (π.grid.time (i + 1) - π.grid.time i)) := by
      have hbs := fun j ↦ (tendsto_nat_floor_mul_div_atTop (time_nonneg π.grid j)).comp hTr
      refine ((hbs (i + 1)).sub (hbs i)).congr fun l ↦ ?_
      rw [Nat.cast_sub (batchStart_mono π (T l) (Nat.le_succ i)), sub_div]
      rfl
    have h1 := ((tendsto_pi_nhds.1 hrule k).mul hR).div_const
      (π.grid.time (i + 1) - π.grid.time i)
    rw [mul_div_cancel_right₀ _ hΔ.ne'] at h1
    refine tendsto_of_tendsto_of_dist h1 ?_
    have h0 : Tendsto (fun l ↦ (Fintype.card α : ℝ) / T l /
        (π.grid.time (i + 1) - π.grid.time i)) L (𝓝 0) := by
      simpa using (hTr.const_div_atTop (Fintype.card α : ℝ)).div_const _
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h0
    filter_upwards [hTpos] with l hl
    have hl' : (0 : ℝ) < T l := Nat.cast_pos.2 hl
    have hmem : coreProps e π (T l) (m₀ l) (sc l) u (y l) π.grid.m i ∈ LMLExplore.simplex α := by
      rw [coreProps_eq_rule e π (T l) _ _ u (y l) hi]
      exact π.rule_mem _ _
    have hb := abs_pullCount_coreArmOf_sub_le e π (T := T l) hi hmem k
    rw [show (fun j (_ : Unit) ↦ coreArmOf e π (T l)
      (coreProps e π (T l) (m₀ l) (sc l) u (y l) π.grid.m) j) = fun j _ ↦ v l j by
        rw [hv l]; rfl] at hb
    rw [Real.dist_eq, abs_sub_comm, ← mul_div_assoc, ← sub_div, ← sub_div, abs_div, abs_div,
      abs_of_pos hl', abs_of_pos hΔ]
    gcongr
  -- the pulls at the end are the sum over the batches
  have hsum : ∀ l, ∑ i ∈ range π.grid.m, (π.grid.time (i + 1) - π.grid.time i) * q l i k =
      (pullCount (fun j (_ : Unit) ↦ v l j) k (T l) () : ℝ) / T l := fun l ↦ by
    have h1 : ∀ i ∈ range π.grid.m, (π.grid.time (i + 1) - π.grid.time i) * q l i k =
        (N l (i + 1) k - N l i k) / T l := fun i hi ↦
      mul_div_cancel₀ _ (sub_pos.2 (time_lt_time_succ _ (mem_range.1 hi))).ne'
    rw [sum_congr rfl h1, ← sum_div, sum_range_sub (fun i ↦ N l i k)]
    simp [hN, batchStart_zero, batchStart_m]
  have halloc : π.alloc u z 1 k =
      ∑ i ∈ range π.grid.m, (π.grid.time (i + 1) - π.grid.time i) * π.props u z i k := by
    simp only [DiscretePolicy.alloc, DiscretePolicy.allocFrom, ContinuousMap.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun i _ ↦ by
      rw [cellTime_of_ge _ (show _ ≤ ((1 : I) : ℝ) from time_le_one π.grid (i + 1))]
  rw [halloc]
  exact (tendsto_finsetSum _ fun i hi ↦
    (tendsto_pi_nhds.1 (key i (mem_range.1 hi)) k).const_mul _).congr hsum

end Convergence

end Incognita.P001
