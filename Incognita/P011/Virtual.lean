/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Relations
public import Incognita.P011.BatchFn
public import Incognita.P011.Window
public import Mathlib.Logic.Function.DependsOn

/-! # P011, `lem:virtual`: the postponed learner is a deterministic batched learner

First part of [INC-P011, Lemma `lem:virtual`(i)], Step 1 of its proof: the action function
`Postponed.action alg hdet κ T n` of the postponed learner is measurable at every round, so that the
postponed learner `postponedAlg alg hdet κ T` is the deterministic learner of Definition
`def:postponed` (its policy is the Dirac mass at this action, never the fallback branch), and it is
batched on `κ` when `alg` is. Hence each learner of the postponement `Π^y` and of the full
postponement `Π^(∞)` is deterministic and batched on its grid: item (a) of the information model.

The measurability follows the paper's argument: the functions `σ_n` are compositions of the
measurable action functions of `alg` (`measurable_batchActions`); the window data (`order`,
`reorder`, `reorderInv`, `arm`) read finitely many values `σ_n(v)` of a finite set of arms
(`order_congr`, `arm_dependsOn`, `reorderInv_dependsOn`), and such functions are measurable
(`DependsOn.measurable_of_countable` of LMLExplore); the reward of `Φ_(k+1)(h)` at a round of the
window is the reward of `h` at a round that takes countably many values (`measurable_virtual`).

## Main statements

* `Incognita.P011.measurable_batchActions`, `Incognita.P011.measurable_virtual`,
  `Incognita.P011.measurable_action`: the functions `σ_n`, the virtual histories `Φ_k` and the
  actions of the postponed learner are measurable.
* `Incognita.P011.postponedAlg_policy`, `Incognita.P011.isDeterministic_postponedAlg`: the postponed
  learner plays the Dirac mass at its action; it is deterministic.
* `Incognita.P011.isBatched_postponedAlg`: it is batched on `κ` when `alg` is.
* `Incognita.P011.isBatched_postponement`, `Incognita.P011.isBatched_fullPostponement`: each learner
  of `Π^y` and of `Π^(∞)` is batched on its grid.
* `Incognita.P011.map_hist_eq_of_policy_eq`, `Incognita.P011.map_hist_postponedAlg_one`: in the
  first batch the postponed learner plays as `alg`, so `H_(κ.t 1)` has the same law under both
  (item (ii) for `k = 1`, Step 2).

What remains of Lemma `lem:virtual` (its frozen statements `Incognita.Statements.P011.virtual` and
`virtual_full`): item (b) of the information model (Steps 1c–1e: two grids with the same first ends
give the same actions) and the induction step of item (ii) (Steps 3–4).
-/

@[expose] public section

open MeasureTheory Learning

namespace Incognita.P011

open Incognita.BatchedBandits Incognita.BatchedBandits.Postponed

section Measurability

variable {α : Type*} [MeasurableSpace α]

/-- [INC-P011, proof of Lemma `lem:virtual`, Step 1] The actions `σ n v` of a deterministic
learner after the history `v` (with dummy rewards) are measurable in `v`: they are compositions of
its measurable action functions. -/
lemma measurable_batchActions (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic) (m n : ℕ) :
    Measurable fun v : Hist Unit α ℝ m ↦ batchActions alg hdet v n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have : (fun v : Hist Unit α ℝ m ↦ batchActions alg hdet v n) = fun v ↦
        @Algorithm.nextAction _ _ _ _ _ _ alg hdet n
          (dummyHist v (fun i : Fin n ↦ batchActions alg hdet v i), ()) := by
      funext v
      rw [batchActions]
    rw [this]
    refine (@Algorithm.measurable_nextAction _ _ _ _ _ _ alg hdet n).comp
      ((Measurable.of_eval fun i ↦ ?_).prodMk measurable_const)
    unfold dummyHist
    by_cases hi : (i : ℕ) < m
    · simp only [hi, dite_true]
      exact measurable_pi_apply _
    · simp only [hi, dite_false]
      exact measurable_const.prodMk ((ih i i.isLt).prodMk measurable_const)

end Measurability

section Congr

variable {α : Type*} [DecidableEq α] [Fintype α] {σ σ' : ℕ → α} {s T : ℕ} (L : ℝ)

/-- The list `order` of a window depends on the actions only through those of the window. -/
lemma order_congr (h : ∀ i, s ≤ i → i < T → σ i = σ' i) : order σ s T L = order σ' s T L := by
  have hw : ∀ c, windowCount σ s T c = windowCount σ' s T c := windowCount_congr h
  have hF : frequent σ s T L = frequent σ' s T L := by
    ext c
    simp only [frequent, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [scale, hw]
  have hmem : ∀ n ∈ List.range' s (T - s), σ n = σ' n := fun n hn ↦ by
    rw [List.mem_range'_1] at hn
    exact h n hn.1 (by omega)
  unfold order
  rw [hF]
  congr 1 <;> exact List.filter_congr fun n hn ↦ by rw [hmem n hn]

/-- The actions `a'_n` read the actions `σ` only before `max T (n + 1)`. -/
lemma arm_dependsOn (n : ℕ) :
    DependsOn (fun σ : ℕ → α ↦ arm σ s T L n) (Set.Iio (max T (n + 1))) := by
  intro σ σ' h
  simp only [Set.mem_Iio] at h
  have ho := order_congr L (σ := σ) (σ' := σ') (s := s) (T := T) fun i _ hi ↦
    h i (lt_max_of_lt_left hi)
  have hr : reorder σ s T L n = reorder σ' s T L n := by simp only [reorder, ho]
  change σ (reorder σ s T L n) = σ' (reorder σ' s T L n)
  rw [← hr]
  apply h
  unfold reorder
  split_ifs with hn
  · have hlt : n - s < (order σ' s T L).length := by rw [length_order]; omega
    rw [ho, List.getD_eq_getElem _ _ hlt]
    have := List.mem_range'_1.1 ((order_perm σ' s T L).mem_iff.1 (List.getElem_mem hlt))
    omega
  · omega

/-- The inverse `ρ_v⁻¹ i` reads the actions `σ` only before `T`. -/
lemma reorderInv_dependsOn (i : ℕ) :
    DependsOn (fun σ : ℕ → α ↦ reorderInv σ s T L i) (Set.Iio T) := by
  intro σ σ' h
  simp only [Set.mem_Iio] at h
  simp only [reorderInv, order_congr L (σ := σ) (σ' := σ') (s := s) (T := T) fun i _ hi ↦ h i hi]

end Congr

section Action

variable {α : Type*} [DecidableEq α] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {K : ℕ} (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic) (κ : Grid K) (T : ℕ → ℕ)

/-- [INC-P011, proof of Lemma `lem:virtual`, Step 1] The virtual histories `Φ_k` are measurable:
in the batch `k + 1`, each round of `Φ_(k+1)(h)` is the action `σ_i(v)` and the reward of `h` at
the round `ρ_v⁻¹ i`, which takes finitely many values, each selected by finitely many actions. -/
lemma measurable_virtual (k : ℕ) : Measurable (virtual alg hdet κ T k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih =>
    rcases k with _ | k
    · exact measurable_id
    have hV : Measurable fun h : Hist Unit α ℝ (κ.t (k + 2)) ↦
        virtual alg hdet κ T (k + 1) (Fin.take _ (κ.strictMono.monotone (by omega)) h) :=
      ih.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hσ : ∀ j, Measurable fun h : Hist Unit α ℝ (κ.t (k + 2)) ↦ batchActions alg hdet
        (virtual alg hdet κ T (k + 1) (Fin.take _ (κ.strictMono.monotone (by omega)) h)) j :=
      fun j ↦ (measurable_batchActions alg hdet _ j).comp hV
    refine Measurable.of_eval fun i ↦ ?_
    simp only [virtual]
    by_cases hi : (i : ℕ) < κ.t (k + 1)
    · simp only [hi, dite_true]
      exact (measurable_pi_apply _).comp hV
    · simp only [hi, dite_false]
      have hJ := ((reorderInv_dependsOn (1 + Real.log (κ.t (k + 1))) (s := κ.t (k + 1))
        (T := T (k + 1)) i).measurable_of_countable (Set.finite_Iio _)).comp
        (measurable_pi_iff.mpr hσ)
      refine measurable_const.prodMk ((hσ i).prodMk ?_)
      exact (measurable_from_prod_countable_left
        (f := fun p : Hist Unit α ℝ (κ.t (k + 2)) × ℕ ↦ LMLExplore.Bandits.histReward p.1 p.2)
        fun j ↦ (measurable_pi_apply j).comp (LMLExplore.Bandits.measurable_histReward _)).comp
        (measurable_id.prodMk hJ)

/-- [INC-P011, Lemma `lem:virtual`(i), Step 1] The action function of the postponed learner at
every round is measurable. -/
lemma measurable_action (n : ℕ) : Measurable (action alg hdet κ T n) := by
  unfold action
  by_cases hn : n < κ.t 1
  · simp only [hn, ite_true]
    exact @Algorithm.measurable_nextAction _ _ _ _ _ _ alg hdet n
  · simp only [hn, ite_false]
    refine ((arm_dependsOn _ n).measurable_of_countable (Set.finite_Iio _)).comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    exact (measurable_batchActions alg hdet _ i).comp ((measurable_virtual alg hdet κ T _).comp
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).comp measurable_fst))

/-- [INC-P011, Lemma `lem:virtual`(i)] The postponed learner is deterministic: its policy at the
round `n` is the Dirac mass at `Postponed.action … n`. -/
lemma postponedAlg_policy (n : ℕ) :
    (postponedAlg alg hdet κ T).policy n =
      ProbabilityTheory.Kernel.deterministic (action alg hdet κ T n)
        (measurable_action alg hdet κ T n) := by
  simp only [postponedAlg, measurable_action, dite_true]

/-- [INC-P011, Lemma `lem:virtual`(i)] The postponed learner is a deterministic learner. -/
lemma isDeterministic_postponedAlg : (postponedAlg alg hdet κ T).IsDeterministic :=
  ⟨fun n ↦ ⟨action alg hdet κ T n, measurable_action alg hdet κ T n,
    postponedAlg_policy alg hdet κ T n⟩⟩

/-- [INC-P011, proof of Lemma `lem:virtual`, Steps 1b and 3a] The postponed learner of a learner
batched on `κ` is batched on `κ`: in the first batch it plays as `alg`, and in the batch `k + 1`,
`k ≥ 1`, its action reads only the first `κ.t k` rounds of the history. -/
lemma isBatched_postponedAlg (halg : IsBatched alg κ) :
    IsBatched (postponedAlg alg hdet κ T) κ := by
  refine isBatched_iff.mpr fun ℓ n h1 h2 h h' ha hy ↦ ?_
  rw [postponedAlg_policy, ProbabilityTheory.Kernel.deterministic_apply,
    ProbabilityTheory.Kernel.deterministic_apply]
  congr 1
  unfold action
  by_cases hn : n < κ.t 1
  · simp only [hn, ite_true]
    have := hdet
    exact nextAction_eq_of_isBatched halg h1 h2 h h' ha hy
  · simp only [hn, ite_false]
    have hb : κ.batchOf n - 1 = ℓ := by rw [κ.batchOf_eq_iff.mpr ⟨h1, h2⟩]; rfl
    have htake : Fin.take _ (κ.t_batchOf_sub_one_le n) h =
        Fin.take _ (κ.t_batchOf_sub_one_le n) h' := by
      funext i
      rw [Fin.take_apply, Fin.take_apply]
      refine Prod.ext rfl (Prod.ext (ha _) (hy _ ?_))
      have := i.isLt
      have h3 : κ.t (κ.batchOf n - 1) = κ.t ℓ := congrArg κ.t hb
      simp only [Fin.val_castLE]
      omega
    rw [htake]

omit [DecidableEq α] [Fintype α] [MeasurableSingletonClass α] in
/-- Two learners with the same policies at the rounds `n < N` give the history of the first `N`
rounds the same law, in every environment. -/
lemma map_hist_eq_of_policy_eq {alg alg' : Algorithm Unit α ℝ} (e : Environment Unit α ℝ)
    {N : ℕ} (h : ∀ n < N, alg.policy n = alg'.policy n) :
    (trajMeasure alg e).map (IT.hist N) = (trajMeasure alg' e).map (IT.hist N) := by
  rw [← ((IT.isAlgEnvSeq_trajMeasure alg e).isAlgEnvSeqUntil_of_policy_eq h).map_history,
    (IT.isAlgEnvSeq_trajMeasure alg e).map_history N]

/-- [INC-P011, proof of Lemma `lem:virtual`, Step 2] In the first batch of `κ` the postponed
learner plays as `alg`, so the history of the first `κ.t 1` rounds has the same law under both
(Lemma `lem:virtual`(ii) for `k = 1`, where `Φ_1` is the identity). -/
lemma map_hist_postponedAlg_one (e : Environment Unit α ℝ) :
    (trajMeasure (postponedAlg alg hdet κ T) e).map (IT.hist (κ.t 1)) =
      (trajMeasure alg e).map (IT.hist (κ.t 1)) := by
  refine map_hist_eq_of_policy_eq e fun n hn ↦ ?_
  rw [postponedAlg_policy, @Algorithm.policy_eq_deterministic _ _ _ _ _ _ alg hdet n]
  congr 1
  funext h
  simp only [action, hn, ite_true]

end Action

variable {α : Type*} [DecidableEq α] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {K : ℕ}

/-- [INC-P011, Lemma `lem:virtual`(i), Step 1b] Each learner `π^(y),g` of the postponement is
batched on its grid `g`: it is batched on the thinned grid `g̃`, whose ends are ends of `g`
(Lemma `lem:thinned`(i)). -/
lemma isBatched_postponement {y : ℝ} (hy : 1 < y) {π : Grid K → Algorithm Unit α ℝ}
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : InfoModel (0 : ℕ∞) π) (g : Grid K) :
    IsBatched (postponement π hdet hy g) g :=
  (isBatched_postponedAlg _ _ _ _ (hπ.isBatched _)).of_isFiner
    fun _ ⟨k, hk⟩ ↦ hk ▸ (thinned_grid hy g).1 k

/-- [INC-P011, Lemma `lem:virtual`(i), Step 1e] Each learner `π^(∞),g` of the full postponement is
batched on its grid `g`. -/
lemma isBatched_fullPostponement {π : Grid K → Algorithm Unit α ℝ}
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : InfoModel (0 : ℕ∞) π) (g : Grid K) :
    IsBatched (fullPostponement π hdet g) g :=
  isBatched_postponedAlg _ _ _ _ (hπ.isBatched g)

end Incognita.P011
