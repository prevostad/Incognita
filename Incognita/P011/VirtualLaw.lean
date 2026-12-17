/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Kernel.CompProdMap
public import Incognita.P011.VirtualModel

/-! # P011, `lem:virtual`(ii): the virtual history has the law of the original history

[INC-P011, Lemma `lem:virtual`(ii), Steps 2–3 of its proof]. Under the law of the postponed learner,
the virtual history `Φ_k(H_(κ.t k))` has the law of the history `H_(κ.t k)` of the original learner
(`map_virtual_eq`). By induction on `k`: in the batch `k + 1`, the postponed learner plays the
actions `a'_n(V)`, `V = Φ_k(H_(κ.t k))`, and its rewards are, given `H_(κ.t k)`, independent with
the laws `ν (a'_n(V))` (Lemma `lem:batchfn`, through `hasCondDistrib_batch_rewards`). Read in the
order `ρ_V⁻¹`, they are independent with the laws `ν (σ_n(V))`, the conditional law of the rewards
of the original learner given its history `V` (`map_pi_reorder`); the virtual history `Φ_(k+1)` is
a fixed function of `V` and of these rewards, and so is the history of the original learner of its
history at `κ.t k` and of its rewards.

## Main statements

* `Incognita.P011.reorder_reorderInv`, `Incognita.P011.reorderInv_reorder`: `ρ_v` and `ρ_v⁻¹` are
  inverse bijections.
* `Incognita.P011.action_ae_eq_batchActions`: for a deterministic learner batched on `κ`, the action
  of a round of the batch `k + 1` is `σ_n(H_(κ.t k))` (`batchActions`) almost surely.
* `Incognita.P011.map_virtual_succ`, `Incognita.P011.map_virtual_eq`: the law of the virtual
  history.
* `Incognita.P011.virtual`, `Incognita.P011.virtual_full`: the frozen statements
  `Incognita.Statements.P011.virtual` and `virtual_full` (Lemma `lem:virtual`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

namespace Incognita.P011

open Incognita.BatchedBandits Incognita.BatchedBandits.Postponed

section Reorder

variable {α : Type*} [DecidableEq α] [Fintype α] (σ : ℕ → α) (s T : ℕ) (L : ℝ)

/-- The rounds of the window in the new order are distinct. -/
lemma order_nodup : (order σ s T L).Nodup :=
  (order_perm σ s T L).nodup_iff.2 List.nodup_range'

/-- `ρ_v` maps the window into itself. -/
lemma reorder_mem {n : ℕ} (h1 : s ≤ n) (h2 : n < T) :
    s ≤ reorder σ s T L n ∧ reorder σ s T L n < T := by
  have hlt : n - s < (order σ s T L).length := by rw [length_order]; omega
  have := List.mem_range'_1.1 ((order_perm σ s T L).mem_iff.1 (List.getElem_mem hlt))
  simp only [reorder, h1, h2, and_self, ite_true, List.getD_eq_getElem _ _ hlt]
  omega

/-- `ρ_v⁻¹` maps the window into itself. -/
lemma reorderInv_mem {n : ℕ} (h1 : s ≤ n) (h2 : n < T) :
    s ≤ reorderInv σ s T L n ∧ reorderInv σ s T L n < T := by
  have hmem : n ∈ order σ s T L :=
    (order_perm σ s T L).mem_iff.2 (List.mem_range'_1.2 ⟨h1, by omega⟩)
  have := List.idxOf_lt_length_of_mem hmem
  rw [length_order] at this
  simp only [reorderInv, h1, h2, and_self, ite_true]
  omega

/-- `ρ_v ∘ ρ_v⁻¹ = id`. -/
lemma reorder_reorderInv (n : ℕ) : reorder σ s T L (reorderInv σ s T L n) = n := by
  by_cases h : s ≤ n ∧ n < T
  · obtain ⟨h1, h2⟩ := reorderInv_mem σ s T L h.1 h.2
    have hmem : n ∈ order σ s T L :=
      (order_perm σ s T L).mem_iff.2 (List.mem_range'_1.2 ⟨h.1, by omega⟩)
    have hlt := List.idxOf_lt_length_of_mem hmem
    rw [show reorderInv σ s T L n = s + (order σ s T L).idxOf n from ite_eq_left h] at h1 h2 ⊢
    rw [reorder, ite_eq_left ⟨h1, h2⟩, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hlt,
      List.getElem_idxOf]
  · simp only [reorder, reorderInv, h, ite_false]

/-- `ρ_v⁻¹ ∘ ρ_v = id`. -/
lemma reorderInv_reorder (n : ℕ) : reorderInv σ s T L (reorder σ s T L n) = n := by
  by_cases h : s ≤ n ∧ n < T
  · obtain ⟨h1, h2⟩ := reorder_mem σ s T L h.1 h.2
    have hlt : n - s < (order σ s T L).length := by rw [length_order]; omega
    rw [show reorder σ s T L n = (order σ s T L)[n - s] by
      rw [reorder, ite_eq_left h, List.getD_eq_getElem _ _ hlt]] at h1 h2 ⊢
    rw [reorderInv, ite_eq_left ⟨h1, h2⟩, (order_nodup σ s T L).idxOf_getElem]
    omega
  · simp only [reorder, reorderInv, h, ite_false]

/-- The bijection `ρ_v` of a window `[s, T)` inside `[s, e)`, as a permutation of `Fin (e - s)`. -/
lemma exists_equiv_reorder {e : ℕ} (hsT : s ≤ T) (hTe : T ≤ e) :
    ∃ E : Fin (e - s) ≃ Fin (e - s), (∀ i, s + (E i : ℕ) = reorder σ s T L (s + i)) ∧
      ∀ j, s + (E.symm j : ℕ) = reorderInv σ s T L (s + j) := by
  have hr : ∀ i : Fin (e - s), s ≤ reorder σ s T L (s + i) ∧ reorder σ s T L (s + i) < e :=
    fun i ↦ by
      by_cases hi : (s + i : ℕ) < T
      · have := reorder_mem σ s T L (by omega) hi
        omega
      · simp only [reorder, hi, and_false, ite_false]
        omega
  have hr' : ∀ j : Fin (e - s),
      s ≤ reorderInv σ s T L (s + j) ∧ reorderInv σ s T L (s + j) < e := fun j ↦ by
    by_cases hj : (s + j : ℕ) < T
    · have := reorderInv_mem σ s T L (by omega) hj
      omega
    · simp only [reorderInv, hj, and_false, ite_false]
      omega
  refine ⟨{ toFun := fun i ↦ ⟨reorder σ s T L (s + i) - s, by have := hr i; omega⟩
            invFun := fun j ↦ ⟨reorderInv σ s T L (s + j) - s, by have := hr' j; omega⟩
            left_inv := fun i ↦ ?_
            right_inv := fun j ↦ ?_ }, fun i ↦ ?_, fun j ↦ ?_⟩
  · ext
    have := hr i
    simp only [show s + (reorder σ s T L (s + i) - s) = reorder σ s T L (s + i) by omega,
      reorderInv_reorder]
    omega
  · ext
    have := hr' j
    simp only [show s + (reorderInv σ s T L (s + j) - s) = reorderInv σ s T L (s + j) by omega,
      reorder_reorderInv]
    omega
  · have := hr i
    simp only [Equiv.coe_fn_mk]
    omega
  · have := hr' j
    simp only [Equiv.coe_fn_symm_mk]
    omega

end Reorder

section Law

variable {α : Type*} [DecidableEq α] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {K : ℕ}

omit [DecidableEq α] [Fintype α] in
/-- [INC-P011, proof of Lemma `lem:batchfn`, Steps 1–2, with the functions `batchActions`] On a
trajectory whose actions are those of a deterministic learner batched on `κ`, the action of a round
`n` of the batch `k + 1` is `σ_n(H_(κ.t k))`. -/
lemma action_eq_batchActions_of_nextAction {alg : Algorithm Unit α ℝ}
    (hdet : alg.IsDeterministic) {κ : Grid K} (halg : IsBatched alg κ) {k : ℕ}
    {ω : ℕ → Round Unit α ℝ}
    (hω : ∀ n, (ω n).action = @Algorithm.nextAction _ _ _ _ _ _ alg hdet n (IT.hist n ω, ())) :
    ∀ n, κ.t k ≤ n → n < κ.t (k + 1) →
      (ω n).action = batchActions alg hdet (IT.hist (κ.t k) ω) n := by
  have := hdet
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 h2
    rw [hω n, batchActions]
    refine nextAction_eq_of_isBatched halg h1 h2 _ _ (fun i ↦ ?_) (fun i hi ↦ ?_)
    · simp only [dummyHist]
      split_ifs with hi
      · rfl
      · exact ih i i.isLt (by omega) (by omega)
    · simp only [dummyHist, hi, dite_true]
      rfl

omit [DecidableEq α] [Fintype α] in
/-- [INC-P011, Lemma `lem:batchfn`(i), with the functions `batchActions`] For a deterministic
learner batched on `κ`, almost surely, the action of every round `n` of the batch `k + 1` is
`σ_n(H_(κ.t k))`. -/
lemma action_ae_eq_batchActions [Countable α] {alg : Algorithm Unit α ℝ}
    (hdet : alg.IsDeterministic)
    {κ : Grid K} (halg : IsBatched alg κ) (k : ℕ) (ν : Kernel α ℝ) [IsMarkovKernel ν] :
    ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), ∀ n, κ.t k ≤ n → n < κ.t (k + 1) →
      IT.action n ω = batchActions alg hdet (IT.hist (κ.t k) ω) n := by
  have := hdet
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure alg
    (Environment.bandit ν)).action_ae_all_eq_nextAction] with ω hω
  exact action_eq_batchActions_of_nextAction hdet halg hω

/-- The actions `a'_n(Φ_k(h))` of the postponed learner in the batch `k + 1` are measurable
functions of the history `h` of the first `κ.t k` rounds. -/
lemma measurable_arm_virtual (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic) (κ : Grid K)
    (T : ℕ → ℕ) (k n : ℕ) :
    Measurable fun h : Hist Unit α ℝ (κ.t k) ↦ arm (batchActions alg hdet
      (virtual alg hdet κ T k h)) (κ.t k) (T k) (1 + Real.log (κ.t k)) n :=
  ((arm_dependsOn _ n).measurable_of_countable (Set.finite_Iio _)).comp
    (measurable_pi_iff.mpr fun i ↦ (measurable_batchActions alg hdet _ i).comp
      (measurable_virtual alg hdet κ T k))

/-- Under the law of the postponed learner, almost surely, the action of every round `n` of the
batch `k + 1`, `k ≥ 1`, is `a'_n(Φ_k(H_(κ.t k)))`. -/
lemma action_ae_eq_arm (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic) (κ : Grid K)
    (T : ℕ → ℕ) (ν : Kernel α ℝ) [IsMarkovKernel ν] {k : ℕ}
    (hk : 1 ≤ k) :
    ∀ᵐ ω ∂(trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)), ∀ n,
      κ.t k ≤ n → n < κ.t (k + 1) → IT.action n ω = arm (batchActions alg hdet
        (virtual alg hdet κ T k (IT.hist (κ.t k) ω))) (κ.t k) (T k) (1 + Real.log (κ.t k)) n := by
  have := isDeterministic_postponedAlg alg hdet κ T
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure (postponedAlg alg hdet κ T)
    (Environment.bandit ν)).action_ae_all_eq_nextAction] with ω hω n h1 h2
  rw [hω n, nextAction_postponedAlg, action_eq_arm hdet hk h1 h2]
  rfl

omit [MeasurableSingletonClass α] in
/-- [INC-P011, proof of Lemma `lem:virtual`, Step 3b] Rewards independent with the laws
`ν (a'_(s+i))`, `a'_n = σ (ρ n)`, read in the order `ρ⁻¹`, are independent with the laws
`ν (σ (s + j))`. -/
lemma map_pi_arm (ν : Kernel α ℝ) [IsMarkovKernel ν] (σ : ℕ → α) (s T : ℕ) (L : ℝ) {e : ℕ}
    (E : Fin (e - s) ≃ Fin (e - s)) (hE : ∀ i, s + (E i : ℕ) = reorder σ s T L (s + i)) :
    (Measure.pi fun i : Fin (e - s) ↦ ν (arm σ s T L (s + i))).map (fun y j ↦ y (E.symm j)) =
      Measure.pi fun j : Fin (e - s) ↦ ν (σ (s + j)) := by
  have hμ : (fun i : Fin (e - s) ↦ ν (arm σ s T L (s + i))) = fun i ↦ ν (σ (s + E i)) := by
    funext i
    rw [arm, ← hE i]
  rw [hμ]
  exact (measurePreserving_arrowCongr' (fun i ↦ ν (σ (s + E i)))
    (fun j : Fin (e - s) ↦ ν (σ (s + j))) E
    (MeasurableEquiv.refl ℝ) fun i ↦ MeasurePreserving.id _).map_eq

/-- [INC-P011, proof of Lemma `lem:virtual`, Step 3] The induction step of item (ii): if
`Φ_(k+1)(H_(κ.t (k + 1)))` has under the postponed learner the law of `H_(κ.t (k + 1))` under
`alg`, then the same holds at `κ.t (k + 2)`, when `alg` is batched on `κ` and the window lies in the
batch. -/
lemma map_virtual_succ (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic) (κ : Grid K)
    {T : ℕ → ℕ} (halg : IsBatched alg κ) {k : ℕ} (hT1 : κ.t (k + 1) ≤ T (k + 1))
    (hT2 : T (k + 1) ≤ κ.t (k + 2)) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (ih : (trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)).map
        (fun ω ↦ virtual alg hdet κ T (k + 1) (IT.hist (κ.t (k + 1)) ω)) =
      (trajMeasure alg (Environment.bandit ν)).map (IT.hist (κ.t (k + 1)))) :
    (trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)).map
        (fun ω ↦ virtual alg hdet κ T (k + 2) (IT.hist (κ.t (k + 2)) ω)) =
      (trajMeasure alg (Environment.bandit ν)).map (IT.hist (κ.t (k + 2))) := by
  have hse : κ.t (k + 1) < κ.t (k + 2) := κ.strictMono (by omega)
  have hΦm := measurable_virtual alg hdet κ T (k + 1)
  -- the conditional laws of the rewards of the batch, for `alg` and for the postponed learner
  obtain ⟨η, hηm, hη⟩ := exists_kernel_pi (fun i : Fin (κ.t (k + 2) - κ.t (k + 1)) ↦
    ν.comap (fun v ↦ batchActions alg hdet v (κ.t (k + 1) + i))
      (measurable_batchActions alg hdet _ _))
  obtain ⟨η', hηm', hη'⟩ := exists_kernel_pi (fun i : Fin (κ.t (k + 2) - κ.t (k + 1)) ↦
    ν.comap (fun h ↦ arm (batchActions alg hdet (virtual alg hdet κ T (k + 1) h)) (κ.t (k + 1))
      (T (k + 1)) (1 + Real.log (κ.t (k + 1))) (κ.t (k + 1) + i))
      (measurable_arm_virtual alg hdet κ T (k + 1) _))
  have hP := hasCondDistrib_batch_rewards ν alg (s := κ.t (k + 1)) (e := κ.t (k + 2))
    (fun n v ↦ batchActions alg hdet v n) (fun n ↦ measurable_batchActions alg hdet _ n)
    (fun n h1 h2 ↦ by
      filter_upwards [action_ae_eq_batchActions hdet halg (k + 1) ν] with ω hω using hω n h1 h2)
    (κ.t (k + 2) - κ.t (k + 1)) (by omega) η hηm fun v ↦ hη v
  have hP' := hasCondDistrib_batch_rewards ν (postponedAlg alg hdet κ T) (s := κ.t (k + 1))
    (e := κ.t (k + 2))
    (fun n h ↦ arm (batchActions alg hdet (virtual alg hdet κ T (k + 1) h)) (κ.t (k + 1))
      (T (k + 1)) (1 + Real.log (κ.t (k + 1))) n)
    (fun n ↦ measurable_arm_virtual alg hdet κ T (k + 1) n)
    (fun n h1 h2 ↦ by
      filter_upwards [action_ae_eq_arm alg hdet κ T ν (k := k + 1) (by omega)] with ω hω
      using hω n h1 h2)
    (κ.t (k + 2) - κ.t (k + 1)) (by omega) η' hηm' fun v ↦ hη' v
  -- the permutations `ρ_v`
  choose E hE1 hE2 using fun v : Hist Unit α ℝ (κ.t (k + 1)) ↦ exists_equiv_reorder
    (batchActions alg hdet v) (κ.t (k + 1)) (T (k + 1)) (1 + Real.log (κ.t (k + 1)))
    (e := κ.t (k + 2)) hT1 hT2
  have hG : ∀ j, Measurable fun h : Hist Unit α ℝ (κ.t (k + 1)) ↦
      (E (virtual alg hdet κ T (k + 1) h)).symm j := by
    intro j
    have hR : Measurable fun h : Hist Unit α ℝ (κ.t (k + 1)) ↦ reorderInv (batchActions alg hdet
        (virtual alg hdet κ T (k + 1) h)) (κ.t (k + 1)) (T (k + 1))
        (1 + Real.log (κ.t (k + 1))) (κ.t (k + 1) + j) :=
      ((reorderInv_dependsOn _ _).measurable_of_countable (Set.finite_Iio _)).comp
        (measurable_pi_iff.mpr fun i ↦ (measurable_batchActions alg hdet _ i).comp hΦm)
    refine measurable_to_countable' fun x ↦ ?_
    have : (fun h ↦ (E (virtual alg hdet κ T (k + 1) h)).symm j) ⁻¹' {x} =
        (fun h : Hist Unit α ℝ (κ.t (k + 1)) ↦ reorderInv (batchActions alg hdet
          (virtual alg hdet κ T (k + 1) h)) (κ.t (k + 1)) (T (k + 1))
          (1 + Real.log (κ.t (k + 1))) (κ.t (k + 1) + j)) ⁻¹' {κ.t (k + 1) + x} := by
      ext h
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hE2, Nat.add_left_cancel_iff,
        Fin.val_inj]
    rw [this]
    exact hR (measurableSet_singleton _)
  -- the maps
  set X : (ℕ → Round Unit α ℝ) → Hist Unit α ℝ (κ.t (k + 1)) ×
      (Fin (κ.t (k + 2) - κ.t (k + 1)) → ℝ) := fun ω ↦
        (IT.hist (κ.t (k + 1)) ω, fun i ↦ IT.feedback (κ.t (k + 1) + i) ω) with hXdef
  clear_value X
  set g : Hist Unit α ℝ (κ.t (k + 1)) × (Fin (κ.t (k + 2) - κ.t (k + 1)) → ℝ) →
      (Fin (κ.t (k + 2) - κ.t (k + 1)) → ℝ) :=
    fun p j ↦ p.2 ((E (virtual alg hdet κ T (k + 1) p.1)).symm j) with hgdef
  clear_value g
  set G : Hist Unit α ℝ (κ.t (k + 1)) × (Fin (κ.t (k + 2) - κ.t (k + 1)) → ℝ) →
      Hist Unit α ℝ (κ.t (k + 2)) :=
    fun p i ↦ if hi : (i : ℕ) < κ.t (k + 1) then p.1 ⟨i, hi⟩ else
      ((), batchActions alg hdet p.1 i, p.2 ⟨i - κ.t (k + 1), by have := i.isLt; omega⟩)
    with hGdef
  clear_value G
  have hX : Measurable X := by
    rw [hXdef]
    exact (IT.measurable_hist _).prodMk (measurable_pi_iff.mpr fun i ↦ IT.measurable_feedback _)
  have hg : Measurable g := by
    rw [hgdef]
    exact measurable_pi_iff.mpr fun j ↦ (measurable_from_prod_countable_left
      (f := fun q : (Fin (κ.t (k + 2) - κ.t (k + 1)) → ℝ) × Fin (κ.t (k + 2) - κ.t (k + 1)) ↦
        q.1 q.2) fun i ↦ measurable_pi_apply i).comp
        (measurable_snd.prodMk ((hG j).comp measurable_fst))
  have hΨ : Measurable fun p ↦ (virtual alg hdet κ T (k + 1) p.1, g p) :=
    (hΦm.comp measurable_fst).prodMk hg
  have hGm : Measurable G := by
    rw [hGdef]
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : (i : ℕ) < κ.t (k + 1)
    · simp only [hi, dite_true]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [hi, dite_false]
      exact measurable_const.prodMk (((measurable_batchActions alg hdet _ _).comp
        measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd))
  -- Step 3b: the fibres
  have hfib : ∀ h, (η' h).map (fun y ↦ g (h, y)) = η (virtual alg hdet κ T (k + 1) h) := by
    intro h
    rw [hη', hη, hgdef]
    simp only [Kernel.comap_apply]
    exact map_pi_arm ν (batchActions alg hdet (virtual alg hdet κ T (k + 1) h)) _ _ _ (E _)
      (hE1 _)
  -- Step 3c: the joint laws
  have key : ((trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)).map X).map
      (fun p ↦ (virtual alg hdet κ T (k + 1) p.1, g p)) =
      (trajMeasure alg (Environment.bandit ν)).map X := by
    have e1 : (trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)).map X =
        ((trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)).map
          (IT.hist (κ.t (k + 1)))) ⊗ₘ η' := by
      rw [hXdef]
      exact hP'.map_eq
    have e2 : (trajMeasure alg (Environment.bandit ν)).map X =
        ((trajMeasure alg (Environment.bandit ν)).map (IT.hist (κ.t (k + 1)))) ⊗ₘ η := by
      rw [hXdef]
      exact hP.map_eq
    rw [e1, e2, Measure.map_compProd_of_map_fiber _ η' η hΦm hg hfib,
      Measure.map_map hΦm (IT.measurable_hist _)]
    exact congrArg (· ⊗ₘ η) ih
  -- the histories as functions of the batch
  have hid' : (fun ω ↦ virtual alg hdet κ T (k + 2) (IT.hist (κ.t (k + 2)) ω)) =
      G ∘ (fun p ↦ (virtual alg hdet κ T (k + 1) p.1, g p)) ∘ X := by
    funext ω i
    have htake : Fin.take (κ.t (k + 1)) hse.le (IT.hist (κ.t (k + 2)) ω) =
        IT.hist (κ.t (k + 1)) ω := rfl
    simp only [Function.comp, virtual, hXdef, hgdef, hGdef]
    by_cases hi : (i : ℕ) < κ.t (k + 1)
    · simp only [hi, dite_true]
      rw [htake]
    · simp only [hi, dite_false]
      rw [htake]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      dsimp only
      have h2 := hE2 (virtual alg hdet κ T (k + 1) (IT.hist (κ.t (k + 1)) ω))
        ⟨i - κ.t (k + 1), by have := i.isLt; omega⟩
      simp only [Nat.add_sub_cancel' (not_lt.1 hi)] at h2
      rw [← h2, LMLExplore.Bandits.histReward_def, dite_eq_left (by omega)]
      rfl
  have hid : IT.hist (κ.t (k + 2)) =ᵐ[trajMeasure alg (Environment.bandit ν)] G ∘ X := by
    filter_upwards [action_ae_eq_batchActions hdet halg (k + 1) ν] with ω hω
    funext i
    simp only [Function.comp, hXdef, hGdef]
    by_cases hi : (i : ℕ) < κ.t (k + 1)
    · simp only [hi, dite_true]
      rfl
    · simp only [hi, dite_false]
      refine Prod.ext rfl (Prod.ext (hω i (not_lt.1 hi) i.isLt) ?_)
      change (ω i).feedback = (ω (κ.t (k + 1) + (i - κ.t (k + 1)))).feedback
      rw [Nat.add_sub_cancel' (not_lt.1 hi)]
  rw [hid', ← Measure.map_map hGm (hΨ.comp hX), ← Measure.map_map hΨ hX, key,
    Measure.map_map hGm hX]
  exact Measure.map_congr hid.symm

/-- [INC-P011, Lemma `lem:virtual`(ii), the laws, Steps 2–3] For a deterministic learner `alg`
batched on `κ` and windows inside their batches, the virtual history `Φ_k(H_(κ.t k))` has, under
the postponed learner, the law of `H_(κ.t k)` under `alg`, for every `k ≥ 1`. -/
lemma map_virtual_eq (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic) (κ : Grid K)
    {T : ℕ → ℕ} (halg : IsBatched alg κ) (hT : ∀ j, 1 ≤ j → κ.t j ≤ T j ∧ T j ≤ κ.t (j + 1))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (k : ℕ) (hk : 1 ≤ k) :
    (trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)).map
        (fun ω ↦ virtual alg hdet κ T k (IT.hist (κ.t k) ω)) =
      (trajMeasure alg (Environment.bandit ν)).map (IT.hist (κ.t k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · exact map_hist_postponedAlg_one alg hdet κ T _
    · exact map_virtual_succ alg hdet κ halg (hT (k + 1) (by omega)).1 (hT (k + 1) (by omega)).2 ν
        (ih (by omega))

end Law

/-- [INC-P011, Lemma `lem:virtual`(i)–(ii), the postponement `Π^y`] Let `y ∈ (1, ∞)` and `Π` a
deterministic learner of `𝓜_0`. Then (i) the postponement `Π^y` is a deterministic learner of
`𝓜_0` (`virtual_model`); (ii) for every grid `g`, every instance `ν` and every `k ≥ 1`, the law of
`Φ_k(H_(t̃_k))` under `P_(ν, π^(y),g)` is the law of `H_(t̃_k)` under `P_(ν, π^g̃)`
(`map_virtual_eq`), and, for every arm `c`, `N_c(t̃_k)` takes the same value on `H_(t̃_k)` and on
`Φ_k(H_(t̃_k))`, `P_(ν, π^(y),g)`-almost surely (`virtual_counts`). The hypothesis `K ≥ 2` is not
used. -/
theorem virtual {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) {y : ℝ} (hy : 1 < y)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π) :
    ((∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (n : ℕ),
        Measurable (Incognita.BatchedBandits.Postponed.action (π (g.thin hy)) (hdet _)
          (g.thin hy) (fun j ↦ ⌈((g.thin hy).t j : ℝ) ^ y⌉₊) n)) ∧
      (∀ g, (Incognita.BatchedBandits.postponement π hdet hy g).IsDeterministic) ∧
      Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (Incognita.BatchedBandits.postponement π hdet hy)) ∧
    ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α))
      (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (k : ℕ), 1 ≤ k →
      (Learning.trajMeasure (Incognita.BatchedBandits.postponement π hdet hy g)
          (Learning.Environment.bandit ν)).map
          (fun ω ↦ Incognita.BatchedBandits.Postponed.virtual (π (g.thin hy)) (hdet _) (g.thin hy)
            (fun j ↦ ⌈((g.thin hy).t j : ℝ) ^ y⌉₊) k (Learning.IT.hist ((g.thin hy).t k) ω)) =
        (Learning.trajMeasure (π (g.thin hy)) (Learning.Environment.bandit ν)).map
          (Learning.IT.hist ((g.thin hy).t k)) ∧
      ∀ c : α, ∀ᵐ ω ∂(Learning.trajMeasure (Incognita.BatchedBandits.postponement π hdet hy g)
          (Learning.Environment.bandit ν)),
        Learning.pullCount' _ (Learning.IT.hist ((g.thin hy).t k) ω) c =
          Learning.pullCount' _
            (Incognita.BatchedBandits.Postponed.virtual (π (g.thin hy)) (hdet _) (g.thin hy)
              (fun j ↦ ⌈((g.thin hy).t j : ℝ) ^ y⌉₊) k (Learning.IT.hist ((g.thin hy).t k) ω))
            c :=
  ⟨virtual_model hy π hdet hπ, fun g ν _ k hk ↦
    ⟨map_virtual_eq _ _ _ (hπ.isBatched _) (fun j hj ↦ ⟨((thinned_grid hy g).2 j hj).1.le,
      ((thinned_grid hy g).2 j hj).2⟩) ν k hk, fun c ↦ virtual_counts hy π hdet g ν k c⟩⟩

/-- [INC-P011, Lemma `lem:virtual`(i)–(ii), the full postponement `Π^(∞)`] Let `Π` be a
deterministic learner of `𝓜_0`. Then (i) the full postponement `Π^(∞)` is a deterministic learner
of `𝓜_1` (`virtual_full_model`); (ii) for every grid `g`, every instance `ν` and every `k ≥ 1`, the
law of `Φ_k(H_(t_k))` under `P_(ν, π^(∞),g)` is the law of `H_(t_k)` under `P_(ν, π^g)`
(`map_virtual_eq`), and the counts `N_c(t_k)` of `H_(t_k)` and of `Φ_k(H_(t_k))` coincide almost
surely (`virtual_full_counts`). The hypothesis `K ≥ 2` is not used. -/
theorem virtual_full {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π) :
    ((∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (n : ℕ),
        Measurable (Incognita.BatchedBandits.Postponed.action (π g) (hdet g) g
          (fun j ↦ g.t (j + 1)) n)) ∧
      (∀ g, (Incognita.BatchedBandits.fullPostponement π hdet g).IsDeterministic) ∧
      Incognita.BatchedBandits.InfoModel (1 : ℕ∞)
        (Incognita.BatchedBandits.fullPostponement π hdet)) ∧
    ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α))
      (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (k : ℕ), 1 ≤ k →
      (Learning.trajMeasure (Incognita.BatchedBandits.fullPostponement π hdet g)
          (Learning.Environment.bandit ν)).map
          (fun ω ↦ Incognita.BatchedBandits.Postponed.virtual (π g) (hdet g) g
            (fun j ↦ g.t (j + 1)) k (Learning.IT.hist (g.t k) ω)) =
        (Learning.trajMeasure (π g) (Learning.Environment.bandit ν)).map
          (Learning.IT.hist (g.t k)) ∧
      ∀ c : α, ∀ᵐ ω ∂(Learning.trajMeasure (Incognita.BatchedBandits.fullPostponement π hdet g)
          (Learning.Environment.bandit ν)),
        Learning.pullCount' _ (Learning.IT.hist (g.t k) ω) c =
          Learning.pullCount' _
            (Incognita.BatchedBandits.Postponed.virtual (π g) (hdet g) g
              (fun j ↦ g.t (j + 1)) k (Learning.IT.hist (g.t k) ω)) c :=
  ⟨virtual_full_model π hdet hπ, fun g ν _ k hk ↦
    ⟨map_virtual_eq _ _ _ (hπ.isBatched g) (fun j _ ↦ ⟨(g.strictMono (Nat.lt_succ_self j)).le,
      le_rfl⟩) ν k hk, fun c ↦ virtual_full_counts π hdet g ν k c⟩⟩

end Incognita.P011
