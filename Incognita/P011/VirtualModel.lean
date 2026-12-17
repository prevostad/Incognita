/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P011.Virtual
public import Incognita.P011.Prefix

/-! # P011, `lem:virtual`(i): the information models of the postponements

[INC-P011, Lemma `lem:virtual`(i), Steps 1c–1e of its proof]. The action of the postponed learner
at a round `n` of the batch `k + 1` of its grid `κ` reads the grid only through its first `k` ends,
the window ends `T j`, `j ≤ k`, and the policies of the original learner at the rounds before
`κ.t (k + 1)` (`action_congr`). Hence:

* the postponement `Π^y` of a deterministic learner of `𝓜_0` is in `𝓜_0`
  (`infoModel_postponement`): two grids with the same ends smaller than `n + 1` have thinned grids
  with the same ends smaller than `n + 1` (Lemma `lem:thinned`(ii));
* the full postponement `Π^(∞)` is in `𝓜_1` (`infoModel_fullPostponement`): its window end
  `T_ℓ = t (ℓ + 1)` is the next end of the grid.

Histories of the same length on two grids have types `Hist (κ.t k)` and `Hist (κ'.t k)` that are
not definitionally equal; the congruence lemmas compare them index by index.

## Main statements

* `Incognita.P011.batchActions_congr`, `Incognita.P011.virtual_congr`,
  `Incognita.P011.action_congr`: the functions `σ_n`, the virtual histories `Φ_k` and the actions
  of two postponed learners coincide when their data coincide.
* `Incognita.P011.virtual_model`, `Incognita.P011.virtual_full_model`: item (i) of the frozen
  statements `Incognita.Statements.P011.virtual` and `virtual_full`.
-/

@[expose] public section

open MeasureTheory Learning

namespace Incognita.P011

open Incognita.BatchedBandits Incognita.BatchedBandits.Postponed

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Two histories of the same length that agree index by index have the same rewards. -/
lemma histReward_congr {m m' : ℕ} (e : m = m') (v : Hist Unit α ℝ m) (v' : Hist Unit α ℝ m')
    (hv : ∀ i (hi : i < m) (hi' : i < m'), v ⟨i, hi⟩ = v' ⟨i, hi'⟩) (j : ℕ) :
    LMLExplore.Bandits.histReward v j = LMLExplore.Bandits.histReward v' j := by
  subst e
  obtain rfl : v = v' := funext fun i ↦ hv i i.isLt i.isLt
  rfl

/-- The actions `σ n v` of two deterministic learners with the same policies at the rounds
`n < N`, after two histories of the same length that agree index by index, coincide at the rounds
`n < N`. -/
lemma batchActions_congr {alg alg' : Algorithm Unit α ℝ} (hdet : alg.IsDeterministic)
    (hdet' : alg'.IsDeterministic) {m m' : ℕ} (e : m = m') (v : Hist Unit α ℝ m)
    (v' : Hist Unit α ℝ m') (hv : ∀ i (hi : i < m) (hi' : i < m'), v ⟨i, hi⟩ = v' ⟨i, hi'⟩)
    {N : ℕ} (hpol : ∀ i < N, alg.policy i = alg'.policy i) :
    ∀ n < N, batchActions alg hdet v n = batchActions alg' hdet' v' n := by
  subst e
  obtain rfl : v = v' := funext fun i ↦ hv i i.isLt i.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have := hdet
    have := hdet'
    rw [batchActions, batchActions, nextAction_eq_of_policy_eq (hpol n hn)]
    congr 3
    funext i
    exact ih i i.isLt (i.isLt.trans hn)

variable [DecidableEq α] [Fintype α] {K : ℕ}

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- `ρ_v⁻¹` with the same window and the same actions before the window end. -/
lemma reorderInv_congr {σ σ' : ℕ → α} {s s' T T' : ℕ} {L L' : ℝ} (hs : s = s') (hT : T = T')
    (hL : L = L') (h : ∀ j < T, σ j = σ' j) (i : ℕ) :
    reorderInv σ s T L i = reorderInv σ' s' T' L' i := by
  subst hs hT hL
  exact reorderInv_dependsOn _ i h

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- `a'_n` with the same window and the same actions before `max T (n + 1)`. -/
lemma arm_congr {σ σ' : ℕ → α} {s s' T T' : ℕ} {L L' : ℝ} (hs : s = s') (hT : T = T')
    (hL : L = L') {n : ℕ} (h : ∀ j < max T (n + 1), σ j = σ' j) :
    arm σ s T L n = arm σ' s' T' L' n := by
  subst hs hT hL
  exact arm_dependsOn _ n h

/-- [INC-P011, proof of Lemma `lem:virtual`, Step 1d] The virtual histories `Φ_k` of two postponed
learners coincide on histories that agree index by index, when the grids have the same first `k`
ends, the window ends `T j`, `1 ≤ j < k`, coincide and are at most `κ.t (j + 1)`, and the original
learners have the same policies before `κ.t k`. -/
lemma virtual_congr {alg alg' : Algorithm Unit α ℝ} (hdet : alg.IsDeterministic)
    (hdet' : alg'.IsDeterministic) {κ κ' : Grid K} {T T' : ℕ → ℕ} (k : ℕ)
    (hκ : ∀ j ≤ k, κ.t j = κ'.t j) (hT : ∀ j, 1 ≤ j → j < k → T j = T' j ∧ T j ≤ κ.t (j + 1))
    (hpol : ∀ i < κ.t k, alg.policy i = alg'.policy i)
    (v : Hist Unit α ℝ (κ.t k)) (v' : Hist Unit α ℝ (κ'.t k))
    (hv : ∀ i (hi : i < κ.t k) (hi' : i < κ'.t k), v ⟨i, hi⟩ = v' ⟨i, hi'⟩) :
    ∀ i (hi : i < κ.t k) (hi' : i < κ'.t k),
      virtual alg hdet κ T k v ⟨i, hi⟩ = virtual alg' hdet' κ' T' k v' ⟨i, hi'⟩ := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rcases k with _ | k
    · exact hv
    intro i hi hi'
    have hk1 := hκ (k + 1) (by omega)
    have hw := ih (fun j hj ↦ hκ j (by omega)) (fun j hj1 hj2 ↦ hT j hj1 (by omega))
      (fun i hi ↦ hpol i (hi.trans (κ.strictMono (by omega))))
      (Fin.take _ (κ.strictMono.monotone (by omega)) v)
      (Fin.take _ (κ'.strictMono.monotone (by omega)) v')
      (fun i hi hi' ↦ by simp only [Fin.take_apply]; exact hv _ _ _)
    have hσ := batchActions_congr hdet hdet' hk1 _ _ hw hpol
    simp only [virtual]
    by_cases h1 : i < κ.t (k + 1)
    · have h1' : i < κ'.t (k + 1) := hk1 ▸ h1
      simp only [h1, h1', dite_true]
      exact hw i h1 h1'
    · have h1' : ¬ i < κ'.t (k + 1) := hk1 ▸ h1
      simp only [h1, h1', dite_false]
      obtain ⟨hTe, hTle⟩ := hT (k + 1) (by omega) (by omega)
      refine Prod.ext rfl (Prod.ext (hσ i hi) ?_)
      dsimp only
      rw [histReward_congr (hκ (k + 2) le_rfl) v v' hv]
      congr 1
      exact reorderInv_congr hk1 hTe (congrArg (fun s : ℕ ↦ 1 + Real.log (s : ℝ)) hk1)
        (fun j hj ↦ hσ j (lt_of_lt_of_le hj hTle)) i

omit [MeasurableSingletonClass α] in
/-- The action of the postponed learner at a round `n` of the batch `k + 1` of `κ`, `k ≥ 1`, is
`a'_n(Φ_k(h_0))`, for the first `κ.t k` rounds `h_0` of the history. -/
lemma action_eq_arm {alg : Algorithm Unit α ℝ} (hdet : alg.IsDeterministic) {κ : Grid K}
    {T : ℕ → ℕ} {k n : ℕ} (hk : 1 ≤ k) (h1 : κ.t k ≤ n) (h2 : n < κ.t (k + 1))
    (h : Hist Unit α ℝ n × Unit) :
    action alg hdet κ T n h = arm (batchActions alg hdet (virtual alg hdet κ T k
      (Fin.take _ h1 h.1))) (κ.t k) (T k) (1 + Real.log (κ.t k)) n := by
  have hn : ¬ n < κ.t 1 := not_lt.2 ((κ.strictMono.monotone hk).trans h1)
  have e : κ.batchOf n - 1 = k := by rw [κ.batchOf_eq_iff.2 ⟨h1, h2⟩]; rfl
  have key : ∀ j (hj : κ.t j ≤ n), j = k →
      arm (batchActions alg hdet (virtual alg hdet κ T j (Fin.take _ hj h.1))) (κ.t j) (T j)
        (1 + Real.log (κ.t j)) n = arm (batchActions alg hdet (virtual alg hdet κ T k
          (Fin.take _ h1 h.1))) (κ.t k) (T k) (1 + Real.log (κ.t k)) n := by
    rintro j hj rfl
    rfl
  simp only [action, hn, ite_false]
  exact key _ _ e

/-- [INC-P011, proof of Lemma `lem:virtual`, Steps 1c–1e] The actions of two postponed learners at
a round `n` of the batch `k + 1` of both grids `κ, κ'` coincide when the grids have the same first
`k` ends, the window ends `T j`, `1 ≤ j ≤ k`, coincide and end before the next end of each grid,
and the original learners have the same policies before `min (κ.t (k + 1)) (κ'.t (k + 1))`. -/
lemma action_congr {alg alg' : Algorithm Unit α ℝ} (hdet : alg.IsDeterministic)
    (hdet' : alg'.IsDeterministic) {κ κ' : Grid K} {T T' : ℕ → ℕ} {k n : ℕ}
    (hκ : ∀ j ≤ k, κ.t j = κ'.t j)
    (hT : ∀ j, 1 ≤ j → j ≤ k → T j = T' j ∧ T j ≤ κ.t (j + 1) ∧ T' j ≤ κ'.t (j + 1))
    (h1 : κ.t k ≤ n) (h2 : n < κ.t (k + 1)) (h2' : n < κ'.t (k + 1))
    (hpol : ∀ i < min (κ.t (k + 1)) (κ'.t (k + 1)), alg.policy i = alg'.policy i) :
    action alg hdet κ T n = action alg' hdet' κ' T' n := by
  funext h
  rcases k with _ | k
  · have := hdet
    have := hdet'
    simp only [action, show n < κ.t 1 from h2, show n < κ'.t 1 from h2', ite_true]
    rw [nextAction_eq_of_policy_eq (hpol n (lt_min h2 h2'))]
  have hk1 := hκ (k + 1) le_rfl
  have h1' : κ'.t (k + 1) ≤ n := hk1 ▸ h1
  rw [action_eq_arm hdet (by omega) h1 h2, action_eq_arm hdet' (by omega) h1' h2']
  have hlt : κ.t (k + 1) < min (κ.t (k + 2)) (κ'.t (k + 2)) :=
    lt_min (κ.strictMono (by omega)) (hk1 ▸ κ'.strictMono (by omega))
  have hw := virtual_congr hdet hdet' (k + 1) hκ (fun j hj1 hj2 ↦ ⟨(hT j hj1 hj2.le).1,
      (hT j hj1 hj2.le).2.1⟩) (fun i hi ↦ hpol i (hi.trans hlt))
    (Fin.take _ h1 h.1) (Fin.take _ h1' h.1) (fun i hi hi' ↦ by simp only [Fin.take_apply]; rfl)
  have hσ := batchActions_congr hdet hdet' hk1 _ _ hw hpol
  obtain ⟨hTe, hTle, hTle'⟩ := hT (k + 1) (by omega) le_rfl
  refine arm_congr hk1 hTe (congrArg (fun s : ℕ ↦ 1 + Real.log (s : ℝ)) hk1) fun j hj ↦ hσ j ?_
  rw [lt_max_iff] at hj
  omega

omit [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α] [Fintype α] in
/-- Two grids with the same ends `t 1, …, t ℓ`, and a round `n` before both ends `t (ℓ + 1)`, have
the same ends smaller than `n + 1`. -/
lemma range_inter_Iio_eq {g g' : Grid K} {ℓ n : ℕ} (hgg' : ∀ j ≤ ℓ, g.t j = g'.t j)
    (h2 : n < g.t (ℓ + 1)) (h2' : n < g'.t (ℓ + 1)) :
    Set.range g.t ∩ Set.Iio (n + 1) = Set.range g'.t ∩ Set.Iio (n + 1) := by
  have key : ∀ {g g' : Grid K}, (∀ j ≤ ℓ, g.t j = g'.t j) → n < g.t (ℓ + 1) →
      Set.range g.t ∩ Set.Iio (n + 1) ⊆ Set.range g'.t ∩ Set.Iio (n + 1) := by
    rintro g g' hgg' h2 _ ⟨⟨j, rfl⟩, hj⟩
    have hjℓ : j ≤ ℓ := by
      by_contra hc
      have := g.strictMono.monotone (show ℓ + 1 ≤ j by omega)
      simp only [Set.mem_Iio] at hj
      omega
    exact ⟨⟨j, (hgg' j hjℓ).symm⟩, hj⟩
  exact (key hgg' h2).antisymm (key (fun j hj ↦ (hgg' j hj).symm) h2')

/-- [INC-P011, Lemma `lem:virtual`(i), Steps 1a, 1c and 1d] The postponement `Π^y` of a
deterministic learner of `𝓜_0` is in `𝓜_0`. -/
lemma infoModel_postponement {y : ℝ} (hy : 1 < y) {π : Grid K → Algorithm Unit α ℝ}
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : InfoModel (0 : ℕ∞) π) :
    InfoModel (0 : ℕ∞) (postponement π hdet hy) := by
  refine ⟨isBatched_postponement hy hdet hπ, fun g g' ℓ n hb hb' hgg' ↦ ?_⟩
  have hgg'0 : ∀ j ≤ ℓ, g.t j = g'.t j := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact hgg' j hj0 (by rw [add_zero]; exact_mod_cast hj)
  have hS := range_inter_Iio_eq hgg'0 (g.batchOf_eq_iff.1 hb).2 (g'.batchOf_eq_iff.1 hb').2
  obtain ⟨k1, k2⟩ := (g.thin hy).batchOf_eq_iff.1 (show (g.thin hy).batchOf n =
    ((g.thin hy).batchOf n - 1) + 1 by have := (g.thin hy).one_le_batchOf n; omega)
  generalize (g.thin hy).batchOf n - 1 = k at k1 k2
  have hκ : ∀ j ≤ k, (g.thin hy).t j = (g'.thin hy).t j := fun j hj ↦
    thinSeq_eq_of_inter_Iio hy hS j
      (Or.inl (lt_of_le_of_lt ((g.thin hy).strictMono.monotone hj) (Nat.lt_succ_of_le k1)))
  have k2' : n < (g'.thin hy).t (k + 1) := by
    by_contra hc
    have h' : (g.thin hy).t (k + 1) = (g'.thin hy).t (k + 1) :=
      thinSeq_eq_of_inter_Iio hy hS (k + 1) (Or.inr (show (g'.thin hy).t (k + 1) < n + 1 by omega))
    omega
  have hpol := policy_eq_of_t_eq hπ (g := g.thin hy) (g' := g'.thin hy) (ℓ := k)
    (fun j _ hj ↦ hκ j hj) le_rfl
  simp only [postponement, postponedAlg_policy]
  congr 1
  refine action_congr _ _ hκ (fun j hj1 hj ↦ ⟨by rw [hκ j hj], (thinned_grid hy g).2 j hj1 |>.2,
    (thinned_grid hy g').2 j hj1 |>.2⟩) k1 k2 k2' hpol

/-- [INC-P011, Lemma `lem:virtual`(i), Step 1e] The full postponement `Π^(∞)` of a deterministic
learner of `𝓜_0` is in `𝓜_1`: during the batch `ℓ + 1` its actions read the grid through
`t 1, …, t (ℓ + 1)`. -/
lemma infoModel_fullPostponement {π : Grid K → Algorithm Unit α ℝ}
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : InfoModel (0 : ℕ∞) π) :
    InfoModel (1 : ℕ∞) (fullPostponement π hdet) := by
  refine ⟨isBatched_fullPostponement hdet hπ, fun g g' ℓ n hb hb' hgg' ↦ ?_⟩
  have hgg'0 : ∀ j ≤ ℓ + 1, g.t j = g'.t j := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact hgg' j hj0 (by exact_mod_cast hj)
  obtain ⟨h1, h2⟩ := g.batchOf_eq_iff.1 hb
  have h2' := (g'.batchOf_eq_iff.1 hb').2
  have hpol := policy_eq_of_t_eq hπ (g := g) (g' := g') (ℓ := ℓ)
    (fun j _ hj ↦ hgg'0 j (by omega)) le_rfl
  simp only [fullPostponement, postponedAlg_policy]
  congr 1
  exact action_congr _ _ (fun j hj ↦ hgg'0 j (by omega))
    (fun j _ hj ↦ ⟨hgg'0 (j + 1) (by omega), le_rfl, le_rfl⟩) h1 h2 h2' hpol

/-- [INC-P011, Lemma `lem:virtual`(i), the postponement] The postponement `Π^y` of a deterministic
learner of `𝓜_0` is a deterministic learner of `𝓜_0`: the action functions are measurable, each
`π^(y),g` is deterministic, and the family is in `𝓜_0`. Item (i) of the frozen statement
`Incognita.Statements.P011.virtual`. -/
lemma virtual_model {y : ℝ} (hy : 1 < y) (π : Grid K → Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : InfoModel (0 : ℕ∞) π) :
    (∀ (g : Grid K) (n : ℕ), Measurable (action (π (g.thin hy)) (hdet _) (g.thin hy)
        (fun j ↦ ⌈((g.thin hy).t j : ℝ) ^ y⌉₊) n)) ∧
      (∀ g, (postponement π hdet hy g).IsDeterministic) ∧
      InfoModel (0 : ℕ∞) (postponement π hdet hy) :=
  ⟨fun _ n ↦ measurable_action _ _ _ _ n, fun _ ↦ isDeterministic_postponedAlg _ _ _ _,
    infoModel_postponement hy hdet hπ⟩

/-- [INC-P011, Lemma `lem:virtual`(i), the full postponement] The full postponement `Π^(∞)` of a
deterministic learner of `𝓜_0` is a deterministic learner of `𝓜_1`. Item (i) of the frozen
statement `Incognita.Statements.P011.virtual_full`. -/
lemma virtual_full_model (π : Grid K → Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : InfoModel (0 : ℕ∞) π) :
    (∀ (g : Grid K) (n : ℕ), Measurable (action (π g) (hdet g) g (fun j ↦ g.t (j + 1)) n)) ∧
      (∀ g, (fullPostponement π hdet g).IsDeterministic) ∧
      InfoModel (1 : ℕ∞) (fullPostponement π hdet) :=
  ⟨fun _ n ↦ measurable_action _ _ _ _ n, fun _ ↦ isDeterministic_postponedAlg _ _ _ _,
    infoModel_fullPostponement hdet hπ⟩

/-! ### Item (ii), the counts -/

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α] in
/-- The count `N_c` of a history of `n` rounds is the count of `c` among the rounds `0 ≤ i < n` of
any sequence of arms that gives its actions. -/
lemma pullCount'_eq_windowCount {n : ℕ} (h : Hist Unit α ℝ n) (f : ℕ → α)
    (hf : ∀ i (hi : i < n), (h ⟨i, hi⟩).action = f i) (c : α) :
    pullCount' n h c = windowCount f 0 n c := by
  rw [pullCount'_eq_sum, windowCount, Finset.card_filter, ← Finset.range_eq_Ico,
    Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hf i i.isLt]

/-- The action function of the postponed learner, as a deterministic learner, is
`Postponed.action`. -/
lemma nextAction_postponedAlg (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic)
    (κ : Grid K) (T : ℕ → ℕ) (n : ℕ) :
    @Algorithm.nextAction _ _ _ _ _ _ (postponedAlg alg hdet κ T)
      (isDeterministic_postponedAlg alg hdet κ T) n = action alg hdet κ T n := by
  have := isDeterministic_postponedAlg alg hdet κ T
  funext x
  have h := congrArg (fun η ↦ η x)
    (((postponedAlg alg hdet κ T).policy_eq_deterministic n).symm.trans
      (postponedAlg_policy alg hdet κ T n))
  simp only [ProbabilityTheory.Kernel.deterministic_apply] at h
  exact dirac_eq_dirac_iff.mp h

omit [MeasurableSingletonClass α] in
/-- [INC-P011, proof of Lemma `lem:virtual`, Step 4] On a trajectory whose actions are those of the
postponed learner, `N_c(κ.t k)` takes the same value on `H_(κ.t k)` and on `Φ_k(H_(κ.t k))`, when
each window lies in its batch: in the batch `k + 1`, the arms of the trajectory are the `a'_n(V)`
and those of `Φ_(k+1)` the `σ_n(V)`, a permutation of them in the window (Lemma `lem:window`(i)),
equal after it. -/
lemma pullCount'_virtual_of_action {alg : Algorithm Unit α ℝ} (hdet : alg.IsDeterministic)
    {κ : Grid K} {T : ℕ → ℕ} (hT : ∀ j, 1 ≤ j → κ.t j ≤ T j ∧ T j ≤ κ.t (j + 1))
    {ω : ℕ → Round Unit α ℝ} (hω : ∀ n, (ω n).action = action alg hdet κ T n (IT.hist n ω, ()))
    (k : ℕ) (c : α) :
    pullCount' _ (IT.hist (κ.t k) ω) c =
      pullCount' _ (virtual alg hdet κ T k (IT.hist (κ.t k) ω)) c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases k with _ | k
    · rfl
    have hle := κ.strictMono.monotone (show k + 1 ≤ k + 2 by omega)
    have htake : ∀ {N : ℕ} (hN : κ.t (k + 1) ≤ N),
        Fin.take _ hN (IT.hist N ω) = IT.hist (κ.t (k + 1)) ω := fun _ ↦ rfl
    have hV := htake hle
    obtain ⟨hT1, hT2⟩ := hT (k + 1) (by omega)
    rw [pullCount'_eq_windowCount (IT.hist (κ.t (k + 2)) ω) (fun i ↦ (ω i).action)
        (fun _ _ ↦ rfl),
      pullCount'_eq_windowCount (virtual alg hdet κ T (k + 2) (IT.hist (κ.t (k + 2)) ω))
        (fun i ↦ if hi : i < κ.t (k + 1) then
          (virtual alg hdet κ T (k + 1) (IT.hist (κ.t (k + 1)) ω) ⟨i, hi⟩).action
          else batchActions alg hdet (virtual alg hdet κ T (k + 1) (IT.hist (κ.t (k + 1)) ω)) i)
        (fun i hi ↦ ?_),
      windowCount_add _ (Nat.zero_le _) hle, windowCount_add _ (Nat.zero_le _) hle]
    · congr 1
      · rw [← pullCount'_eq_windowCount (IT.hist (κ.t (k + 1)) ω) _ (fun _ _ ↦ rfl), ih,
          ← pullCount'_eq_windowCount (virtual alg hdet κ T (k + 1) (IT.hist (κ.t (k + 1)) ω)) _
            (fun i hi ↦ by simp only [hi, dite_true])]
      · rw [windowCount_congr (f' := arm (batchActions alg hdet
            (virtual alg hdet κ T (k + 1) (IT.hist (κ.t (k + 1)) ω))) (κ.t (k + 1)) (T (k + 1))
            (1 + Real.log (κ.t (k + 1)))) (fun i h1 h2 ↦ by
              rw [hω i, action_eq_arm hdet (by omega) h1 h2, htake]),
          windowCount_arm_of_le _ _ _ _ hT1 hT2]
        exact windowCount_congr (fun i h1 _ ↦ by simp only [not_lt.2 h1, dite_false]) c
    · simp only [virtual]
      by_cases h1 : i < κ.t (k + 1)
      · simp only [h1, dite_true]
        rw [hV]
      · simp only [h1, dite_false]
        rw [hV]
        rfl

/-- [INC-P011, proof of Lemma `lem:virtual`, Step 4] Under the law of the postponed learner, almost
surely, `N_c(κ.t k)` takes the same value on `H_(κ.t k)` and on `Φ_k(H_(κ.t k))` for every `k` and
every arm `c`, when each window lies in its batch. -/
lemma ae_pullCount'_virtual (alg : Algorithm Unit α ℝ) (hdet : alg.IsDeterministic) (κ : Grid K)
    {T : ℕ → ℕ} (hT : ∀ j, 1 ≤ j → κ.t j ≤ T j ∧ T j ≤ κ.t (j + 1))
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] :
    ∀ᵐ ω ∂(trajMeasure (postponedAlg alg hdet κ T) (Environment.bandit ν)), ∀ k c,
      pullCount' _ (IT.hist (κ.t k) ω) c =
        pullCount' _ (virtual alg hdet κ T k (IT.hist (κ.t k) ω)) c := by
  have := isDeterministic_postponedAlg alg hdet κ T
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure (postponedAlg alg hdet κ T)
    (Environment.bandit ν)).action_ae_all_eq_nextAction] with ω hω
  exact pullCount'_virtual_of_action hdet hT fun n ↦ by
    rw [← nextAction_postponedAlg]
    exact hω n

/-- [INC-P011, Lemma `lem:virtual`(ii), the counts, the postponement] Under `P_(ν, π^(y),g)`,
`N_c(t̃_k)` takes the same value on `H_(t̃_k)` and on `Φ_k(H_(t̃_k))` almost surely: the second
claim of item (ii) of the frozen statement `Incognita.Statements.P011.virtual`. -/
lemma virtual_counts {y : ℝ} (hy : 1 < y) (π : Grid K → Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (g : Grid K) (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (k : ℕ) (c : α) :
    ∀ᵐ ω ∂(trajMeasure (postponement π hdet hy g) (Environment.bandit ν)),
      pullCount' _ (IT.hist ((g.thin hy).t k) ω) c =
        pullCount' _ (virtual (π (g.thin hy)) (hdet _) (g.thin hy)
          (fun j ↦ ⌈((g.thin hy).t j : ℝ) ^ y⌉₊) k (IT.hist ((g.thin hy).t k) ω)) c := by
  filter_upwards [ae_pullCount'_virtual _ _ _ (fun j hj ↦ ⟨((thinned_grid hy g).2 j hj).1.le,
    ((thinned_grid hy g).2 j hj).2⟩) ν] with ω hω using hω k c

/-- [INC-P011, Lemma `lem:virtual`(ii), the counts, the full postponement] Under
`P_(ν, π^(∞),g)`, `N_c(t_k)` takes the same value on `H_(t_k)` and on `Φ_k(H_(t_k))` almost surely:
the second claim of item (ii) of the frozen statement `Incognita.Statements.P011.virtual_full`. -/
lemma virtual_full_counts (π : Grid K → Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (g : Grid K) (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (k : ℕ) (c : α) :
    ∀ᵐ ω ∂(trajMeasure (fullPostponement π hdet g) (Environment.bandit ν)),
      pullCount' _ (IT.hist (g.t k) ω) c =
        pullCount' _ (virtual (π g) (hdet g) g (fun j ↦ g.t (j + 1)) k (IT.hist (g.t k) ω)) c := by
  filter_upwards [ae_pullCount'_virtual _ _ _ (fun j _ ↦ ⟨(g.strictMono (Nat.lt_succ_self j)).le,
    le_rfl⟩) ν] with ω hω using hω k c

end Incognita.P011
