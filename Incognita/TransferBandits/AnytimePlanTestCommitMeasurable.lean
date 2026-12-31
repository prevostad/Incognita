/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.AnytimePlanTestCommit
public import Incognita.TransferBandits.PlanTestCommitMeasurable

/-! # The learner `Anytime Plan-Test-Commit` is measurable

The remark after [INC-P018, def:apt] (paper `P018-structured-prior-data`): the estimates and the
paths are functions of the counts of the cells and of the sizes, which take countably many values,
so the choices of the learner are measurable. This is a check of the definition of the learner:
`PriorDataAlgorithm.ofArms` returns a fixed arm where the choices are not measurable, and
`StructuredModel.measurable_aptArm` says that this never happens.

## Main statements

* `StructuredModel.aptPhase_congr`: the phase reads the sizes, the arms pulled and the cells.
* `StructuredModel.measurableSet_aptPhase_eq`: the phases are measurable.
* `StructuredModel.measurable_aptArm`, `StructuredModel.anytimePlanTestCommit_policy`: the learner
  pulls the arm `aptArm`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits

open scoped ENNReal NNReal

namespace Incognita.TransferBandits

instance {α : Type*} [Finite α] : Countable (APTPhase α) :=
  Function.Injective.countable (f := fun p : APTPhase α ↦ match p with
    | .initial => (none : Option ((α → ℕ) ⊕ α ⊕ ℕ))
    | .explore g => some (.inl g)
    | .commit k => some (.inr (.inl k))
    | .ucb τ => some (.inr (.inr τ)))
    (by rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> simp_all)

/-- The number of pulls reads the arms only. -/
lemma onlineCount_congr {α : Type*} {n : ℕ} {h h' : Fin n → α × ℝ} (hh : ∀ i, (h i).1 = (h' i).1)
    (k : α) : onlineCount k h = onlineCount k h' := by
  classical
  exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by rw [hh i])

/-- The number of pulls in the first rounds reads the arms only. -/
lemma countAt_congr {α : Type*} {n : ℕ} {h h' : Fin n → α × ℝ} (hh : ∀ i, (h i).1 = (h' i).1) :
    countAt h = countAt h' :=
  funext fun _ ↦ funext fun k ↦ onlineCount_congr (fun _ ↦ hh _) k

lemma countAt_le {α : Type*} {n : ℕ} (h : Fin n → α × ℝ) (t : ℕ) (k : α) : countAt h t k ≤ n := by
  classical
  exact (Finset.card_filter_le (Finset.univ : Finset (Fin (min t n))) _).trans (by simp)

namespace StructuredModel

variable {Θ α ι : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [Fintype ι]
  [MeasurableSpace ι] (M : StructuredModel Θ α ι) (S : Schedule α)

/-- **The phase reads the sizes of the source samples, the arms pulled, and, through the cells of
the epochs `v ≤ u`, the source samples and the rewards.** -/
lemma aptPhase_congr {s s' : Source ι} {n : ℕ} {h h' : Fin n → α × ℝ} (hs : s.1 = s'.1)
    (hh : ∀ i, (h i).1 = (h' i).1)
    (hsx : ∀ v ≤ S.epochOf n, ∀ j, ∀ i < s.1 j,
      dyadicCell (S.level (S.epochHorizon v)) (s.2 j i) =
        dyadicCell (S.level (S.epochHorizon v)) (s'.2 j i))
    (hX : ∀ v ≤ S.epochOf n, ∀ k, ∀ i < n,
      dyadicCell (S.level (S.epochHorizon v)) (observedStack h k i) =
        dyadicCell (S.level (S.epochHorizon v)) (observedStack h' k i)) :
    M.aptPhase S s h = M.aptPhase S s' h' := by
  classical
  have hc := countAt_congr hh
  have ho (k : α) : onlineCount k h = onlineCount k h' := onlineCount_congr hh k
  have hg (t : ℕ) (g : α → ℕ) : goalTime h t g = goalTime h' t g := by
    simp only [goalTime_eq_sInf, hc]
  have ht (v : ℕ) : estimateTime S h v = estimateTime S h' v := hg _ _
  have hN (j : ι) : sourceCount j s = sourceCount j s' := congrFun hs j
  have hest (v : ℕ) (hv : v ≤ S.epochOf n) : M.aptEstimate S s h v = M.aptEstimate S s' h' v := by
    have hD : M.aptEstimates S s (observedStack h) (countAt h (estimateTime S h v)) v =
        M.aptEstimates S s' (observedStack h') (countAt h' (estimateTime S h' v)) v := by
      have h1 (θ' : Θ) (k : α) := cellDist_congr (M.target θ' k)
        (n := min (countAt h (estimateTime S h v) k) (S.maxPulls (S.epochHorizon v)))
        fun i hi ↦ hX v hv k i (hi.trans_le ((min_le_left _ _).trans (countAt_le _ _ _)))
      have h2 (θ' : Θ) (j : ι) := cellDist_congr (M.source θ' j)
        (n := min (sourceCount j s) (S.maxPulls (S.epochHorizon v)))
        fun i hi ↦ hsx v hv j i (hi.trans_le (min_le_left _ _))
      simp only [aptEstimates, h1, h2]
      simp only [hN, hc, ht]
    exact congrArg (fun D : Set Θ ↦ if hD : D.Nonempty then some hD.some else none) hD
  have htar : M.aptTarget S s.1 (M.aptEstimate S s h) (S.epochOf n) =
      M.aptTarget S s'.1 (M.aptEstimate S s' h') (S.epochOf n) := by
    funext k
    rw [hs]
    exact Finset.sum_congr rfl fun v hv ↦ by rw [hest v (Finset.mem_Icc.1 hv).2]
  have hev (τ : ℕ) : M.totalEvidence (S.level (S.epochHorizon (S.epochOf n)))
        (M.sourceEvidence (S.level (S.epochHorizon (S.epochOf n)))
          (S.maxPulls (S.epochHorizon (S.epochOf n))) s) (observedStack h)
        (fun k ↦ min (countAt h τ k) (S.maxPulls (S.epochHorizon (S.epochOf n)))) =
      M.totalEvidence (S.level (S.epochHorizon (S.epochOf n)))
        (M.sourceEvidence (S.level (S.epochHorizon (S.epochOf n)))
          (S.maxPulls (S.epochHorizon (S.epochOf n))) s') (observedStack h')
        (fun k ↦ min (countAt h' τ k) (S.maxPulls (S.epochHorizon (S.epochOf n)))) := by
    funext ϑ
    unfold totalEvidence sourceEvidence
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hc]
      exact laplaceEvidence_congr _ fun i hi ↦
        hX _ le_rfl k i (hi.trans_le ((min_le_left _ _).trans (countAt_le _ _ _)))
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hN]
      exact laplaceEvidence_congr _ fun i hi ↦ hsx _ le_rfl j i (hi.trans_le (min_le_left _ _))
  simp only [aptPhase, ho, ht, hest _ le_rfl, htar, hg]
  refine ite_congr rfl (fun _ ↦ rfl) fun _ ↦ ite_congr rfl (fun _ ↦ rfl) fun _ ↦ ?_
  rcases M.aptEstimate S s' h' (S.epochOf n) with _ | θ'
  · rfl
  · refine ite_congr rfl (fun _ ↦ rfl) fun _ ↦ ite_congr ?_ (fun _ ↦ rfl) fun _ ↦ rfl
    rw [← hg, ← ht, ← htar, hev]

variable [MeasurableSingletonClass α] (e : Fin (Fintype.card α) ≃ α)

lemma measurable_aptPlay (p : APTPhase α) (n : ℕ) :
    Measurable fun h : Fin n → α × ℝ ↦ aptPlay e p h := by
  classical
  unfold aptPlay
  rcases p with _ | g | k | τ
  · exact measurable_const
  · exact BatchedBandits.measurable_firstArgmax e fun k ↦
      measurable_const.sub (measurable_from_nat.comp (measurable_onlineCount k))
  · exact measurable_const
  · exact (BatchedBandits.measurable_ucbArm e _).comp ((measurable_pairsHist _).comp (by fun_prop))

/-- **The phases of `Anytime Plan-Test-Commit` are measurable**: each one is the phase of a
measurable set of source data and histories. -/
lemma measurableSet_aptPhase_eq (n : ℕ) (p : APTPhase α) :
    MeasurableSet {q : Source ι × (Fin n → α × ℝ) | M.aptPhase S q.1 q.2 = p} := by
  let l (v : ℕ) : ℕ := S.level (S.epochHorizon v)
  -- the sizes are countable; for given sizes, finitely many cells are read
  have hsize (N : ι → ℕ) : MeasurableSet {q : Source ι × (Fin n → α × ℝ) |
      q.1.1 = N ∧ M.aptPhase S q.1 q.2 = p} := by
    let v (q : Source ι × (Fin n → α × ℝ)) := (q.1.1, fun i ↦ (q.2 i).1,
      fun (w : Fin (S.epochOf n + 1)) (j : ι) (i : Fin (N j)) ↦ dyadicCell (l w) (q.1.2 j i),
      fun (w : Fin (S.epochOf n + 1)) (k : α) (i : Fin n) ↦
        dyadicCell (l w) (observedStack q.2 k i))
    have hv : Measurable v := by
      refine Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop)
        (Measurable.prodMk ?_ ?_))
      · exact Measurable.of_eval fun w ↦ Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
          (measurable_dyadicCell _).comp (by fun_prop)
      · exact Measurable.of_eval fun w ↦ Measurable.of_eval fun k ↦ Measurable.of_eval fun i ↦
          (measurable_dyadicCell _).comp ((measurable_observedStack k i).comp measurable_snd)
    refine measurableSet_setOfPred.2 (measurable_of_factorsThrough hv fun q q' hq ↦ ?_)
    obtain ⟨h1, h2, h3, h4⟩ := by simpa only [v, Prod.mk.injEq] using hq
    rw [h1]
    refine propext (and_congr_right fun hN ↦ ?_)
    rw [M.aptPhase_congr S h1 (congrFun h2)
      (fun w hw j i hi ↦ congrFun (congrFun (congrFun h3 ⟨w, by omega⟩) j)
        ⟨i, by rwa [h1, hN] at hi⟩)
      fun w hw k i hi ↦ congrFun (congrFun (congrFun h4 ⟨w, by omega⟩) k) ⟨i, hi⟩]
  convert MeasurableSet.iUnion hsize using 1
  ext q
  simp

/-- **The choices of `Anytime Plan-Test-Commit` are measurable** [INC-P018, the remark after
def:apt]. -/
lemma measurable_aptArm (n : ℕ) :
    Measurable fun p : Source ι × (Fin n → α × ℝ) ↦ M.aptArm S e p.1 p.2 := by
  exact measurable_apply_of_countable (M.measurableSet_aptPhase_eq S n)
    fun p ↦ (measurable_aptPlay e p n).comp measurable_snd

/-- The learner `Anytime Plan-Test-Commit` pulls the arm `aptArm`. -/
lemma anytimePlanTestCommit_policy (n : ℕ) (p : Source ι × (Fin n → α × ℝ)) :
    (M.anytimePlanTestCommit S e).policy n p = Measure.dirac (M.aptArm S e p.1 p.2) :=
  PriorDataAlgorithm.ofArms_policy (M.measurable_aptArm S e n) p

end StructuredModel

end Incognita.TransferBandits
