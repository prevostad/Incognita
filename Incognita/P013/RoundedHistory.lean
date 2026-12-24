/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.RoundedRun

/-! # P013: the law of the rounded history

The induction of the proof of [INC-P013, Lemma `lem:reduction`(c)]
(`lintegral_onlineKernel_roundHist`). A learner that plays `π₀` on the history rounded with the
uniform variables `W` has, when `W` is drawn, a rounded history with the law of the history of `π₀`
against the rounded laws `ν_a ρ_M`.

The paper reads this on the target stacks. Here it is an induction on the horizon: given the rounded
history, the variables `W_{k,s}` that the learner has not read yet are still independent and
uniform, so the rounded reward of the next round has the law `ν_a ρ_M` and leaves the unread
variables uniform (`lintegral_roundPoint_shift`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal unitInterval

namespace Incognita.P013

variable {α : Type*}

/-! ### The unread variables of the seed -/

/-- The law of the variables `W_{k,s}` of the target (or `W'_{k,i}` of the source): independent and
uniform. Reading the first variable of the row `a` leaves the others independent and uniform. -/
lemma map_seed_shift [DecidableEq α] (a : α) :
    (Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).map
        (fun V ↦ (V a 0, fun k i ↦ V k (i + if a = k then 1 else 0))) =
      (volume : Measure I).prod
        (Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) := by
  set U := Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  have hind : iIndepFun (fun (p : α × ℕ) (V : α → ℕ → I) ↦ V p.1 p.2) U :=
    iIndepFun_uncurry_infinitePi' (X := fun (_ : α) (_ : ℕ) (u : I) ↦ u)
      (fun _ _ ↦ (volume : Measure I)) fun _ _ ↦ measurable_id
  -- the shifted array reads only the other variables
  have hshift : Measurable[⨆ p ∈ {p : α × ℕ | p ≠ (a, 0)},
      MeasurableSpace.comap (fun V : α → ℕ → I ↦ V p.1 p.2) inferInstance]
        (fun (V : α → ℕ → I) k i ↦ V k (i + if a = k then 1 else 0)) := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_pi]
    refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_pi]
    refine iSup_le fun i ↦ le_iSup₂_of_le (k, i + if a = k then 1 else 0) ?_ le_rfl
    by_cases hk : a = k <;> simp [hk, Prod.ext_iff, eq_comm]
  have h := (hind.indepFun_of_measurable_iSup_comap (fun _ ↦ by fun_prop) (i := (a, 0)) (by simp)
    hshift).map_prod_eq_prod_map_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aemeasurable (by fun_prop))
  rw [h]
  congr 1
  · exact (Measure.map_map (g := fun w : ℕ → I ↦ w 0) (f := fun V : α → ℕ → I ↦ V a)
      (by fun_prop) (by fun_prop)).symm.trans
        (by rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval])
  · refine (Measure.infinitePi_map_pi (f := fun k (w : ℕ → I) i ↦ w (i + if a = k then 1 else 0)) _
      fun _ ↦ by fun_prop).trans ?_
    congr 1
    funext k
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ (volume : Measure I))
      (f := fun i : ℕ ↦ i + if a = k then 1 else 0) fun _ _ h ↦ Nat.add_right_cancel h

/-- A value of law `P` rounded with the first unread variable of the row `a` has the law `P ρ_M`,
and is independent of the variables that remain unread. -/
lemma lintegral_roundPoint_shift [DecidableEq α] (M : ℕ) (a : α) (P : Measure ℝ)
    [IsProbabilityMeasure P] {F : ℝ × (α → ℕ → I) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ V, ∫⁻ y, F (roundPoint M y (V a 0), fun k i ↦ V k (i + if a = k then 1 else 0)) ∂P
        ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) =
      ∫⁻ z, ∫⁻ V, F (z, V)
        ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
          ∂(roundLaw M P) := by
  set U := Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  have hr : Measurable fun q : (I × (α → ℕ → I)) × ℝ ↦ roundPoint M q.2 (q.1.1 : ℝ) :=
    measurable_roundPoint_comp M (by fun_prop) (by fun_prop)
  have hF1 : Measurable fun q : (I × (α → ℕ → I)) × ℝ ↦ F (roundPoint M q.2 (q.1.1 : ℝ), q.1.2) :=
    hF.comp (hr.prodMk (by fun_prop))
  have hG : Measurable fun q : I × (α → ℕ → I) ↦ ∫⁻ y, F (roundPoint M y (q.1 : ℝ), q.2) ∂P :=
    hF1.lintegral_prod_right'
  have hH : Measurable fun z ↦ ∫⁻ V, F (z, V) ∂U := hF.lintegral_prod_right'
  have hr' : Measurable fun q : ℝ × ℝ ↦ ∫⁻ V, F (roundPoint M q.1 q.2, V) ∂U :=
    hH.comp (measurable_roundPoint M)
  calc _ = ∫⁻ q, ∫⁻ y, F (roundPoint M y (q.1 : ℝ), q.2) ∂P ∂((volume : Measure I).prod U) := by
        rw [← map_seed_shift a, lintegral_map hG (by fun_prop)]
    _ = ∫⁻ u : I, ∫⁻ y, ∫⁻ V, F (roundPoint M y (u : ℝ), V) ∂U ∂P := by
        rw [lintegral_prod _ hG.aemeasurable]
        refine lintegral_congr fun u ↦ lintegral_lintegral_swap ?_
        have hu : Measurable fun q : (α → ℕ → I) × ℝ ↦ ((u, q.1), q.2) := by fun_prop
        exact (hF1.comp hu).aemeasurable
    _ = ∫⁻ w in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∫⁻ V, F (roundPoint M y w, V) ∂U ∂P := by
        rw [← unitInterval.measurePreserving_subtypeVal.map_eq,
          lintegral_map hr'.lintegral_prod_left' measurable_subtypeVal]
    _ = _ := by
        have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
        rw [roundLaw, lintegral_map hH (measurable_roundPoint M), lintegral_prod_symm' _ hr']

/-! ### One round of the rounded history -/

/-- The count of an arm after one more round. -/
lemma onlineCount_snoc [DecidableEq α] {T : ℕ} (k : α) (h : Fin T → α × ℝ) (p : α × ℝ) :
    onlineCount k (Fin.snoc h p : Fin (T + 1) → α × ℝ) =
      onlineCount k h + if p.1 = k then 1 else 0 := by
  rw [onlineCount_eq_sum, onlineCount_eq_sum, Fin.sum_univ_castSucc]
  simp

/-- One more round of the rounded history: the reward of the arm `a` is rounded with `W_{a,s}`, `s`
the number of earlier pulls of `a`. -/
lemma roundHist_snoc (M : ℕ) (W : α → ℕ → I) {T : ℕ} (h : Fin T → α × ℝ) (p : α × ℝ) :
    roundHist M W (Fin.snoc h p : Fin (T + 1) → α × ℝ) =
      Fin.snoc (roundHist M W h) (p.1, roundPoint M p.2 (W p.1 (onlineCount p.1 h))) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [roundHist, Fin.snoc_last]
    congr 5
    funext j
    exact Fin.snoc_castSucc (α := fun _ ↦ α × ℝ) p h j
  · simp only [roundHist, Fin.snoc_castSucc]
    congr 5
    funext l
    exact Fin.snoc_castSucc (α := fun _ ↦ α × ℝ) p h ⟨l, l.isLt.trans j.isLt⟩

/-! ### The law of the arms -/

section Online

variable [MeasurableSpace α]

/-- The expectation of a function of the online history after one more round. -/
lemma lintegral_onlineKernel_succ [Fintype α] [MeasurableSingletonClass α] (π : TransferAlgorithm α)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (s : Source α) (T : ℕ)
    {f : (Fin (T + 1) → α × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(onlineKernel π ν (T + 1) s) =
      ∫⁻ x, ∑ a, (∫⁻ y, f (Fin.snoc x (a, y)) ∂(ν a)) * π.policy T (s, x) {a}
        ∂(onlineKernel π ν T s) := by
  set e := MeasurableEquiv.finSuccProd (α × ℝ) T
  have he (q : (Fin T → α × ℝ) × (α × ℝ)) : e.symm q = Fin.snoc q.1 q.2 :=
    MeasurableEquiv.finSuccProd_symm_apply T q
  have hfe : Measurable fun q ↦ f (e.symm q) := hf.comp e.symm.measurable
  rw [onlineKernel_succ, Kernel.map_apply _ e.symm.measurable, lintegral_map hf e.symm.measurable,
    Kernel.lintegral_compProd _ _ _ hfe]
  refine lintegral_congr fun x ↦ ?_
  rw [stepKernel, Kernel.lintegral_compProd (f := fun q ↦ f (e.symm (x, q))) _ _ _
    (hfe.comp measurable_prodMk_left), lintegral_fintype]
  simp only [he, Kernel.comap_apply]

variable [Finite α] [MeasurableSingletonClass α]

/-- [INC-P013, proof of Lemma `lem:reduction`(c)] **The law of the rounded history.** Let the
learner `π W` play `π₀` on the source data `s₀` and on the history rounded with `W`. When `W` is
drawn uniformly, the rounded history of `π W` against `ν` has the law of the history of `π₀` against
the rounded instance, and the variables of `W` not read yet are uniform given this history. -/
lemma lintegral_onlineKernel_roundHist (M : ℕ) {π : (α → ℕ → I) → TransferAlgorithm α}
    {π₀ : TransferAlgorithm α} {s s₀ : Source α}
    (h : ∀ W n (x : Fin n → α × ℝ), (π W).policy n (s, x) = π₀.policy n (s₀, roundHist M W x))
    {ν νr : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel νr]
    (hνr : ∀ k, νr k = roundLaw M (ν k)) (T : ℕ)
    {G : (Fin T → α × ℝ) × (α → ℕ → I) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ W, ∫⁻ x, G (roundHist M W x, fun k i ↦ W k (i + onlineCount k x)) ∂(onlineKernel (π W) ν T s)
        ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) =
      ∫⁻ x, ∫⁻ V, G (x, V)
        ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
          ∂(onlineKernel π₀ νr T s₀) := by
  classical
  have := Fintype.ofFinite α
  set U := Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  have hread (T : ℕ) {G : (Fin T → α × ℝ) × (α → ℕ → I) → ℝ≥0∞} (hG : Measurable G)
      (W : α → ℕ → I) :
      Measurable fun x ↦ G (roundHist M W x, fun k i ↦ W k (i + onlineCount k x)) := by
    refine hG.comp (((measurable_roundHist M T).comp measurable_prodMk_left).prodMk
      (measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun i ↦ ?_))
    exact (measurable_from_nat (f := fun n ↦ W k (i + n))).comp (measurable_onlineCount k)
  induction T with
  | zero =>
    have h0 (W : α → ℕ → I) : roundHist M W (Fin.elim0 : Fin 0 → α × ℝ) = Fin.elim0 :=
      Subsingleton.elim _ _
    have hc (k : α) : onlineCount k (Fin.elim0 : Fin 0 → α × ℝ) = 0 := by simp [onlineCount]
    simp only [onlineKernel_zero, Kernel.deterministic_apply]
    rw [lintegral_dirac' _ hG.lintegral_prod_right']
    refine lintegral_congr fun W ↦ ?_
    rw [lintegral_dirac' _ (hread 0 hG W), h0]
    simp only [hc, add_zero]
  | succ T ih =>
    -- the expectation of `G` after the round `T`, as a function of the rounded history and of the
    -- unread variables
    set G' : (Fin T → α × ℝ) × (α → ℕ → I) → ℝ≥0∞ := fun q ↦ ∑ a,
      (∫⁻ y, G (Fin.snoc q.1 (a, roundPoint M y (q.2 a 0)),
        fun k i ↦ q.2 k (i + if a = k then 1 else 0)) ∂(ν a)) * π₀.policy T (s₀, q.1) {a}
      with hG'def
    have hsnoc : Measurable fun q : (Fin T → α × ℝ) × (α × ℝ) ↦
        (Fin.snoc q.1 q.2 : Fin (T + 1) → α × ℝ) := by
      simp_rw [← MeasurableEquiv.finSuccProd_symm_apply]
      exact (MeasurableEquiv.finSuccProd (α × ℝ) T).symm.measurable
    have hG' : Measurable G' := by
      refine Finset.measurable_sum _ fun a _ ↦ Measurable.mul ?_
        (((π₀.policy T).measurable_coe (measurableSet_singleton a)).comp (by fun_prop))
      have hr : Measurable fun q : ((Fin T → α × ℝ) × (α → ℕ → I)) × ℝ ↦
          roundPoint M q.2 (q.1.2 a 0) := measurable_roundPoint_comp M (by fun_prop) (by fun_prop)
      exact Measurable.lintegral_prod_right' (f := fun q : ((Fin T → α × ℝ) × (α → ℕ → I)) × ℝ ↦
        G (Fin.snoc q.1.1 (a, roundPoint M q.2 (q.1.2 a 0)),
          fun k i ↦ q.1.2 k (i + if a = k then 1 else 0))) (hG.comp ((hsnoc.comp
            (measurable_fst.fst.prodMk (measurable_const.prodMk hr))).prodMk (by fun_prop)))
    calc _ = ∫⁻ W, ∫⁻ x, G' (roundHist M W x, fun k i ↦ W k (i + onlineCount k x))
          ∂(onlineKernel (π W) ν T s) ∂U := by
          refine lintegral_congr fun W ↦ ?_
          rw [lintegral_onlineKernel_succ _ _ _ _ (hread (T + 1) hG W)]
          refine lintegral_congr fun x ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [h, roundHist_snoc, onlineCount_snoc, zero_add, add_assoc, add_comm]
      _ = ∫⁻ x, ∫⁻ V, G' (x, V) ∂U ∂(onlineKernel π₀ νr T s₀) := ih hG'
      _ = _ := by
          rw [lintegral_onlineKernel_succ _ _ _ _ hG.lintegral_prod_right']
          refine lintegral_congr fun x ↦ ?_
          have hGx (a : α) : Measurable fun q : ℝ × (α → ℕ → I) ↦
              G ((Fin.snoc x (a, q.1) : Fin (T + 1) → α × ℝ), q.2) := hG.comp
            ((hsnoc.comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).prodMk
              measurable_snd)
          have hm (a : α) : Measurable fun V : α → ℕ → I ↦
              ∫⁻ y, G ((Fin.snoc x (a, roundPoint M y (V a 0)) : Fin (T + 1) → α × ℝ),
                fun k i ↦ V k (i + if a = k then 1 else 0)) ∂(ν a) := by
            have hr : Measurable fun q : (α → ℕ → I) × ℝ ↦ roundPoint M q.2 (q.1 a 0) :=
              measurable_roundPoint_comp M (by fun_prop) (by fun_prop)
            exact Measurable.lintegral_prod_right' (f := fun q : (α → ℕ → I) × ℝ ↦
              G ((Fin.snoc x (a, roundPoint M q.2 (q.1 a 0)) : Fin (T + 1) → α × ℝ),
                fun k i ↦ q.1 k (i + if a = k then 1 else 0)))
              ((hGx a).comp (hr.prodMk (by fun_prop)))
          simp only [hG'def]
          rw [lintegral_finsetSum _ fun a _ ↦ (hm a).mul_const _]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [lintegral_mul_const _ (hm a), hνr a, lintegral_roundPoint_shift M a (ν a) (hGx a)]

end Online

end Incognita.P013
