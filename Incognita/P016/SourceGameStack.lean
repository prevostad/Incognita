/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.StackRun
public import Incognita.P016.SourceData
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Probability.Kernel.Representation

/-! # P016: the stack representation of a randomised learner

The game `priorGame` has the randomisation of the learner in its kernels, while [INC-P016,
Proposition `prop:general`] is stated in the stack model, with an explicit randomisation. The bridge
is `exists_priorGame_eq_map_priorStackHist`: every learner is given by measurable choice functions
of the prior data, of a sequence of independent uniform variables and of the history (Mathlib's
`Kernel.exists_measurable_map_eq_unitInterval`), and the law of its game is that of the stack model.

## Main statements

* `priorLogRatio_sourceData_ae_eq`: under `ν'`, `λ` is the sum of the real log-likelihood ratios.
* `exists_priorGame_eq_map_priorStackHist`: the bridge between the two forms of the game;
  `priorGame_eq_map_priorStackHist_of_map_eq`: the same for given sampling functions.
* `priorStackMeasure_sourceLaw`: the stack model whose prior data are source data.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Incognita.TransferBandits

open scoped ENNReal unitInterval

namespace Incognita.P016

/-- [INC-P016, Lemma `lem:source-lr`], almost surely under `ν'`: the log-likelihood ratio `λ` of the
source data is the real sum of the log-likelihood ratios of the samples received. -/
lemma priorLogRatio_sourceData_ae_eq {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {ν' νt' : Kernel ι ℝ} [IsMarkovKernel ν'] [IsMarkovKernel νt'] (hac : ∀ j, ν' j ≪ νt' j)
    {N : SourceSpace ι → ι → ℕ} (hN : IsSizeRule N) :
    ∀ᵐ ω ∂(sourceMeasure ν'),
      priorLogRatio (sourceLaw ν' N) (sourceLaw νt' N) (sourceData N ω) =
        ((∑ j, ∑ i ∈ Finset.range (N ω j), llr (ν' j) (νt' j) (ω.2 j i) : ℝ) : EReal) := by
  obtain ⟨hDm, hlaw⟩ := sourceLaw_eq_withDensity_prod hN hac
  have hacs : sourceLaw ν' N ≪ sourceLaw νt' N := hlaw ▸ withDensity_absolutelyContinuous _ _
  have h := Measure.rnDeriv_withDensity (sourceLaw νt' N) hDm
  rw [← hlaw] at h
  have hD : QuasiMeasurePreserving (sourceData N) (sourceMeasure ν') (sourceLaw ν' N) :=
    (MeasurePreserving.mk (measurable_sourceData hN.measurable) rfl).quasiMeasurePreserving
  have hval : ∀ᵐ ω ∂(sourceMeasure ν'), ∀ j i,
      ENNReal.log ((ν' j).rnDeriv (νt' j) (ω.2 j i)) = (llr (ν' j) (νt' j) (ω.2 j i) : EReal) := by
    refine ae_all_iff.2 fun j ↦ ae_all_iff.2 fun i ↦ ?_
    have hj : ∀ᵐ y ∂(ν' j), ENNReal.log ((ν' j).rnDeriv (νt' j) y) =
        (llr (ν' j) (νt' j) y : EReal) := by
      filter_upwards [Measure.rnDeriv_pos (hac j), (hac j) (Measure.rnDeriv_ne_top (ν' j) (νt' j))]
        with y h0 h1
      exact ENNReal.log_pos_real h0.ne' h1
    exact (MeasurePreserving.mk (f := fun ω : SourceSpace ι ↦ ω.2 j i) (by fun_prop)
      (map_eval_sourceMeasure ν' j i)).quasiMeasurePreserving.ae hj
  filter_upwards [hval, hD.ae (priorLogRatio_ae_eq hacs), hD.ae (hacs h)]
    with ω h1 h2 h3
  rw [h2, h3, log_prod_sourceData (fun j ↦ (ν' j).rnDeriv (νt' j))]
  simp only [h1, EReal.coe_finsetSum]

variable {α 𝒵 : Type*} [MeasurableSpace α] [MeasurableSpace 𝒵]

/-- For fixed prior data `z`, the online law of a learner with prior data depends only on its
policies at `z`: it is that of any learner of [INC-P003] with the same policies at some `s`. -/
lemma onlineKernel_apply_eq_of_policy_eq {π : PriorDataAlgorithm 𝒵 α} {τ : TransferAlgorithm α}
    (ν : Kernel α ℝ) [IsMarkovKernel ν] {z : 𝒵} {s : Source α}
    (h : ∀ n (x : Fin n → α × ℝ), π.policy n (z, x) = τ.policy n (s, x)) :
    ∀ T, π.onlineKernel ν T z = onlineKernel τ ν T s
  | 0 => rfl
  | T + 1 => by
    have hstep : Kernel.sectR (π.stepKernel ν T) z =
        Kernel.sectR (TransferBandits.stepKernel τ ν T) s := by
      ext x : 1
      rw [Kernel.sectR_apply, Kernel.sectR_apply, PriorDataAlgorithm.stepKernel,
        TransferBandits.stepKernel,
        Kernel.compProd_apply_eq_compProd_sectR, Kernel.compProd_apply_eq_compProd_sectR, h]
      rfl
    rw [PriorDataAlgorithm.onlineKernel, onlineKernel,
      Kernel.map_apply _ (MeasurableEquiv.measurable _),
      Kernel.map_apply _ (MeasurableEquiv.measurable _), Kernel.compProd_apply_eq_compProd_sectR,
      Kernel.compProd_apply_eq_compProd_sectR, onlineKernel_apply_eq_of_policy_eq ν h T, hstep]

/-- The history of a prior game is that of the stack model, for the choice functions of the
strategy at the given randomisation. `Incognita.P010.state_snd_eq_stackHist` is the case of a
strategy that ignores its randomisation. -/
lemma state_snd_eq_stackHist_act [DecidableEq α] (g : PriorStrategy α) (ω : SourceSpace α) :
    ∀ n, (g.state ω n).2 = stackHist (fun r h ↦ g.act r (ω.1, h)) ω.2 n
  | 0 => funext fun i ↦ i.elim0
  | n + 1 => by
    have ih := state_snd_eq_stackHist_act g ω n
    have hc : ∀ a, (g.state ω n).1 a =
        onlineCount a (stackHist (fun r h ↦ g.act r (ω.1, h)) ω.2 n) := fun a ↦ by
      rw [PriorStrategy.state_fst_eq_card, ih, onlineCount]
      congr
    rw [PriorStrategy.state_succ, stackHist_succ]
    simp only [MeasurableEquiv.finSuccProd_symm_apply]
    rw [ih, hc]

/-- **The stack model of a randomised learner, for given sampling functions**: if `F n x` samples
the arm of the round `n` from a uniform variable, for the prior data and the history `x`, then the
law of the game is that of the stack model with the choice functions `F n (z, h) (v n)`. -/
lemma priorGame_eq_map_priorStackHist_of_map_eq [Finite α] [MeasurableSingletonClass α]
    {π : PriorDataAlgorithm 𝒵 α} {F : (n : ℕ) → 𝒵 × (Fin n → α × ℝ) → I → α}
    (hFm : ∀ n, Measurable (Function.uncurry (F n)))
    (hF : ∀ n x, (volume : Measure I).map (F n x) = π.policy n x) (P : Measure 𝒵)
    [IsProbabilityMeasure P] (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ) :
    priorGame P ν π T =
      (priorStackMeasure P (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) ν).map
        fun x ↦ (x.1, priorStackHist
          (fun n (p : 𝒵 × (ℕ → I) × (Fin n → α × ℝ)) ↦ F n (p.1, p.2.2) (p.2.1 n)) T x) := by
  classical
  have : Countable α := Finite.to_countable
  obtain ⟨f, hf⟩ : ∃ f : (n : ℕ) → 𝒵 × (ℕ → I) × (Fin n → α × ℝ) → α,
      f = fun n p ↦ F n (p.1, p.2.2) (p.2.1 n) := ⟨_, rfl⟩
  have hfm : ∀ n, Measurable (f n) := fun n ↦ hf ▸ (hFm n).comp
    ((measurable_fst.prodMk measurable_snd.snd).prodMk
      ((measurable_pi_apply n).comp measurable_snd.fst))
  rw [← hf]
  have hHm := measurable_priorStackHist hfm T
  have hHz : ∀ z, Measurable fun y : SourceSpace α ↦ priorStackHist f T (z, y) := fun z ↦
    hHm.comp (measurable_const.prodMk measurable_id)
  -- the online law at fixed prior data
  have key : ∀ z, π.onlineKernel ν T z = (sourceMeasure ν).map
      fun y ↦ priorStackHist f T (z, y) := by
    intro z
    have hz : ∀ n, Measurable fun p : Hist Unit α ℝ n × Unit ↦ (z, histPairs p.1) :=
      fun n ↦ by fun_prop
    let alg : Algorithm Unit α ℝ :=
      { policy := fun n ↦ (π.policy n).comap _ (hz n)
        isMarkovKernel_policy := fun n ↦ Kernel.IsMarkovKernel.comap _ (hz n) }
    have hgm : ∀ r, Measurable fun p : (ℕ → I) × (Fin r → α × ℝ) ↦ ((z, p.2), p.1 r) :=
      fun r ↦ by fun_prop
    let g : PriorStrategy α :=
      ⟨fun r p ↦ F r (z, p.2) (p.1 r), fun r ↦ (hFm r).comp (hgm r)⟩
    let e : α ≃ α := Equiv.refl α
    let A : ℕ → Bandits.ArrayModel.ProbSpace α ℝ → α :=
      fun n ω ↦ g.act n (ω.1, (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2)
    let R : ℕ → Bandits.ArrayModel.ProbSpace α ℝ → ℝ :=
      fun n ω ↦ ω.2 ((g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A n ω)) (e (A n ω))
    have hA : ∀ n ω, A n ω = g.act n (ω.1, (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2) :=
      fun _ _ ↦ rfl
    have hR : ∀ n ω,
        R n ω = ω.2 ((g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A n ω)) (e (A n ω)) :=
      fun _ _ ↦ rfl
    have hseq := Incognita.P000.isAlgEnvSeq_stackRun (e := e) alg ν ν (fun _ ↦ rfl)
      (fun r h ↦ ⟨F r (z, h), fun _ ↦ rfl, hF r (z, h)⟩) hA hR
    have hT : Measurable fun (w : ℕ → α → ℝ) (a : α) (j : ℕ) ↦ w j a := by fun_prop
    have h_hist : (fun ω ↦ histPairs (history (noObs _) A R T ω)) =
        (fun y : SourceSpace α ↦ priorStackHist f T (z, y)) ∘
          Prod.map id (fun (w : ℕ → α → ℝ) (a : α) (j : ℕ) ↦ w j a) := by
      funext ω
      rw [Incognita.P000.history_stackRun hA hR, histPairs_pairsHist,
        state_snd_eq_stackHist_act, hf]
      rfl
    rw [onlineKernel_apply_eq_of_policy_eq (τ := TransferAlgorithm.ofAlgorithm alg)
        (s := (0, 0)) ν (fun _ _ ↦ rfl) T, onlineKernel_ofAlgorithm_apply hseq T, h_hist,
      ← Measure.map_map (hHz z) (measurable_id.prodMap hT),
      ← sourceMeasure_eq_map_arrayMeasure]
  ext B hB
  rw [priorGame, Measure.compProd_apply hB, Measure.map_apply (measurable_fst.prodMk hHm) hB,
    priorStackMeasure, Measure.prod_apply ((measurable_fst.prodMk hHm) hB)]
  refine lintegral_congr fun z ↦ ?_
  rw [key z, Measure.map_apply (hHz z) (measurable_prodMk_left hB)]
  rfl

/-- **The stack model of a randomised learner** [INC-P016, def:model]: a learner with prior data is
given by measurable choice functions `f` of the prior data, of a sequence of independent uniform
variables and of the history; for every law of the prior data and every bandit, the law of its game
is that of the prior data and of the history of the stack model. -/
lemma exists_priorGame_eq_map_priorStackHist [Finite α] [Nonempty α] [MeasurableSingletonClass α]
    (π : PriorDataAlgorithm 𝒵 α) :
    ∃ f : (n : ℕ) → 𝒵 × (ℕ → I) × (Fin n → α × ℝ) → α, (∀ n, Measurable (f n)) ∧
      ∀ (P : Measure 𝒵) [IsProbabilityMeasure P] (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ),
        priorGame P ν π T =
          (priorStackMeasure P (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) ν).map
            fun x ↦ (x.1, priorStackHist f T x) := by
  have : Countable α := Finite.to_countable
  choose F hFm hF using fun n ↦ Kernel.exists_measurable_map_eq_unitInterval (π.policy n)
  exact ⟨fun n p ↦ F n (p.1, p.2.2) (p.2.1 n), fun n ↦ (hFm n).comp
    ((measurable_fst.prodMk measurable_snd.snd).prodMk
      ((measurable_pi_apply n).comp measurable_snd.fst)),
    fun P _ ν _ T ↦ priorGame_eq_map_priorStackHist_of_map_eq hFm hF P ν T⟩

/-- The stack model whose prior data are the source data of the sizes `N` is the image of the
product of the source space and of the target stacks. -/
lemma priorStackMeasure_sourceLaw {ι 𝒱 : Type*} [MeasurableSpace ι] [MeasurableSpace 𝒱]
    (ν' : Kernel ι ℝ) {N : SourceSpace ι → ι → ℕ} (hN : Measurable N)
    (Q : Measure 𝒱) [IsProbabilityMeasure Q] (ν : Kernel α ℝ) [IsMarkovKernel ν] :
    priorStackMeasure (sourceLaw ν' N) Q ν =
      (priorStackMeasure (sourceMeasure ν') Q ν).map (Prod.map (sourceData N) id) := by
  rw [priorStackMeasure, priorStackMeasure, sourceLaw,
    ← Measure.map_prod_map _ _ (measurable_sourceData hN) measurable_id, Measure.map_id]

end Incognita.P016
