/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForLML.SequentialLearning.AlgorithmMixture
public import Incognita.TransferBandits.LMLHistory
public import LeanMachineLearning.SequentialLearning.Comap
public import LeanMachineLearning.SequentialLearning.StationaryEnv

/-! # A transfer learner with a hidden randomisation is a transfer learner

A transfer learner of [INC-P003] is a family of kernels of the source data and of the online
history. A learner that draws a random seed once and reuses it at every round (the rounding
variables of [INC-P013, def:algo]) is a mixture of transfer learners. By Kuhn's theorem, one
transfer learner has, given the source data, the law of the online history of the mixture, for
every bandit and every horizon (`exists_transferAlgorithm_mixture`).

The proof reads the source data as a constant observation of an LML algorithm
(`map_hist_trajMeasure_stationary_dirac`) and applies Kuhn's theorem for LML's algorithms with
observations (`Learning.exists_algorithm_lintegral_hist_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal

namespace Incognita.TransferBandits

variable {α : Type*} [MeasurableSpace α]

/-- The transfer learner of an LML algorithm that observes the source data at every round. -/
noncomputable def TransferAlgorithm.ofObserving (alg : Algorithm (Source α) α ℝ) :
    TransferAlgorithm α where
  policy n := (alg.policy n).comap
    (fun p : Source α × (Fin n → α × ℝ) ↦ ((fun i ↦ (p.1, p.2 i)), p.1)) (by fun_prop)

/-- For an algorithm that ignores its observation, `ofObserving` is the source-ignoring learner
`ofAlgorithm`. -/
lemma TransferAlgorithm.ofObserving_comapObs_const (alg : Algorithm Unit α ℝ) :
    ofObserving (alg.comapObs (fun _ : Source α ↦ ()) measurable_const) = ofAlgorithm alg := rfl

/-- Against the stationary environment that shows the source data `s` at every round and answers
with the bandit `ν`, the history of an algorithm that observes the source data is the online history
of its transfer learner given `s`, with the observation `s` at every round. -/
lemma map_hist_trajMeasure_stationary_dirac (alg : Algorithm (Source α) α ℝ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (s : Source α) (T : ℕ) :
    (trajMeasure alg (.stationary (.dirac s) (ν.prodMkLeft (Source α)))).map (IT.hist T) =
      (onlineKernel (.ofObserving alg) ν T s).map fun x i ↦ (s, x i) := by
  have h := IT.isAlgEnvSeq_trajMeasure alg
    (.stationary (.dirac s) (ν.prodMkLeft (Source α)))
  have hφ : ∀ n, Measurable fun (x : Fin n → α × ℝ) (i : Fin n) ↦ (s, x i) := fun n ↦ by fun_prop
  have hH : ∀ n, Measurable (IT.hist (𝓞 := Source α) (𝓐 := α) (𝓨 := ℝ) n) := IT.measurable_hist
  induction T with
  | zero =>
    rw [onlineKernel, Kernel.deterministic_apply, Measure.map_dirac' (hφ 0)]
    have : (IT.hist 0 : (ℕ → Round (Source α) α ℝ) → _) =
        fun _ ↦ fun i : Fin 0 ↦ (s, (Fin.elim0 i : α × ℝ)) := funext fun _ ↦ Subsingleton.elim _ _
    rw [this, Measure.map_const, measure_univ, one_smul]
  | succ T ih =>
    set e := MeasurableEquiv.finSuccProd (Round (Source α) α ℝ) T
    set e' := MeasurableEquiv.finSuccProd (α × ℝ) T
    have hstep := (h.hasCondDistrib_step T).map_eq
    rw [IT.history_obs_action_feedback] at hstep
    have hsucc : (IT.hist (T + 1) : (ℕ → Round (Source α) α ℝ) → _) =
        e.symm ∘ fun ω ↦ (IT.hist T ω, step IT.obs IT.action IT.feedback T ω) := by
      rw [← IT.history_obs_action_feedback, history_succ, IT.history_obs_action_feedback]
    rw [hsucc, ← Measure.map_map e.symm.measurable ((hH T).prodMk (h.measurable_step T)), hstep, ih,
      onlineKernel, Kernel.map_apply _ e'.symm.measurable,
      Measure.map_map (hφ (T + 1)) e'.symm.measurable, Kernel.compProd_apply_eq_compProd_sectR]
    ext A hA
    have hA1 := e.symm.measurable hA
    have hA2 := ((hφ (T + 1)).comp e'.symm.measurable) hA
    rw [Measure.map_apply e.symm.measurable hA, Measure.compProd_apply hA1,
      Measure.map_apply ((hφ (T + 1)).comp e'.symm.measurable) hA, Measure.compProd_apply hA2,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hA1) (hφ T)]
    refine lintegral_congr fun x ↦ ?_
    have hA3 := measurable_prodMk_left (x := fun i : Fin T ↦ (s, x i)) hA1
    have hA4 := measurable_prodMk_left (x := x) hA2
    rw [Kernel.sectR_apply, stepKernel, Kernel.compProd_apply hA4, Learning.stepKernel,
      Kernel.compProd_apply hA3]
    simp only [obs_stationary, feedback_stationary, Kernel.const_apply]
    rw [lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left' hA3 _),
      Kernel.compProd_apply (measurable_prodMk_left hA3)]
    refine lintegral_congr fun a ↦ ?_
    simp only [Kernel.comap_apply]
    congr 1
    ext y
    simp only [Set.mem_preimage, Function.comp_apply]
    refine iff_of_eq (congrArg (· ∈ A) (funext fun i ↦ ?_))
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [e, e']

/-- **Kuhn's theorem for transfer learners**: for a probability `P` on `R` and a jointly measurable
family `π r` of transfer learners, there is one transfer learner whose online law, given the source
data, is the mixture of the online laws of the `π r` under `P`, for every bandit, every horizon and
every source data. -/
theorem exists_transferAlgorithm_mixture [Finite α] [Nonempty α] [MeasurableSingletonClass α]
    {R : Type*} [MeasurableSpace R] (P : Measure R) [IsProbabilityMeasure P]
    (π : R → TransferAlgorithm α)
    (hπ : ∀ n a, Measurable fun x : R × (Source α × (Fin n → α × ℝ)) ↦
      (π x.1).policy n x.2 {a}) :
    ∃ π' : TransferAlgorithm α, ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ) (s : Source α)
      (f : (Fin T → α × ℝ) → ℝ≥0∞), Measurable f →
        (Measurable fun r ↦ ∫⁻ x, f x ∂(onlineKernel (π r) ν T s)) ∧
        ∫⁻ x, f x ∂(onlineKernel π' ν T s) =
          ∫⁻ r, ∫⁻ x, f x ∂(onlineKernel (π r) ν T s) ∂P := by
  set alg : R → Algorithm (Source α) α ℝ := fun r ↦
    { policy := fun n ↦ ((π r).policy n).comap
        (fun p : Hist (Source α) α ℝ n × Source α ↦ (p.2, fun i ↦ (p.1 i).2)) (by fun_prop)
      isMarkovKernel_policy := fun n ↦ Kernel.IsMarkovKernel.comap _ (by fun_prop) } with halg
  obtain ⟨alg', h⟩ := exists_algorithm_lintegral_hist_eq P alg fun n a ↦
    (hπ n a).comp (f := fun x : R × (Hist (Source α) α ℝ n × Source α) ↦
      (x.1, (x.2.2, fun i ↦ (x.2.1 i).2))) (by fun_prop)
  have key : ∀ (alg : Algorithm (Source α) α ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ)
      (s : Source α) (f : (Fin T → α × ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ ω, f (fun i ↦ (IT.hist T ω i).2)
          ∂(trajMeasure alg (.stationary (.dirac s) (ν.prodMkLeft (Source α)))) =
        ∫⁻ x, f x ∂(onlineKernel (.ofObserving alg) ν T s) := by
    intro alg ν _ T s f hf
    rw [← lintegral_map (f := fun h : Hist (Source α) α ℝ T ↦ f fun i ↦ (h i).2)
      (hf.comp (by fun_prop)) (IT.measurable_hist T), map_hist_trajMeasure_stationary_dirac,
      lintegral_map (f := fun h : Hist (Source α) α ℝ T ↦ f fun i ↦ (h i).2)
        (hf.comp (by fun_prop)) (by fun_prop)]
  have hsec : ∀ r, TransferAlgorithm.ofObserving (alg r) = π r := fun r ↦ rfl
  refine ⟨.ofObserving alg', fun ν _ T s f hf ↦ ?_⟩
  have := h (.stationary (.dirac s) (ν.prodMkLeft (Source α))) T (fun h ↦ f fun i ↦ (h i).2)
    (hf.comp (by fun_prop))
  simpa only [key _ ν T s f hf, hsec] using this

/-- The integrals of a jointly measurable family against the online laws of a jointly measurable
family of transfer learners are jointly measurable in the parameter and the source data. -/
lemma measurable_lintegral_onlineKernel [Finite α] [MeasurableSingletonClass α]
    {R : Type*} [MeasurableSpace R] {π : R → TransferAlgorithm α}
    (hπ : ∀ n a, Measurable fun x : R × (Source α × (Fin n → α × ℝ)) ↦ (π x.1).policy n x.2 {a})
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ) {f : R × (Source α × (Fin T → α × ℝ)) → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable fun p : R × Source α ↦
      ∫⁻ x, f (p.1, (p.2, x)) ∂(onlineKernel (π p.1) ν T p.2) := by
  have := Fintype.ofFinite α
  induction T with
  | zero =>
    simp_rw [onlineKernel, Kernel.deterministic_apply]
    have h : ∀ p : R × Source α, Measurable fun x ↦ f (p.1, (p.2, x)) := fun p ↦
      hf.comp (by fun_prop)
    simp_rw [fun p : R × Source α ↦ lintegral_dirac' (Fin.elim0 : Fin 0 → α × ℝ) (h p)]
    exact hf.comp (by fun_prop)
  | succ T ih =>
    set e := MeasurableEquiv.finSuccProd (α × ℝ) T
    have hstep : ∀ p : R × Source α, ∫⁻ x, f (p.1, (p.2, x)) ∂(onlineKernel (π p.1) ν (T + 1) p.2) =
        ∫⁻ x, ∑ a, (∫⁻ y, f (p.1, (p.2, e.symm (x, (a, y)))) ∂(ν a)) *
          (π p.1).policy T (p.2, x) {a} ∂(onlineKernel (π p.1) ν T p.2) := fun p ↦ by
      have h1 : Measurable fun x ↦ f (p.1, (p.2, x)) := hf.comp (by fun_prop)
      rw [onlineKernel, Kernel.map_apply _ e.symm.measurable, lintegral_map h1 e.symm.measurable,
        Kernel.lintegral_compProd (f := fun q ↦ f (p.1, (p.2, e.symm q))) _ _ _
          (h1.comp e.symm.measurable)]
      refine lintegral_congr fun x ↦ ?_
      rw [stepKernel, Kernel.lintegral_compProd (f := fun q ↦ f (p.1, (p.2, e.symm (x, q)))) _ _ _
        ((h1.comp e.symm.measurable).comp measurable_prodMk_left), lintegral_fintype]
      rfl
    simp_rw [hstep]
    refine ih (f := fun q ↦ ∑ a, (∫⁻ y, f (q.1, (q.2.1, e.symm (q.2.2, (a, y)))) ∂(ν a)) *
      (π q.1).policy T q.2 {a}) (Finset.measurable_sum _ fun a _ ↦ Measurable.mul ?_ (hπ T a))
    exact Measurable.lintegral_prod_right' (f := fun q : (R × (Source α × (Fin T → α × ℝ))) × ℝ ↦
      f (q.1.1, (q.1.2.1, e.symm (q.1.2.2, (a, q.2))))) (hf.comp (by fun_prop))

/-- **The law of the game of a mixture**: a transfer learner whose online law is the mixture of
those of the `π r` (`exists_transferAlgorithm_mixture`) has as law of the game the mixture of their
laws of the game: the seed `r` is independent of the source phase. -/
lemma lintegral_gameMeasure_mixture [Finite α] [MeasurableSingletonClass α]
    {R : Type*} [MeasurableSpace R] {P : Measure R} [IsProbabilityMeasure P]
    {π : R → TransferAlgorithm α} {π' : TransferAlgorithm α}
    (hπ : ∀ n a, Measurable fun x : R × (Source α × (Fin n → α × ℝ)) ↦ (π x.1).policy n x.2 {a})
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {T : ℕ}
    (h : ∀ (s : Source α) (f : (Fin T → α × ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f x ∂(onlineKernel π' ν T s) = ∫⁻ r, ∫⁻ x, f x ∂(onlineKernel (π r) ν T s) ∂P)
    (ν' : Kernel α ℝ) [IsMarkovKernel ν'] (N : SourceSpace α → α → ℕ)
    {f : Source α × (Fin T → α × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(gameMeasure ν' N ν π' T) = ∫⁻ r, ∫⁻ x, f x ∂(gameMeasure ν' N ν (π r) T) ∂P := by
  simp_rw [gameMeasure, Measure.lintegral_compProd hf]
  rw [lintegral_lintegral_swap (measurable_lintegral_onlineKernel hπ ν T
    (f := fun q ↦ f q.2) (hf.comp measurable_snd)).aemeasurable]
  exact lintegral_congr fun s ↦ h s _ (hf.comp measurable_prodMk_left)

end Incognita.TransferBandits
