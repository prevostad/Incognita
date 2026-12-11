/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LMLHistory
public import Incognita.TransferBandits.SizeRules
public import LMLExplore.SequentialLearning.Algorithm
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P000: a strategy of a prior game, played on the reward array, is a run of the learner

This file is a step of the proof of [INC-P000, Lemma `lem:stacks`(i)].

The learner is realized by a strategy `g` of a prior bandit game of P003 (`PriorStrategy`). At
round `r` it pulls `g.act r (U, h)`, where `U` is the randomization and `h` the earlier pairs
(arm, reward). The hypothesis `hg` says that this action is `f (U r)` for a map `f` that sends
the uniform law to the policy of `alg` at the history `h`. The strategy is played on LML's
array space `(ℕ → I) × (ℕ → β → ℝ)` under `arrayMeasure ν'`: the stack of the arm `a` is the
row `e a` of the array, read by count. `e : α ≃ β` lets the space live in a smaller universe
than the arms. The run is then an algorithm-environment sequence of `alg` against the bandit
`ν`, with `ν a = ν' (e a)`. The proof adapts the one of LML's array model
(`Bandits.ArrayModel.isAlgEnvSeq_arrayMeasure`), whose actions are `algFunction alg n (history)
(U n)`; here they are those of any such strategy.

## Main statements

* `state_snd_apply`: the history of a prior game holds the arm and the stack value of each
  round.
* `state_eq_of_agree`: two source points with the same randomization, whose stacks agree except
  for the values of index `≥ m` of one arm `a`, give the same states while the count of `a` is
  at most `m`.
* `isAlgEnvSeq_stackRun`: the run of `g` on the reward array is a run of `alg` against
  `Environment.bandit ν`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped unitInterval

namespace Incognita.P000

open Incognita.TransferBandits

variable {α : Type*} [DecidableEq α] [MeasurableSpace α]

/-- [INC-P003, Definition `def:prior-game`] The `i`-th pair of the history of a prior game
holds the arm `A'_i` pulled at round `i` and the value read on its stack at its count after `i`
rounds. -/
lemma state_snd_apply (g : PriorStrategy α) (ω : SourceSpace α) {n : ℕ} (i : Fin n) :
    (g.state ω n).2 i = (g.act i (ω.1, (g.state ω i).2),
      ω.2 (g.act i (ω.1, (g.state ω i).2)) ((g.state ω i).1 (g.act i (ω.1, (g.state ω i).2)))) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [PriorStrategy.state_succ]
    simp only [MeasurableEquiv.finSuccProd_symm_apply]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [ih]

/-- Two source points with the same randomization, whose stacks agree except for the values of
index `≥ m` of the arm `a`, give the same state after `n` rounds when the count of `a` after `n`
rounds is at most `m` on the first point. -/
lemma state_eq_of_agree (g : PriorStrategy α) {ω ω' : SourceSpace α} (a : α) {m n : ℕ}
    (h1 : ω.1 = ω'.1) (h2 : ∀ c j, (c ≠ a ∨ j < m) → ω.2 c j = ω'.2 c j)
    (hm : (g.state ω n).1 a ≤ m) : g.state ω n = g.state ω' n := by
  refine g.state_eq_of_eqOn_box (n := fun c ↦ if c = a then m else (g.state ω n).1 c) h1
    (fun c j hj ↦ h2 c j ?_) n fun c ↦ ?_
  · by_cases hc : c = a
    · simp only [hc, ↓reduceIte] at hj
      exact Or.inr hj
    · exact Or.inl hc
  · by_cases hc : c = a
    · subst hc
      simpa using hm
    · simp [hc]

/-- A strategy that reads only the coordinate `U r` of the randomization at round `r` gives the
same state after `n` rounds on two points with the same stacks and the same `U i`, `i < n`. -/
lemma state_eq_of_fst_eq (g : PriorStrategy α)
    (hg : ∀ r (u u' : ℕ → I) h, u r = u' r → g.act r (u, h) = g.act r (u', h))
    {ω ω' : SourceSpace α} {n : ℕ} (h1 : ∀ i < n, ω.1 i = ω'.1 i) (h2 : ω.2 = ω'.2) :
    g.state ω n = g.state ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := ih fun i hi ↦ h1 i (by omega)
    rw [PriorStrategy.state_succ, PriorStrategy.state_succ]
    simp only
    rw [hn, hg n ω.1 ω'.1 _ (h1 n (by omega)), h2]

/-! ### The run of a strategy on the reward array -/

section Array

variable {β : Type*} [MeasurableSpace β] {e : α ≃ β} {g : PriorStrategy α}
  {A : ℕ → Bandits.ArrayModel.ProbSpace β ℝ → α} {R : ℕ → Bandits.ArrayModel.ProbSpace β ℝ → ℝ}

omit [MeasurableSpace β] in
/-- The history of the run of `g` on the reward array is the history of the prior game on the
source point `(U, (a, j) ↦ ω.2 j (e a))`. -/
lemma history_stackRun
    (hA : ∀ n ω, A n ω = g.act n (ω.1, (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2))
    (hR : ∀ n ω, R n ω = ω.2 ((g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A n ω)) (e (A n ω)))
    (n : ℕ) (ω : Bandits.ArrayModel.ProbSpace β ℝ) :
    history (noObs _) A R n ω = pairsHist (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2 := by
  funext i
  simp [history_apply, pairsHist, state_snd_apply, hA, hR]

omit [MeasurableSpace β] in
/-- The counts of the run of `g` on the reward array are the counts of the prior game. -/
lemma pullCount_stackRun
    (hA : ∀ n ω, A n ω = g.act n (ω.1, (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2))
    (hR : ∀ n ω, R n ω = ω.2 ((g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A n ω)) (e (A n ω)))
    (a : α) (n : ℕ) (ω : Bandits.ArrayModel.ProbSpace β ℝ) :
    pullCount A a n ω = (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 a := by
  rw [pullCount_eq_pullCount' (O := noObs _) (R' := R), history_stackRun hA hR,
    PriorStrategy.state_fst_eq_card, pullCount'_eq_sum, Finset.card_filter]
  rfl

variable [Finite α] [MeasurableSingletonClass α]

/-- The run of `g` on the reward array is measurable. -/
lemma measurable_stackRun [Countable β] [MeasurableSingletonClass β]
    (hA : ∀ n ω, A n ω = g.act n (ω.1, (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2))
    (hR : ∀ n ω, R n ω = ω.2 ((g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A n ω)) (e (A n ω)))
    (n : ℕ) :
    Measurable (fun ω : Bandits.ArrayModel.ProbSpace β ℝ ↦
      g.state (ω.1, fun a j ↦ ω.2 j (e a)) n) ∧ Measurable (A n) ∧
      Measurable (R n) := by
  have hst : Measurable fun ω : Bandits.ArrayModel.ProbSpace β ℝ ↦
      g.state (ω.1, fun a j ↦ ω.2 j (e a)) n :=
    (g.measurable_state n).comp (measurable_fst.prodMk (by fun_prop))
  have hAm : Measurable (A n) := by
    rw [funext (hA n)]
    exact (g.measurable_act n).comp (measurable_fst.prodMk hst.snd)
  refine ⟨hst, hAm, ?_⟩
  rw [funext (hR n)]
  have h : Measurable fun q : (ℕ → β → ℝ) × (ℕ × β) ↦ q.1 q.2.1 q.2.2 :=
    measurable_from_prod_countable_left fun y ↦ by
      dsimp only
      exact (measurable_pi_apply y.1).eval
  refine h.comp (measurable_snd.prodMk (Measurable.prodMk ?_ ?_))
  · exact (measurable_from_prod_countable_left (f := fun q : (α → ℕ) × α ↦ q.1 q.2)
      fun _ ↦ measurable_pi_apply _).comp (hst.fst.prodMk hAm)
  · exact (measurable_of_countable e).comp hAm

/-- **The actions.** Under `arrayMeasure ν'`, the action of round `n` of the run of `g` has the
conditional law `alg.policy n` given the history: it is `f (U n)` for a map `f` of the history
that sends the uniform law to the policy, and `U n` is independent of the history, which reads
`U 0, …, U (n - 1)` and the array only. -/
lemma hasCondDistrib_action_stackRun [Countable β] [MeasurableSingletonClass β]
    (alg : Algorithm Unit α ℝ) (ν' : Kernel β ℝ) [IsMarkovKernel ν']
    (hg : ∀ (r : ℕ) (h : Fin r → α × ℝ), ∃ f : I → α, (∀ u : ℕ → I, g.act r (u, h) = f (u r)) ∧
      (volume : Measure I).map f = alg.policy r (pairsHist h, ()))
    (hA : ∀ n ω, A n ω = g.act n (ω.1, (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2))
    (hR : ∀ n ω, R n ω = ω.2 ((g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A n ω)) (e (A n ω)))
    (n : ℕ) :
    HasCondDistrib (A n) (fun ω ↦ (history (noObs _) A R n ω, noObs _ n ω)) (alg.policy n)
      (Bandits.ArrayModel.arrayMeasure ν') := by
  have hgu : ∀ r (u u' : ℕ → I) h, u r = u' r → g.act r (u, h) = g.act r (u', h) := by
    intro r u u' h hu
    obtain ⟨f, hf, -⟩ := hg r h
    rw [hf, hf, hu]
  have hmeas := fun n ↦ measurable_stackRun (e := e) (g := g) hA hR n
  have hH : Measurable (history (noObs _) A R n) :=
    measurable_history (fun _ ↦ measurable_const) (fun n ↦ (hmeas n).2.1) (fun n ↦ (hmeas n).2.2) n
  -- the history reads `U 0, …, U (n - 1)` and the array only
  have hHc : Measurable[MeasurableSpace.comap (fun ω : Bandits.ArrayModel.ProbSpace β ℝ ↦
      (fun i : Fin n ↦ ω.1 i, ω.2)) inferInstance] (history (noObs _) A R n) := by
    have h_eq : history (noObs _) A R n = (history (noObs _) A R n ∘
        (fun p ↦ (fun i : ℕ ↦ if hi : i < n then p.1 ⟨i, hi⟩ else 0, p.2))) ∘
          (fun ω : Bandits.ArrayModel.ProbSpace β ℝ ↦ (fun (i : Fin n) ↦ ω.1 i, ω.2)) := by
      funext ω
      simp only [Function.comp_apply]
      rw [history_stackRun hA hR, history_stackRun hA hR]
      rw [state_eq_of_fst_eq g hgu (ω := (ω.1, fun a j ↦ ω.2 j (e a)))
        (ω' := (fun i ↦ if h : i < n then ω.1 i else 0, fun a j ↦ ω.2 j (e a))) (n := n)
        (fun i hi ↦ by simp [hi]) rfl]
    rw [h_eq]
    refine measurable_comp_comap _ (hH.comp (Measurable.prodMk ?_ (by fun_prop)))
    rw [measurable_pi_iff]
    intro i
    by_cases hi : i < n
    · simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [hi, ↓reduceDIte]
      exact measurable_const
  have hind : IndepFun (fun ω : Bandits.ArrayModel.ProbSpace β ℝ ↦ ω.1 n)
      (history (noObs _) A R n) (Bandits.ArrayModel.arrayMeasure ν') := by
    have h : IndepFun (fun ω : ℕ → I ↦ ω n) (fun ω (i : Fin n) ↦ ω i)
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) := by
      refine (iIndepFun_infinitePi fun _ ↦ measurable_id).indepFun_of_measurable_iSup_comap
        (fun _ ↦ measurable_pi_apply _) (S := Set.Iio n) (by simp) ?_
      rw [measurable_iff_comap_le, MeasurableSpace.comap_pi]
      exact iSup_le fun i ↦ le_iSup₂_of_le (i : ℕ) (Set.mem_Iio.2 i.isLt) le_rfl
    exact (h.fst_prod (ν := Bandits.streamMeasure ν') (by fun_prop)
      (by fun_prop)).of_measurable_right hHc
  have hU : HasCondDistrib (fun ω ↦ ω.1 n)
      (fun ω ↦ (history (noObs _) A R n ω, history (noObs _) A R n ω))
      (Kernel.const _ (volume : Measure I)) (Bandits.ArrayModel.arrayMeasure ν') :=
    (hind.symm.comp (measurable_id.prodMk measurable_id) measurable_id).hasCondDistrib_const
      (by fun_prop) (Bandits.ArrayModel.hasLaw_fst_apply_arrayMeasure ν' n)
  -- the action is a measurable map `φ` of the history and of `U n`
  let φ : Hist Unit α ℝ n × I → α := fun p ↦ g.act n (fun _ ↦ p.2, histPairs p.1)
  have hφ : Measurable φ := (g.measurable_act n).comp
    ((measurable_pi_iff.mpr fun _ ↦ measurable_snd).prodMk ((measurable_histPairs n).comp
      measurable_fst))
  have h := ((hasCondDistrib_self (X := history (noObs _) A R n) hH.aemeasurable).compProd
    hU).comp_left hφ
  have h_ker : (alg.policy n).sectL () = (Kernel.id ⊗ₖ Kernel.const _ volume).map φ := by
    ext h s hs
    rw [Kernel.sectL_apply, Kernel.map_apply' _ hφ _ hs, Kernel.compProd_apply (hφ hs),
      Kernel.id_apply]
    simp only [Kernel.const_apply]
    obtain ⟨f, hf, hfm⟩ := hg n (histPairs h)
    have hφf : (fun v ↦ φ (h, v)) = f := funext fun v ↦ hf (fun _ ↦ v)
    have hfmeas : Measurable f := hφf ▸ hφ.comp measurable_prodMk_left
    rw [lintegral_dirac' _ (measurable_measure_prodMk_left (hφ hs)), pairsHist_histPairs] at *
    rw [← hfm, Measure.map_apply hfmeas hs, ← hφf]
    rfl
  have h_eq : A n = φ ∘ fun ω ↦ (history (noObs _) A R n ω, ω.1 n) := by
    funext ω
    simp only [Function.comp_apply, φ, history_stackRun hA hR, histPairs_pairsHist, hA]
    exact hgu n _ _ _ rfl
  refine hasCondDistrib_prodMk_right_unique_iff.mpr ?_
  rw [h_ker, h_eq]
  exact h

omit [MeasurableSpace β] [Finite α] [MeasurableSingletonClass α] in
/-- Removing the value of index `m` from the stack of `a` (LML's `truncRow`, the later values
shifted down) does not change the first `n` rounds of the run of `g` when `a` has been pulled at
most `m` times in them, on the original point or on the modified one. -/
lemma state_truncRow [DecidableEq β]
    (hA : ∀ n ω, A n ω = g.act n (ω.1, (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2))
    (hR : ∀ n ω, R n ω = ω.2 ((g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A n ω)) (e (A n ω)))
    (a : α) (m n : ℕ) (ω : Bandits.ArrayModel.ProbSpace β ℝ)
    (hm : pullCount A a n ω ≤ m ∨ pullCount A a n (Bandits.ArrayModel.truncRow (e a) m ω) ≤ m) :
    g.state ((Bandits.ArrayModel.truncRow (e a) m ω).1,
        fun c j ↦ (Bandits.ArrayModel.truncRow (e a) m ω).2 j (e c)) n =
      g.state (ω.1, fun c j ↦ ω.2 j (e c)) n := by
  have h2 : ∀ c j, (c ≠ a ∨ j < m) →
      ω.2 j (e c) = (Bandits.ArrayModel.truncRow (e a) m ω).2 j (e c) := by
    intro c j hcj
    by_cases hc : c = a
    · subst hc
      have hj : j < m := hcj.resolve_left (not_not.mpr rfl)
      simp [Bandits.ArrayModel.truncRow, hj]
    · simp [Bandits.ArrayModel.truncRow, e.injective.ne hc]
  rw [pullCount_stackRun hA hR, pullCount_stackRun hA hR] at hm
  rcases hm with hm | hm
  · exact (state_eq_of_agree g a (ω := (ω.1, fun c j ↦ ω.2 j (e c)))
      (ω' := ((Bandits.ArrayModel.truncRow (e a) m ω).1,
        fun c j ↦ (Bandits.ArrayModel.truncRow (e a) m ω).2 j (e c))) rfl h2 hm).symm
  · exact state_eq_of_agree g a (ω' := (ω.1, fun c j ↦ ω.2 j (e c)))
      (ω := ((Bandits.ArrayModel.truncRow (e a) m ω).1,
        fun c j ↦ (Bandits.ArrayModel.truncRow (e a) m ω).2 j (e c))) rfl
      (fun c j hcj ↦ (h2 c j hcj).symm) hm

variable [Countable β] [MeasurableSingletonClass β]

/-- **The rewards.** Under `arrayMeasure ν'`, given the history, the action `a` of round `n` and
its count `m`, the reward of round `n` of the run of `g` has the law `ν' (e a)`: it is the value
`ω.2 m (e a)`, independent of the modified array `truncRow (e a) m ω`, which determines the
history and the event `{A n = a, N_a(n) = m}`. -/
lemma hasCondDistrib_reward_count_stackRun (ν' : Kernel β ℝ) [IsMarkovKernel ν']
    (hA : ∀ n ω, A n ω = g.act n (ω.1, (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2))
    (hR : ∀ n ω, R n ω = ω.2 ((g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A n ω)) (e (A n ω)))
    (n : ℕ) :
    HasCondDistrib (R n) (fun ω ↦ (history (noObs _) A R n ω, A n ω, pullCount A (A n ω) n ω))
      (((ν'.comap e (measurable_of_countable e)).prodMkRight ℕ).prodMkLeft _)
      (Bandits.ArrayModel.arrayMeasure ν') := by
  classical
  have hmeas := fun n ↦ measurable_stackRun (e := e) (g := g) hA hR n
  have hAm : ∀ n, Measurable (A n) := fun n ↦ (hmeas n).2.1
  have hH : Measurable (history (noObs _) A R n) :=
    measurable_history (fun _ ↦ measurable_const) hAm (fun n ↦ (hmeas n).2.2) n
  have hZ : Measurable fun ω ↦ (A n ω, pullCount A (A n ω) n ω) :=
    (hAm n).prodMk ((measurable_uncurry_pullCount hAm n).comp (measurable_id.prodMk (hAm n)))
  -- the event `{A n = a, N_a(n) = m}` and the history are read on `truncRow (e a) m ω`
  have hE : ∀ a m ω, (A n (Bandits.ArrayModel.truncRow (e a) m ω) = a ∧
      pullCount A a n (Bandits.ArrayModel.truncRow (e a) m ω) = m) ↔
        (A n ω = a ∧ pullCount A a n ω = m) := by
    intro a m ω
    have key : (A n (Bandits.ArrayModel.truncRow (e a) m ω) = a ∧
        pullCount A a n (Bandits.ArrayModel.truncRow (e a) m ω) = m) ∨
          (A n ω = a ∧ pullCount A a n ω = m) →
        A n (Bandits.ArrayModel.truncRow (e a) m ω) = A n ω ∧
          pullCount A a n (Bandits.ArrayModel.truncRow (e a) m ω) = pullCount A a n ω := by
      intro h
      have hst := state_truncRow hA hR a m n ω
        (h.elim (fun h ↦ Or.inr h.2.le) fun h ↦ Or.inl h.2.le)
      rw [hA, hA, pullCount_stackRun hA hR, pullCount_stackRun hA hR, hst]
      exact ⟨rfl, rfl⟩
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := key (Or.inl h)
      exact ⟨h1 ▸ h.1, h2 ▸ h.2⟩
    · intro h
      obtain ⟨h1, h2⟩ := key (Or.inr h)
      exact ⟨h1.symm ▸ h.1, h2.symm ▸ h.2⟩
  have hpre : ∀ a m, (fun ω ↦ (A n ω, pullCount A (A n ω) n ω)) ⁻¹' {(a, m)} =
      {ω | A n ω = a ∧ pullCount A a n ω = m}.indicator (fun _ ↦ (1 : ℕ)) ⁻¹' {1} := by
    intro a m
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.indicator_apply,
      Set.mem_ofPred_eq]
    by_cases ha : A n ω = a
    · subst ha; simp
    · simp [ha]
  have hEm : ∀ a m, MeasurableSet {ω | A n ω = a ∧ pullCount A a n ω = m} := fun a m ↦
    measurableSet_action_eq_and_pullCount_eq hAm n a m
  -- the indicator of the event is a measurable function of `truncRow (e a) m`
  have hind : ∀ a m, Measurable[MeasurableSpace.comap (Bandits.ArrayModel.truncRow (e a) m)
      inferInstance] ({ω | A n ω = a ∧ pullCount A a n ω = m}.indicator (fun _ ↦ (1 : ℕ))) := by
    intro a m
    have h_eq : {ω | A n ω = a ∧ pullCount A a n ω = m}.indicator (fun _ ↦ (1 : ℕ)) =
        {ω | A n ω = a ∧ pullCount A a n ω = m}.indicator (fun _ ↦ (1 : ℕ)) ∘
          Bandits.ArrayModel.truncRow (e a) m := by
      funext ω
      simp only [Function.comp_apply, Set.indicator_apply, Set.mem_ofPred_eq, hE]
    rw [h_eq]
    exact ((measurable_const.indicator (hEm a m)).comp (Measurable.of_comap_le le_rfl))
  refine hasCondDistrib_of_condDistrib_ae_eq (hH.prodMk hZ).aemeasurable
    ((hmeas n).2.2).aemeasurable ?_
  refine condDistrib_prod_of_forall_condDistrib_cond hH (hmeas n).2.2 hZ _ ?_
  intro ⟨a, m⟩ ham
  have h_eq : (((ν'.comap e (measurable_of_countable e)).prodMkRight ℕ).prodMkLeft
      (Hist Unit α ℝ n)).comap (fun h ↦ (h, a, m)) (by fun_prop) = Kernel.const _ (ν' (e a)) := by
    ext; simp
  -- on the event, the reward is `ω.2 m (e a)`
  have hRe : R n =ᵐ[(Bandits.ArrayModel.arrayMeasure ν')[|(fun ω ↦ (A n ω,
      pullCount A (A n ω) n ω)) ⁻¹' {(a, m)}]] fun ω ↦ ω.2 m (e a) := by
    refine ae_cond_of_forall_mem ((measurableSet_singleton _).preimage hZ) fun ω hω ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hω
    obtain ⟨h1, h2⟩ := hω
    rw [hR, ← pullCount_stackRun hA hR, h1, ← h2, h1]
  -- given the event, `ω.2 m (e a)` is independent of the history
  have hindH : (fun ω : Bandits.ArrayModel.ProbSpace β ℝ ↦ ω.2 m (e a)) ⟂ᵢ[
      (Bandits.ArrayModel.arrayMeasure ν')[|(fun ω ↦ (A n ω,
        pullCount A (A n ω) n ω)) ⁻¹' {(a, m)}]] history (noObs _) A R n := by
    let D : Bandits.ArrayModel.ProbSpace β ℝ → Bandits.ArrayModel.ProbSpace β ℝ :=
      fun ω ↦ Bandits.ArrayModel.truncRow (e a) (pullCount A a n ω) ω
    have hHD : Measurable[MeasurableSpace.comap D inferInstance] (history (noObs _) A R n) := by
      have h_eq : history (noObs _) A R n = history (noObs _) A R n ∘ D := by
        funext ω
        simp only [Function.comp_apply, D]
        rw [history_stackRun hA hR, history_stackRun hA hR,
          state_truncRow hA hR a _ n ω (Or.inl le_rfl)]
      rw [h_eq]
      exact hH.comp (Measurable.of_comap_le le_rfl)
    refine IndepFun.of_measurable_right ?_ hHD
    have h_ae : D =ᵐ[(Bandits.ArrayModel.arrayMeasure ν')[|(fun ω ↦ (A n ω,
        pullCount A (A n ω) n ω)) ⁻¹' {(a, m)}]] Bandits.ArrayModel.truncRow (e a) m := by
      refine ae_cond_of_forall_mem ((measurableSet_singleton _).preimage hZ) fun ω hω ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hω
      obtain ⟨h1, h2⟩ := hω
      rw [h1] at h2
      simp only [D, h2]
    refine IndepFun.congr ?_ Filter.EventuallyEq.rfl h_ae.symm
    rw [hpre]
    obtain ⟨f, hf, hf_eq⟩ := (hind a m).exists_eq_measurable_comp
    simp_rw [hf_eq]
    exact indepFun_cond_comp (Z := f) (z := 1)
      (Bandits.ArrayModel.indepFun_snd_apply_truncRow ν' (e a) m)
      (Bandits.ArrayModel.measurable_truncRow (e a) m) hf
  rw [h_eq, condDistrib_congr_left hRe]
  refine (condDistrib_ae_eq_of_indepFun hindH.symm hH.aemeasurable (by fun_prop)).trans
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Kernel.const_apply]
  rw [hpre, cond_of_indepFun, Bandits.ArrayModel.map_snd_apply_arrayMeasure m (e a)]
  · exact ((Bandits.ArrayModel.indepFun_snd_apply_truncRow ν' (e a) m).of_measurable_right
      (hind a m)).symm
  · exact measurable_const.indicator (hEm a m)
  · fun_prop
  · simp
  · rwa [hpre] at ham

/-- [INC-P000, Lemma `lem:stacks`(i)] **The run of a strategy on the reward array is a run of
the learner.** If at every round `r` the arm `g.act r (U, h)` is `f (U r)` for a map `f` that
sends the uniform law to `alg.policy r h`, then under `arrayMeasure ν'` the run of `g`, whose
`(k+1)`-th pull of `a` receives the value `ω.2 k (e a)`, is a run of `alg` against the bandit
`ν`, where `ν a = ν' (e a)`. -/
theorem isAlgEnvSeq_stackRun (alg : Algorithm Unit α ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (ν' : Kernel β ℝ) [IsMarkovKernel ν'] (hνν' : ∀ a, ν' (e a) = ν a)
    (hg : ∀ (r : ℕ) (h : Fin r → α × ℝ), ∃ f : I → α, (∀ u : ℕ → I, g.act r (u, h) = f (u r)) ∧
      (volume : Measure I).map f = alg.policy r (pairsHist h, ()))
    (hA : ∀ n ω, A n ω = g.act n (ω.1, (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2))
    (hR : ∀ n ω, R n ω = ω.2 ((g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A n ω)) (e (A n ω))) :
    IsAlgEnvSeq (noObs _) A R alg (Environment.bandit ν) (Bandits.ArrayModel.arrayMeasure ν') := by
  have hmeas := fun n ↦ measurable_stackRun (e := e) (g := g) hA hR n
  refine isAlgEnvSeq_bandit_of_hasCondDistrib (fun n ↦ (hmeas n).2.1) (fun n ↦ (hmeas n).2.2)
    (hasCondDistrib_action_stackRun alg ν' hg hA hR) fun n ↦ ?_
  have h := (hasCondDistrib_reward_count_stackRun ν' hA hR n).measurableEquiv_comp_right
    MeasurableEquiv.prodAssoc.symm
  have h_eq : (MeasurableEquiv.prodAssoc.symm ∘ fun ω ↦ (history (noObs _) A R n ω, A n ω,
      pullCount A (A n ω) n ω)) = fun ω ↦ ((history (noObs _) A R n ω, A n ω),
        (fun p : Hist Unit α ℝ n × α ↦ pullCount' n p.1 p.2)
          (history (noObs _) A R n ω, A n ω)) := by
    funext ω
    simp only [Function.comp_apply]
    rw [pullCount_eq_pullCount' (O := noObs _) (R' := R)]
    rfl
  have hν : ν'.comap e (measurable_of_countable e) = ν := by
    ext a : 1
    rw [Kernel.comap_apply, hνν']
  have h_ker : (((ν'.comap e (measurable_of_countable e)).prodMkRight ℕ).prodMkLeft
      (Hist Unit α ℝ n)).comap MeasurableEquiv.prodAssoc.symm.symm
      MeasurableEquiv.prodAssoc.symm.symm.measurable = (ν.prodMkLeft _).prodMkRight ℕ := by
    rw [hν]
    ext p : 1
    rfl
  rw [h_eq, h_ker] at h
  exact (hasCondDistrib_prod_right_iff _ _ (measurable_uncurry_pullCount' n)).1 h

end Array

end Incognita.P000
