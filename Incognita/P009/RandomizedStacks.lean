/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForLML.Probability.HasCondDistrib
public import Incognita.StochasticBandits.ExpFamilyClasses
public import LeanMachineLearning.Online.Bandit.RewardByCountMeasure

/-! # P009, `lem:stack-U` and `lem:stopping`: a learner with a randomization on the stacks

Proofs of the frozen statements `stacks_indep_randomization` [INC-P009, Lemma `lem:stack-U`] and
`counts_stopping_time` [INC-P009, Lemma `lem:stopping`], with exactly their types. The run is given
with its randomization `U`: `A t = f t (U, H)`, `H` the history of the rounds `< t`, and the
reward of the round `t` has, given `(U, H)`, the law `ν (A t)`.

* `exists_isAlgEnvSeq_of_randomized`: such a run is the run of an LML `Algorithm` (its policy is the
  conditional law of the action given the history), so that LML's law of the rewards by count
  applies.
* `indepFun_randomization_rewardByCount`: the stacks are independent of `U`. The paper conditions on
  `U = u`; here we condition on the events `{U ∈ B}` of positive probability
  (`HasCondDistrib.cond_preimage`): the run is then again a run with the randomization
  `U` on the same instance, so the stacks have the same law `⨂ ν_k`. No disintegration is needed.
* `hasLaw_rewardByCount_subtype`: the law of the stacks of the arms that satisfy a predicate.
* `exists_stack_run`: the deterministic run of the maps `f` on a point `(u, y)`, `u` a value of the
  randomization and `y` an array of rewards, measurable in `(u, y)`.
* `history_stack_run_eq`: it has the history of the original run as soon as `y` agrees with the
  stacks on the rewards already seen. Both claims (ii) of `lem:stack-U` and the stopping time
  property (Step 2 of the paper's proof of `lem:stopping`) follow.
-/

@[expose] public section

open MeasureTheory Learning Bandits

namespace Incognita.P009

section Randomized

open ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰]
  {P : Measure Ω} {U : Ω → 𝒰} {f : (t : ℕ) → 𝒰 × Hist Unit α ℝ t → α} {A : ℕ → Ω → α}
  {R : ℕ → Ω → ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]

/-- The actions of a run with a randomization are measurable. -/
lemma measurable_action_of_randomized (hU : Measurable U) (hf : ∀ t, Measurable (f t))
    (hR : ∀ t, Measurable (R t)) (hA : ∀ t ω, A t ω = f t (U ω, history (noObs Ω) A R t ω))
    (t : ℕ) : Measurable (A t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [show A t = fun ω ↦ f t (U ω, history (noObs Ω) A R t ω) from funext (hA t)]
    refine (hf t).comp (hU.prodMk (measurable_pi_iff.2 fun i ↦ ?_))
    exact measurable_const.prodMk ((ih i i.isLt).prodMk (hR i))

/-- [INC-P009, proof of Lemma `lem:stack-U`, Step 2] A run with a randomization is a run of an
algorithm: the policy is the conditional law of the action given the history. -/
lemma exists_isAlgEnvSeq_of_randomized [Countable α] [Nonempty α] [MeasurableSingletonClass α]
    [IsFiniteMeasure P] (hU : Measurable U) (hf : ∀ t, Measurable (f t))
    (hR : ∀ t, Measurable (R t)) (hA : ∀ t ω, A t ω = f t (U ω, history (noObs Ω) A R t ω))
    (hlaw : ∀ t, HasCondDistrib (R t) (fun ω ↦ (U ω, history (noObs Ω) A R t ω))
      (ν.comap (f t) (hf t)) P) :
    ∃ alg : Algorithm Unit α ℝ, IsAlgEnvSeq (noObs Ω) A R alg (Environment.bandit ν) P := by
  have hAm := measurable_action_of_randomized hU hf hR hA
  have hH : ∀ t, Measurable (history (noObs Ω) A R t) := measurable_history (by fun_prop) hAm hR
  refine ⟨⟨fun t ↦ condDistrib (A t) (fun ω ↦ (history (noObs Ω) A R t ω, noObs Ω t ω)) P⟩,
    fun n ↦ measurable_noObs n, hAm, hR, fun n ↦ hasCondDistrib_unit (hH n).aemeasurable _ _,
    fun n ↦ ?_, fun n ↦ ?_⟩
  · exact hasCondDistrib_of_condDistrib_ae_eq ((hH n).prodMk (measurable_noObs n)).aemeasurable
      (hAm n).aemeasurable Filter.EventuallyEq.rfl
  · have hg : Measurable fun p : 𝒰 × Hist Unit α ℝ n ↦ ((p.2, ()), f n p) :=
      (measurable_snd.prodMk measurable_const).prodMk (hf n)
    have h := HasCondDistrib.comp_right (κ := ν.prodMkLeft (Hist Unit α ℝ n × Unit)) (hf := hg)
      (Z := fun ω ↦ (U ω, history (noObs Ω) A R n ω)) (Y := R n) (P := P) (hlaw n)
    refine h.congr (Filter.EventuallyEq.of_eq ?_) Filter.EventuallyEq.rfl
    funext ω
    simp [hA n ω]

variable [DecidableEq α]

/-- [INC-P009, Lemma `lem:stack-U`(i), the independence] The stacks of a run with a randomization
`U` are independent of `U`: given `{U ∈ B}`, the run is a run on the same instance, whose stacks
have the law `⨂ ν_k`. -/
lemma indepFun_randomization_rewardByCount [Countable α] [Nonempty α] [MeasurableSingletonClass α]
    [IsProbabilityMeasure P] (hU : Measurable U) (hf : ∀ t, Measurable (f t))
    (hR : ∀ t, Measurable (R t)) (hA : ∀ t ω, A t ω = f t (U ω, history (noObs Ω) A R t ω))
    (hlaw : ∀ t, HasCondDistrib (R t) (fun ω ↦ (U ω, history (noObs Ω) A R t ω))
      (ν.comap (f t) (hf t)) P) :
    IndepFun (fun ω ↦ U ω.1) (fun ω (p : α × ℕ) ↦ rewardByCount A R p.1 (p.2 + 1) ω)
      (P.prod (streamMeasure ν)) := by
  obtain ⟨alg, h⟩ := exists_isAlgEnvSeq_of_randomized hU hf hR hA hlaw
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro B C hB hC
  have hBU : (fun ω : Ω × (ℕ → α → ℝ) ↦ U ω.1) ⁻¹' B = (U ⁻¹' B) ×ˢ Set.univ := by
    ext; simp
  have hlawC : ∀ {Q : Measure Ω} [IsProbabilityMeasure Q] {alg : Algorithm Unit α ℝ},
      IsAlgEnvSeq (noObs Ω) A R alg (Environment.bandit ν) Q → (Q.prod (streamMeasure ν))
        ((fun ω (p : α × ℕ) ↦ rewardByCount A R p.1 (p.2 + 1) ω) ⁻¹' C) =
          Measure.infinitePi (fun p : α × ℕ ↦ ν p.1) C := fun h ↦
    (hasLaw_rewardByCount_infinitePi h).measure_eq (p := fun q ↦ q ∈ C) hC
  rw [hlawC h]
  by_cases h0 : P (U ⁻¹' B) = 0
  · have : (P.prod (streamMeasure ν)) ((fun ω : Ω × (ℕ → α → ℝ) ↦ U ω.1) ⁻¹' B) = 0 := by
      rw [hBU, Measure.prod_prod, h0, zero_mul]
    rw [this, zero_mul]
    exact measure_mono_null Set.inter_subset_left this
  have : IsProbabilityMeasure (P[|U ⁻¹' B]) := cond_isProbabilityMeasure h0
  obtain ⟨alg', h'⟩ := exists_isAlgEnvSeq_of_randomized (P := P[|U ⁻¹' B]) hU hf hR hA fun t ↦
    (hlaw t).cond_preimage (s := Prod.fst ⁻¹' B) (measurable_fst hB)
  have hC' := hlawC h'
  have hBm : MeasurableSet ((fun ω : Ω × (ℕ → α → ℝ) ↦ U ω.1) ⁻¹' B) :=
    (hU.comp measurable_fst) hB
  rw [← cond_prod_univ, ← hBU, cond_apply hBm] at hC'
  have hne : (P.prod (streamMeasure ν)) ((fun ω : Ω × (ℕ → α → ℝ) ↦ U ω.1) ⁻¹' B) ≠ 0 := by
    rwa [hBU, Measure.prod_prod, measure_univ, mul_one]
  rw [← hC', ← mul_assoc, ENNReal.mul_inv_cancel hne (measure_ne_top _ _), one_mul]

/-- The stacks of the arms that satisfy `p` have the law `⨂ ν_k`. -/
lemma hasLaw_rewardByCount_subtype [Countable α] [MeasurableSingletonClass α]
    [IsProbabilityMeasure P] {alg : Algorithm Unit α ℝ}
    {O : ℕ → Ω → Unit} (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) (p : α → Prop) :
    HasLaw (fun ω (q : {j // p j} × ℕ) ↦ rewardByCount A R (q.1 : α) (q.2 + 1) ω)
      (Measure.infinitePi fun q : {j // p j} × ℕ ↦ ν q.1) (P.prod (streamMeasure ν)) := by
  have hi := (iIndepFun_rewardByCount_add_one h).precomp
    (g := fun q : {j // p j} × ℕ ↦ ((q.1 : α), q.2)) fun q q' hq ↦
      Prod.ext (Subtype.ext (Prod.mk.inj hq).1) (Prod.mk.inj hq).2
  exact hi.hasLaw_infinitePi (fun q ↦ hasLaw_rewardByCount_add_one h (q.1 : α) q.2)
    (measurable_pi_iff.2 fun q ↦ measurable_rewardByCount h.measurable_action
      h.measurable_feedback _ _).aemeasurable

end Randomized

/-! ### The run on given stacks -/

section StackRun

open ProbabilityTheory

variable {α : Type*} [DecidableEq α] [MeasurableSpace α] {𝒰 : Type*} [MeasurableSpace 𝒰]
  {f : (t : ℕ) → 𝒰 × Hist Unit α ℝ t → α}

/-- The deterministic run of the maps `f` for the value `u` of the randomization and the array `y`
of rewards (`y k s` is the reward of the pull of `k` that follows `s` earlier pulls of `k`), as a
measurable function of `(u, y)`. -/
lemma exists_stack_run [Countable α] [MeasurableSingletonClass α] (hf : ∀ t, Measurable (f t)) :
    ∃ (A' : ℕ → 𝒰 × (α → ℕ → ℝ) → α) (R' : ℕ → 𝒰 × (α → ℕ → ℝ) → ℝ),
      (∀ t, Measurable (A' t)) ∧ (∀ t, Measurable (R' t)) ∧
      (∀ t w, A' t w = f t (w.1, history (noObs _) A' R' t w)) ∧
      ∀ t w, R' t w = w.2 (A' t w) (pullCount A' (A' t w) t w) := by
  let act : (t : ℕ) → 𝒰 × (α → ℕ → ℝ) → Hist Unit α ℝ t → α := fun t w h ↦ f t (w.1, h)
  let rew : (t : ℕ) → 𝒰 × (α → ℕ → ℝ) → Hist Unit α ℝ t → ℝ :=
    fun t w h ↦ w.2 (act t w h) (pullCount' t h (act t w h))
  let H : (t : ℕ) → 𝒰 × (α → ℕ → ℝ) → Hist Unit α ℝ t := fun t ↦ Nat.rec
    (fun _ ↦ Fin.elim0) (fun t Ht w ↦ (MeasurableEquiv.finSuccProd (Round Unit α ℝ) t).symm
      (Ht w, ((), act t w (Ht w), rew t w (Ht w)))) t
  have hHs : ∀ t w, H (t + 1) w = (MeasurableEquiv.finSuccProd (Round Unit α ℝ) t).symm
      (H t w, ((), act t w (H t w), rew t w (H t w))) := fun _ _ ↦ rfl
  have hHm : ∀ t, Measurable (H t) := by
    intro t
    induction t with
    | zero => exact measurable_pi_iff.2 fun i ↦ i.elim0
    | succ t ih =>
      have ha : Measurable fun w ↦ act t w (H t w) := (hf t).comp (measurable_fst.prodMk ih)
      have hc : Measurable fun w ↦ pullCount' t (H t w) (act t w (H t w)) :=
        (measurable_uncurry_pullCount' t).comp (ih.prodMk ha)
      have hr : Measurable fun w ↦ rew t w (H t w) := by
        have hev : Measurable fun q : (α × ℕ) × (𝒰 × (α → ℕ → ℝ)) ↦ q.2.2 q.1.1 q.1.2 :=
          measurable_from_prod_countable_right fun p ↦
            (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp measurable_snd)
        exact hev.comp ((ha.prodMk hc).prodMk measurable_id)
      exact (MeasurableEquiv.measurable _).comp
        (ih.prodMk (measurable_const.prodMk (ha.prodMk hr)))
  let A' : ℕ → 𝒰 × (α → ℕ → ℝ) → α := fun t w ↦ act t w (H t w)
  let R' : ℕ → 𝒰 × (α → ℕ → ℝ) → ℝ := fun t w ↦ rew t w (H t w)
  have hist : ∀ t w, history (noObs _) A' R' t w = H t w := by
    intro t w
    induction t with
    | zero => exact funext fun i ↦ i.elim0
    | succ t ih =>
      rw [history_succ, hHs, Function.comp_apply, ih]
      rfl
  refine ⟨A', R', fun t ↦ (hf t).comp (measurable_fst.prodMk (hHm t)), fun t ↦ ?_,
    fun t w ↦ by rw [hist], fun t w ↦ ?_⟩
  · have h : R' t = fun w ↦ (H (t + 1) w (Fin.last t)).feedback := by
      funext w
      simp [hHs, R']
    rw [h]
    exact Round.measurable_feedback.comp ((measurable_pi_apply _).comp (hHm (t + 1)))
  · rw [pullCount_eq_pullCount' (O := noObs _) (R' := R'), hist]

variable {Ω : Type*} {U : Ω → 𝒰} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
  {A' : ℕ → 𝒰 × (α → ℕ → ℝ) → α} {R' : ℕ → 𝒰 × (α → ℕ → ℝ) → ℝ}

omit [MeasurableSpace α] [MeasurableSpace 𝒰] in
/-- [INC-P009, proof of Lemma `lem:stopping`, Step 2] The run of `f` on the array `y` has the
history of the original run at the round `t` when `y` agrees with the stacks on the rewards seen
before `t`. -/
lemma history_stack_run_eq (hA : ∀ t ω, A t ω = f t (U ω, history (noObs Ω) A R t ω))
    (hA' : ∀ t w, A' t w = f t (w.1, history (noObs _) A' R' t w))
    (hR' : ∀ t w, R' t w = w.2 (A' t w) (pullCount A' (A' t w) t w))
    (ω : Ω × (ℕ → α → ℝ)) {y : α → ℕ → ℝ} {t : ℕ}
    (hy : ∀ k, ∀ s < pullCount A k t ω.1, y k s = rewardByCount A R k (s + 1) ω) :
    history (noObs _) A' R' t (U ω.1, y) = history (noObs Ω) A R t ω.1 := by
  induction t with
  | zero => exact funext fun i ↦ i.elim0
  | succ t ih =>
    have ih := ih fun k s hs ↦ hy k s (hs.trans_le (pullCount_mono k t.le_succ ω.1))
    have hact : A' t (U ω.1, y) = A t ω.1 := by rw [hA', hA, ih]
    have hrew : R' t (U ω.1, y) = R t ω.1 := by
      rw [hR', hact, pullCount_eq_pullCount' (O := noObs _) (R' := R'), ih,
        ← pullCount_eq_pullCount',
        ← rewardByCount_pullCount_add_one_eq_reward (A := A) (R' := R) t ω]
      exact hy _ _ (by rw [pullCount_action_eq_pullCount_add_one]; exact Nat.lt_succ_self _)
    funext i
    refine Fin.lastCases ?_ (fun i ↦ congrFun ih i) i
    simp only [history_apply, Fin.val_last, hact, hrew, noObs_apply]

end StackRun

/-! ### The frozen statements -/

open ProbabilityTheory (HasLaw hasLaw_map hasLaw_fst_prod)

/-- [INC-P009, Lemma `lem:stack-U`] For a run of a learner with randomization `U` and maps `f`,
enlarged by an independent array of rewards: (i) the stacks `(X_{k,s})_{s ≥ 1}` are independent of
`U` and have the law `⨂_{k,s} P_{θ_k}`; (ii) for every `t`, the arm of the round `t` is a measurable
function of `U` and of the `X_{k,s}` with `s ≤ N_k(t)`. The non-degeneracy of `𝔪` and `θ_k ∈ Θ` are
not used. -/
@[nolint unusedArguments]
theorem stacks_indep_randomization (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (_h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {α : Type*} [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {θ : α → ℝ}
    (_hθ : ∀ k, θ k ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)]
    {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {U : Ω → 𝒰} (hU : Measurable U)
    {f : (t : ℕ) → 𝒰 × Learning.Hist Unit α ℝ t → α} (hf : ∀ t, Measurable (f t))
    {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} (hR : ∀ t, Measurable (R t))
    (hA : ∀ t ω, A t ω = f t (U ω, Learning.history (Learning.noObs Ω) A R t ω))
    (hlaw : ∀ t, ProbabilityTheory.HasCondDistrib (R t)
      (fun ω ↦ (U ω, Learning.history (Learning.noObs Ω) A R t ω))
      ((Incognita.StochasticBandits.expFamilyBandit 𝔪 θ).comap (f t) (hf t)) P) :
    let ℙ := P.prod (Bandits.streamMeasure (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))
    ProbabilityTheory.IndepFun (fun ω ↦ U ω.1)
        (fun ω (p : α × ℕ) ↦ Learning.rewardByCount A R p.1 (p.2 + 1) ω) ℙ ∧
      ProbabilityTheory.HasLaw (fun ω (p : α × ℕ) ↦ Learning.rewardByCount A R p.1 (p.2 + 1) ω)
        (MeasureTheory.Measure.infinitePi fun p : α × ℕ ↦ 𝔪.expFamily id (θ p.1)) ℙ ∧
      ∀ t : ℕ, ∃ g : 𝒰 × (α → ℕ → ℝ) → α, Measurable g ∧ ∀ ω : Ω × (ℕ → α → ℝ),
        A t ω.1 = g (U ω.1, fun k s ↦
          if s < Learning.pullCount A k t ω.1 then Learning.rewardByCount A R k (s + 1) ω
          else 0) := by
  intro ℙ
  have : Countable α := Finite.to_countable
  obtain ⟨alg, h⟩ := exists_isAlgEnvSeq_of_randomized hU hf hR hA hlaw
  refine ⟨indepFun_randomization_rewardByCount hU hf hR hA hlaw, ?_, fun t ↦ ?_⟩
  · simpa only [StochasticBandits.expFamilyBandit_apply] using hasLaw_rewardByCount_infinitePi h
  · obtain ⟨A', R', hA'm, -, hA', hR'⟩ := exists_stack_run hf
    refine ⟨A' t, hA'm t, fun ω ↦ ?_⟩
    rw [hA', history_stack_run_eq hA hA' hR' ω fun k s hs ↦ ite_eq_left hs, hA]

/-- [INC-P009, Lemma `lem:stopping`] For a run of a learner with randomization `U`, an arm `k` and a
horizon `T`, `N_k(T)` is a stopping time of the filtration
`σ(U, (X_{k',i})_{k' ≠ k, i ≥ 1}, X_{k,1}, …, X_{k,n})`, bounded by `T`, and the law of
`(U, (X_{k',i})_{k' ≠ k})` is `(law of U) ⊗ ⨂_{k' ≠ k, i} P_{θ_{k'}}`, which does not involve `θ_k`.
The non-degeneracy of `𝔪` and `θ_k ∈ Θ` are not used. -/
@[nolint unusedArguments]
theorem counts_stopping_time (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (_h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {α : Type*} [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {θ : α → ℝ}
    (_hθ : ∀ k, θ k ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)]
    {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {U : Ω → 𝒰} (hU : Measurable U)
    {f : (t : ℕ) → 𝒰 × Learning.Hist Unit α ℝ t → α} (hf : ∀ t, Measurable (f t))
    {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} (hR : ∀ t, Measurable (R t))
    (hA : ∀ t ω, A t ω = f t (U ω, Learning.history (Learning.noObs Ω) A R t ω))
    (hlaw : ∀ t, ProbabilityTheory.HasCondDistrib (R t)
      (fun ω ↦ (U ω, Learning.history (Learning.noObs Ω) A R t ω))
      ((Incognita.StochasticBandits.expFamilyBandit 𝔪 θ).comap (f t) (hf t)) P)
    (k : α) (T : ℕ) :
    let X : α → ℕ → Ω × (ℕ → α → ℝ) → ℝ := fun j s ↦ Learning.rewardByCount A R j (s + 1)
    (∀ n : ℕ, @MeasurableSet (Ω × (ℕ → α → ℝ))
        (MeasurableSpace.comap (fun ω ↦ (U ω.1, (fun p : {j // j ≠ k} × ℕ ↦ X p.1 p.2 ω),
          fun i : Fin n ↦ X k i ω)) inferInstance)
        {ω | Learning.pullCount A k T ω.1 ≤ n}) ∧
      (∀ ω : Ω, Learning.pullCount A k T ω ≤ T) ∧
      ProbabilityTheory.HasLaw (fun ω ↦ (U ω.1, fun p : {j // j ≠ k} × ℕ ↦ X p.1 p.2 ω))
        ((P.map U).prod (MeasureTheory.Measure.infinitePi
          fun p : {j // j ≠ k} × ℕ ↦ 𝔪.expFamily id (θ p.1)))
        (P.prod (Bandits.streamMeasure (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) := by
  intro X
  have : Countable α := Finite.to_countable
  obtain ⟨alg, h⟩ := exists_isAlgEnvSeq_of_randomized hU hf hR hA hlaw
  refine ⟨fun n ↦ ?_, fun ω ↦ pullCount_le k T ω, ?_⟩
  · obtain ⟨A', R', hA'm, -, hA', hR'⟩ := exists_stack_run hf
    -- the array read from `U`, the other stacks and the first `n` samples of `k`
    let y : 𝒰 × (({j // j ≠ k} × ℕ → ℝ) × (Fin n → ℝ)) → α → ℕ → ℝ := fun q j s ↦
      if hj : j = k then (if hs : s < n then q.2.2 ⟨s, hs⟩ else 0) else q.2.1 (⟨j, hj⟩, s)
    have hy : Measurable y := by
      refine measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun s ↦ ?_
      by_cases hj : j = k
      · by_cases hs : s < n
        · simp only [y, hj, hs, dite_true]; fun_prop
        · simp only [y, hj, hs, dite_true, dite_false]; fun_prop
      · simp only [y, hj, dite_false]; fun_prop
    refine ⟨{q | pullCount A' k T (q.1, y q) ≤ n},
      ((measurable_pullCount hA'm k T).comp (measurable_fst.prodMk hy)) measurableSet_Iic, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    set q : 𝒰 × (({j // j ≠ k} × ℕ → ℝ) × (Fin n → ℝ)) :=
      (U ω.1, (fun p ↦ X p.1 p.2 ω), fun i ↦ X k i ω) with hq
    -- the two runs agree while `k` has at most `n` pulls
    have key : ∀ t, pullCount A k t ω.1 ≤ n →
        history (noObs _) A' R' t (U ω.1, y q) = history (noObs Ω) A R t ω.1 := by
      refine fun t ht ↦ history_stack_run_eq hA hA' hR' ω fun j s hs ↦ ?_
      by_cases hj : j = k
      · subst hj
        simp [y, hs.trans_le ht, hq, X]
      · simp [y, hj, hq, X]
    have hcount : ∀ t, pullCount A k t ω.1 ≤ n →
        pullCount A' k t (U ω.1, y q) = pullCount A k t ω.1 := by
      intro t ht
      rw [pullCount_eq_pullCount' (O := noObs _) (R' := R'), key t ht, ← pullCount_eq_pullCount']
    refine ⟨fun hT ↦ ?_, fun hT ↦ (hcount T hT).trans_le hT⟩
    have hle : ∀ t ≤ T, pullCount A k t ω.1 ≤ n := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro htT
        have ht := ih (by omega)
        have hact : A' t (U ω.1, y q) = A t ω.1 := by rw [hA', hA, key t ht]
        have h1 := pullCount_mono (A := A') k htT (U ω.1, y q)
        rw [pullCount_add_one, hact, hcount t ht, ← pullCount_add_one] at h1
        exact h1.trans hT
    exact hle T le_rfl
  · have hl : HasLaw (fun ω (p : {j // j ≠ k} × ℕ) ↦ X p.1 p.2 ω)
        (Measure.infinitePi fun p : {j // j ≠ k} × ℕ ↦ 𝔪.expFamily id (θ p.1))
        (P.prod (streamMeasure (StochasticBandits.expFamilyBandit 𝔪 θ))) := by
      simpa only [StochasticBandits.expFamilyBandit_apply] using
        hasLaw_rewardByCount_subtype h (· ≠ k)
    have hUl : HasLaw (fun ω : Ω × (ℕ → α → ℝ) ↦ U ω.1) (P.map U)
        (P.prod (streamMeasure (StochasticBandits.expFamilyBandit 𝔪 θ))) :=
      (hasLaw_map hU.aemeasurable).comp (hasLaw_fst_prod _ _)
    have hind := (indepFun_randomization_rewardByCount hU hf hR hA hlaw).comp
      (φ := id) (ψ := fun (x : α × ℕ → ℝ) (p : {j // j ≠ k} × ℕ) ↦ x (p.1, p.2))
      measurable_id (by fun_prop)
    exact hind.hasLaw_prod hUl hl

end Incognita.P009
