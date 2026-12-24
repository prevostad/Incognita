/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P007.UCB
public import Incognita.StochasticBandits.ExpFamilyClasses
public import LMLExplore.SequentialLearning.FiniteActions
public import LeanMachineLearning.Online.Bandit.RewardByCountMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Topology.Instances.ENat

/-! # P009, `lem:reduction`: the reduction to two stacks for frozen indices

Proof of the frozen statement `frozen_index_reduction` [INC-P009, Lemma `lem:reduction`], with
exactly its type, by the paper's proof.

* `pullCount_le_of_frozenIndex_lt` is Step 1 along one run: a pull of `a` at the count `n ≥ 1` is
  not a forced one, so the index of `a` at `n` is at least the index of the optimal arm at a count
  between `1` and `T`, hence at least `M_⋆`.
* `measurable_passage_returns`: the passage time `τ_a` and the number of returns `G_a`, as
  functions of the level, are measurable functions of the sequence of the indices of `a`; with the
  independence of the stacks of two arms, this is Step 3.
-/

@[expose] public section

open MeasureTheory Learning Bandits

namespace Incognita.P009

/-- [INC-P009, proof of Lemma `lem:reduction`, Step 1] Along a run that pulls every arm once in the
first `K` rounds, then an arm of largest frozen index `I k (N_k(t))`, an arm `a` whose index at the
count `n ≥ 1` is below `min_{1 ≤ i ≤ T} I s i` has at most `n` pulls before `T`. -/
lemma pullCount_le_of_frozenIndex_lt {α Ω : Type*} [Fintype α] [DecidableEq α] {A : ℕ → Ω → α}
    {ω : Ω} {T : ℕ} {I : α → ℕ → ℝ}
    (h₀ : ∀ t < Fintype.card α, pullCount A (A t ω) t ω = 0)
    (hI : ∀ t, Fintype.card α ≤ t → t < T → ∀ k,
      I k (pullCount A k t ω) ≤ I (A t ω) (pullCount A (A t ω) t ω))
    {s a : α} {n : ℕ} (hn : 1 ≤ n) (hlt : I a n < ⨅ i : Fin T, I s (i + 1)) :
    pullCount A a T ω ≤ n := by
  by_contra! hT
  obtain ⟨t, htT, hAt, hNt⟩ := Incognita.P007.exists_action_eq_and_pullCount_eq hT
  have htK : Fintype.card α ≤ t := by
    by_contra! h
    have := h₀ t h
    rw [hAt, hNt] at this
    omega
  have hs : 1 ≤ pullCount A s t ω :=
    (LMLExplore.pullCount_card_eq_one_of_forall_pullCount_action_eq_zero h₀ s).symm.trans_le
      (pullCount_mono s htK ω)
  have hsT : pullCount A s t ω - 1 < T := by
    have := pullCount_le (A := A) s t ω
    omega
  have h1 := hI t htK htT s
  rw [hAt, hNt] at h1
  have h2 : ⨅ i : Fin T, I s (i + 1) ≤ I s (pullCount A s t ω) := by
    have := ciInf_le (f := fun i : Fin T ↦ I s (i + 1)) (Set.finite_range _).bddBelow
      ⟨pullCount A s t ω - 1, hsT⟩
    simpa only [Nat.sub_add_cancel hs] using this
  exact absurd (h2.trans h1) (not_le.2 hlt)

/-- [INC-P009, proof of Lemma `lem:reduction`, Step 3] The passage time
`γ ↦ min {n ≥ 1 : x_n < γ}` and the number of returns `γ ↦ #{n ≥ 1 : x_n ≥ γ}` are measurable
functions of the sequence `x`. -/
lemma measurable_passage_returns :
    Measurable fun x : ℕ → ℝ ↦
      ((fun γ : ℝ ↦ sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | 1 ≤ n ∧ x n < γ})),
        fun γ : ℝ ↦ {n : ℕ | 1 ≤ n ∧ γ ≤ x n}.encard) := by
  have : BorelSpace ℕ∞ := ⟨borel_eq_top_of_countable.symm⟩
  refine (measurable_pi_iff.2 fun γ ↦ ?_).prodMk (measurable_pi_iff.2 fun γ ↦ ?_)
  · simp only [sInf_image]
    refine Measurable.iInf fun n ↦ ?_
    have : (fun x : ℕ → ℝ ↦ ⨅ (_ : n ∈ {n : ℕ | 1 ≤ n ∧ x n < γ}), (n : ℕ∞)) =
        fun x ↦ if 1 ≤ n ∧ x n < γ then (n : ℕ∞) else ⊤ := by
      funext x
      by_cases h : 1 ≤ n ∧ x n < γ <;> simp [h]
    rw [this]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter (measurableSet_lt (measurable_pi_apply n) measurable_const)
  · refine measurable_encard.comp (measurable_set_iff.2 fun n ↦ ?_)
    exact measurableSet_setOfPred.1 ((MeasurableSet.const _).inter
      (measurableSet_le measurable_const (measurable_pi_apply n)))

/-- [INC-P009, Lemma `lem:reduction`] For a learner that pulls every arm once in the first `K`
rounds, then an arm of largest frozen index `I_k(N_k(t))`, `I_k(n)` being a measurable function of
the first `n` samples of `k`: with `τ_a(γ) = min {n ≥ 1 : I_a(n) < γ}`,
`G_a(γ) = #{n ≥ 1 : I_a(n) ≥ γ}` and `M_⋆ = min_{1 ≤ n ≤ T} I_⋆(n)`, `N_a(T) ≤ min {T, τ_a(M_⋆)}`
almost surely, `τ_a` is non-increasing, and `(τ_a, G_a)` is independent of `M_⋆`. Not used: the
non-degeneracy of `𝔪`, `θ_k ∈ Θ`, `T ≥ K` and the optimality of the arm `⋆`. -/
@[nolint unusedArguments]
theorem frozen_index_reduction (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (_h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {θ : α → ℝ}
    (_hθ : ∀ k, θ k ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)]
    {T : ℕ} (_hT : Fintype.card α ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {alg : Learning.Algorithm Unit α ℝ}
    {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
    (h : Learning.IsAlgEnvSeq O A R alg
      (Learning.Environment.bandit (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)) P)
    (J : α → (n : ℕ) → (Fin n → ℝ) → ℝ) (hJ : ∀ k n, Measurable (J k n))
    {s a : α} (_hs : θ s = ⨆ k, θ k) (ha : a ≠ s) :
    let ℙ := P.prod (Bandits.streamMeasure (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))
    let I : α → ℕ → Ω × (ℕ → α → ℝ) → ℝ :=
      fun k n ω ↦ J k n fun i ↦ Learning.rewardByCount A R k (i + 1) ω
    let τ : ℝ → Ω × (ℕ → α → ℝ) → ℕ∞ := fun γ ω ↦
      sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | 1 ≤ n ∧ I a n ω < γ})
    let G : ℝ → Ω × (ℕ → α → ℝ) → ℕ∞ := fun γ ω ↦ {n : ℕ | 1 ≤ n ∧ γ ≤ I a n ω}.encard
    let M : Ω × (ℕ → α → ℝ) → ℝ := fun ω ↦ ⨅ i : Fin T, I s (i + 1) ω
    (∀ᵐ ω ∂ℙ, ∀ t < Fintype.card α, Learning.pullCount A (A t ω.1) t ω.1 = 0) →
      (∀ᵐ ω ∂ℙ, ∀ t, Fintype.card α ≤ t → t < T → ∀ k,
        I k (Learning.pullCount A k t ω.1) ω ≤
          I (A t ω.1) (Learning.pullCount A (A t ω.1) t ω.1) ω) →
      (∀ᵐ ω ∂ℙ, (Learning.pullCount A a T ω.1 : ℕ∞) ≤ min (T : ℕ∞) (τ (M ω) ω)) ∧
        (∀ ω, Antitone fun γ ↦ τ γ ω) ∧
        ProbabilityTheory.IndepFun (fun ω ↦ (fun γ ↦ τ γ ω, fun γ ↦ G γ ω)) M ℙ := by
  intro ℙ I τ G M h₀ hI
  refine ⟨?_, fun ω γ γ' hγ ↦ ?_, ?_⟩
  · filter_upwards [h₀, hI] with ω h₀ hI
    refine le_min (by exact_mod_cast pullCount_le a T ω.1) (le_sInf ?_)
    rintro _ ⟨n, ⟨hn, hlt⟩, rfl⟩
    exact Nat.cast_le.2 (pullCount_le_of_frozenIndex_lt (I := fun k n ↦ I k n ω) h₀ hI hn hlt)
  · exact sInf_le_sInf (Set.image_mono fun n hn ↦ ⟨hn.1, hn.2.trans_le hγ⟩)
  · have hdisj : Disjoint {p : α × ℕ | p.1 = a} {p : α × ℕ | p.1 = s} :=
      Set.disjoint_left.2 fun p hp hp' ↦ ha (hp.symm.trans hp')
    have hind := (iIndepFun_rewardByCount_add_one h).indepFun_set _ _ hdisj fun p ↦
      measurable_rewardByCount h.measurable_action h.measurable_feedback p.1 (p.2 + 1)
    -- the indices of `k`, as functions of its stack
    have hidx : ∀ k, Measurable fun (y : {p : α × ℕ | p.1 = k} → ℝ) (n : ℕ) ↦
        J k n fun i ↦ y ⟨(k, i), rfl⟩ := fun k ↦
      measurable_pi_iff.2 fun n ↦ (hJ k n).comp (by fun_prop)
    have hinf : Measurable fun x : ℕ → ℝ ↦ ⨅ i : Fin T, x (i + 1) :=
      Measurable.iInf fun i ↦ measurable_pi_apply _
    exact hind.comp (measurable_passage_returns.comp (hidx a)) (hinf.comp (hidx s))

end Incognita.P009
