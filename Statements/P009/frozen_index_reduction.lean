/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses
public import LeanMachineLearning.Online.Bandit.RewardByCountMeasure

/-! # P009, `lem:reduction`: the reduction to two stacks for frozen indices

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:reduction`] Let `T ≥ K` and consider a learner that pulls every arm once
in the rounds `1, …, K`, then `A_{t+1} ∈ argmax_k I_k(N_k(t))` for `K ≤ t ≤ T - 1`, with any tie
rule, where the frozen index `I_k(n)` is a measurable function of `n` and of the first `n` samples
of the arm `k`. Let `⋆` be an optimal arm, `a ≠ ⋆` an arm, and, for `γ ∈ ℝ`,
`τ_a(γ) = min {n ≥ 1 : I_a(n) < γ}` (`min ∅ = ∞`), `G_a(γ) = #{n ≥ 1 : I_a(n) ≥ γ}` and
`M_⋆ = min_{1 ≤ k ≤ T} I_⋆(k)`. Then `N_a(T) ≤ min {T, τ_a(M_⋆)}` almost surely, `γ ↦ τ_a(γ)` is
non-increasing, and the families `(τ_a(γ))_γ` and `(G_a(γ))_γ` are independent of `M_⋆`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1, 2, 20 and 37):
* The instance is `expFamilyBandit 𝔪 θ` with `θ_k ∈ Θ`, and the run is LML's
  `IsAlgEnvSeq O A R alg (Environment.bandit …) P`, enlarged as in `rewardByCount_stack` of P007:
  the `i`-th sample of `k` is `X_{k,i} = rewardByCount A R k i` under `P.prod (streamMeasure …)`.
  `K` is `Fintype.card α`; the rounds are numbered from `0`, so that `A t` is the paper's `A_{t+1}`
  and `N_k(t)` is `pullCount A k t`.
* `I_k(n) = J k n (X_{k,1}, …, X_{k,n})` for measurable functions `J k n` on `Fin n → ℝ`; `J` is a
  parameter of the statement, so it may depend on `T`.
* The rule of the learner is a hypothesis on its run, almost surely: for `t < K` the arm `A t` has
  not been pulled before `t` (each arm is pulled once in the first `K` rounds), and for
  `K ≤ t < T` the index of `A t` is at least that of every arm.
* `τ_a` is valued in `ℕ∞` (an infimum in `ℕ∞`, `⊤` on the empty set) and `G_a` is the cardinal
  `Set.encard`. The pair of the two families, as functions of `γ`, is independent of `M_⋆`: this is
  what the paper's proof gives, and it contains the independence of each family. -/
theorem Incognita.Statements.P009.frozen_index_reduction (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {θ : α → ℝ}
    (hθ : ∀ k, θ k ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)]
    {T : ℕ} (hT : Fintype.card α ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {alg : Learning.Algorithm Unit α ℝ}
    {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
    (h : Learning.IsAlgEnvSeq O A R alg
      (Learning.Environment.bandit (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)) P)
    (J : α → (n : ℕ) → (Fin n → ℝ) → ℝ) (hJ : ∀ k n, Measurable (J k n))
    {s a : α} (hs : θ s = ⨆ k, θ k) (ha : a ≠ s) :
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
  sorry
