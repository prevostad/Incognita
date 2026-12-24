/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses
public import LeanMachineLearning.Online.Bandit.RewardByCountMeasure

/-! # P009, `lem:stopping`: counts are randomized stopping times

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:stopping`] Fix a learner with randomization `U`, an arm `k`, a horizon
`T` and the parameters of the arms other than `k`, and let
`𝓕_n = σ(U, (X_{k',i})_{k' ≠ k, i ≥ 1}, X_{k,1}, …, X_{k,n})`, the `X_{k,s}` being the stacks of
rewards of Lemma `lem:stack-U`. Then `N_k(T)` is a stopping time of `(𝓕_n)_{n ≥ 0}`, bounded by `T`,
and the law of `(U, (X_{k',i})_{k' ≠ k})` does not depend on the parameter of the arm `k`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1, 2, 33 and 34):
* The run with its randomization `U` and its maps `f`, the enlarged run `P.prod (streamMeasure ν)`
  and the stacks `X_{k,s} = rewardByCount A R k s`, `s ≥ 1` (written `s + 1`), are those of
  `stacks_indep_randomization`.
* "Stopping time of `(𝓕_n)`" is Mathlib's `IsStoppingTime`, unfolded: each event `{N_k(T) ≤ n}` is
  measurable for the σ-algebra induced by `(U, (X_{k',i})_{k' ≠ k}, X_{k,1}, …, X_{k,n})`. The
  events are those of the enlarged space, not up to null sets.
* "The law does not depend on `θ_k`": the law is given explicitly, `(law of U) ⊗ ⨂_{k' ≠ k, i}
  P_{θ_{k'}}`, an expression in which `θ_k` does not occur (the law of `U` belongs to the learner).
-/
theorem Incognita.Statements.P009.counts_stopping_time (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {α : Type*} [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {θ : α → ℝ}
    (hθ : ∀ k, θ k ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪))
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
  sorry
