/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses
public import LeanMachineLearning.Online.Bandit.RewardByCountMeasure

/-! # P009, `lem:stack-U`: the stacks are independent of the randomization

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:stack-U`] Consider a run of a learner with randomization `U` and maps
`(f_t)` (Definition `def:model`: `A_t = f_t(U, H_{t-1})`, and the reward of the round `t` has,
given `(U, H_{t-1})`, the law `ν_{A_t}`) on an instance `θ`, enlarged by an independent array of
rewards, and let `X_{k,s}` be the reward of the `s`-th pull of `k` (or the entry of the array if
`k` is pulled fewer than `s` times). Then (i) the array `(X_{k,s})`, `s ≥ 1`, is independent of `U`
and has the law `⨂_{k,s} P_{θ_k}`; (ii) for every `t ≥ 0`, the arm `A_{t+1}` is a measurable
function of `U` and of the `X_{k,s}` with `s ≤ N_k(t)`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1, 2 and 33):
* The run is given with its randomization: a probability space `(Ω, P)`, a measurable `U : Ω → 𝒰`
  and measurable maps `f t` on `𝒰 × Hist Unit α ℝ t`, with `A t ω = f t (U ω, H)` at every `ω`,
  `H = history (noObs Ω) A R t ω` being the arms and the rewards of the rounds `0, …, t - 1` (rounds
  from `0`: the paper's `A_{t+1}` is `A t`; `noObs` is the trivial observation of a bandit). The
  conditional law of the reward is LML's `HasCondDistrib` with the kernel
  `(u, H) ↦ ν_{f_t(u, H)}`.
* `θ_k ∈ Θ` for every arm (an instance of a parameter set has its parameters in `Θ`); the instance
  is the Markov kernel `expFamilyBandit 𝔪 θ`.
* The enlarged run is `P.prod (streamMeasure ν)` and `X_{k,s}` is LML's `rewardByCount A R k s`, as
  in the statement `rewardByCount_stack` of P007; the indices `s ≥ 1` are written `s + 1`, `s : ℕ`.
* (ii): there is a measurable `g`, the same for all `ω`, that gives `A t` from `U` and from the
  array in which the entries with `s > N_k(t)` are replaced by `0`; the identity holds at every
  point of the enlarged space. -/
theorem Incognita.Statements.P009.stacks_indep_randomization (𝔪 : MeasureTheory.Measure ℝ)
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
  sorry
