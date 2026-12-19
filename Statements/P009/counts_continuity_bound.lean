/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:continuity`: the expected counts at a fixed horizon move by at most `T √(T KL / 2)`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:continuity`, the bound] Fix a horizon `T`, a learner used with the
horizon `T` and an arm `k`. For all `θ, θ' ∈ Θ^K`,
`|E_θ[N_k(T)] - E_{θ'}[N_k(T)]| ≤ T (T/2 ∑_{j ≤ K} I(θ_j, θ'_j))^{1/2}`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4):
* `𝔪` is σ-finite, non-zero and not supported on a single point (`∀ c, ¬ id =ᵐ[𝔪] fun _ ↦ c`); the
  law of parameter `θ` is `𝔪.expFamily id θ`, `Θ = interior (integrableExpSet id 𝔪)`, and
  `I(θ, λ) = KL(P_θ, P_λ)` is Mathlib's `klDiv` (in `ℝ≥0∞`, finite on `Θ`), taken in `ℝ` by
  `ENNReal.toReal`.
* The `K ≥ 2` arms are a type `α` (`[Fintype α] [Nontrivial α]`, decidable and measurable
  singletons); the learner is an LML `Algorithm Unit α ℝ`.
* `E_θ[N_k(T)]` is the integral of LML's `pullCount IT.action k T` (rounds `0, …, T - 1`) under
  `trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))`; both instances are Markov for
  parameters in `Θ`, so the bound is stated under `∀ [IsMarkovKernel …]` with no loss. -/
theorem Incognita.Statements.P009.counts_continuity_bound (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) :
    ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ T : ℕ, ∀ alg : Learning.Algorithm Unit α ℝ, ∀ k : α,
      ∀ θ θ' : α → ℝ, (∀ j, θ j ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪)) →
      (∀ j, θ' j ∈ interior (ProbabilityTheory.integrableExpSet id 𝔪)) →
      ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)]
        [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ')],
        |∫ ω, (Learning.pullCount Learning.IT.action k T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) -
          ∫ ω, (Learning.pullCount Learning.IT.action k T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ')))| ≤
          T * √(T / 2 * ∑ j, (InformationTheory.klDiv (𝔪.expFamily id (θ j))
            (𝔪.expFamily id (θ' j))).toReal) := by
  sorry
