/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses

/-! # P009, `thm:main`(iii), lower bound for anytime learners

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:main`(iii), lower bound] Let `𝒜` be a parameter set of the family of
`𝔪`. For every `c < -1/2`, every `C ∈ ℝ` and every `K ≥ 2` there is a threshold, depending only on
`(c, C, K, ψ, 𝒜)`, above which, at every `T`, every anytime learner has a round `t ∈ [√T, T]`, an
instance `θ ∈ 𝒜^K` and a sub-optimal arm `a` with
`E_θ[N_a(t)] > (log t + c log log t + C) / 𝒦_inf + 1`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4):
* `𝔪` is σ-finite, non-zero and not supported on a single point (`∀ c, ¬ id =ᵐ[𝔪] fun _ ↦ c`); the
  law of parameter `θ` is `𝔪.expFamily id θ`, `ψ = cgf id 𝔪`; "`𝒜` is a parameter set" is
  `IsParameterSet 𝔪 𝒜`.
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons).
* An anytime learner is one LML `Algorithm Unit α ℝ` (P007's `def:learner`); the round `t` is a
  natural number with `√T ≤ t ≤ T`.
* `E_θ[N_a(t)]` is the integral of LML's `pullCount IT.action a t` (rounds `0, …, t - 1`, the
  paper's `1, …, t`) under `trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))`; the
  instance is Markov for `θ ∈ 𝒜^K`, so the bound is stated under `∀ [IsMarkovKernel …]` with no
  loss; "`a` sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf 𝔪 θ a).toReal`. -/
theorem Incognita.Statements.P009.lower_bound_anytime {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (𝔪 : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A)
    {c : ℝ} (hc : c < -1 / 2) (C : ℝ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ,
      ∃ t : ℕ, √(T : ℝ) ≤ t ∧ t ≤ T ∧ ∃ θ : α → ℝ, (∀ k, θ k ∈ A) ∧ ∃ a, θ a < (⨆ k, θ k) ∧
      ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
        (Real.log t + c * Real.log (Real.log t) + C) /
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal + 1 <
          ∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) := by
  sorry
