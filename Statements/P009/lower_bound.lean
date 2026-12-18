/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:main`(i), lower bound with a known horizon

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:main`(i), lower bound] Let `𝒜` be a parameter set of the family of
`𝔪`. There is a constant `C₁`, depending only on `ψ` and `𝒜`, such that for every `K ≥ 2` there is
a threshold above which, at every horizon `T`, every learner using the horizon `T` has, for every
`ε > 0`, an instance `θ ∈ 𝒜^K` and a sub-optimal arm `a` with
`E_θ[N_a(T)] ≥ (log T - (3/2) log log T - log log log T - C₁ - ε) / 𝒦_inf + 1`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4):
* `𝔪` is σ-finite, non-zero and not supported on a single point (`∀ c, ¬ id =ᵐ[𝔪] fun _ ↦ c`); the
  law of parameter `θ` is `𝔪.expFamily id θ`, `ψ = cgf id 𝔪`; "`𝒜` is a parameter set" is
  `IsParameterSet 𝔪 𝒜` (a compact interval of `Θ` with non-empty interior, or `ℝ` for `𝒩(0, 1)`).
* The `K ≥ 2` arms are a type `α` (`[Fintype α] [Nontrivial α]`, decidable and measurable
  singletons); `C₁` comes before `α`, the threshold `T₀` after it.
* A learner using the horizon `T` is an LML `Algorithm Unit α ℝ` (P007's `def:learner`).
* `E_θ[N_a(T)]` is the integral of LML's `pullCount IT.action a T` (rounds `0, …, T - 1`, the
  paper's `1, …, T`) under `trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))`; the
  instance is Markov for `θ ∈ 𝒜^K`, so the bound is stated under `∀ [IsMarkovKernel …]` with no
  loss; "`a` sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf 𝔪 θ a).toReal`. -/
theorem Incognita.Statements.P009.lower_bound (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A) :
    ∃ C₁ : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ alg : Learning.Algorithm Unit α ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ θ : α → ℝ, (∀ k, θ k ∈ A) ∧ ∃ a, θ a < (⨆ k, θ k) ∧
      ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
        (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) - C₁ - ε) /
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal + 1 ≤
          ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) := by
  sorry
