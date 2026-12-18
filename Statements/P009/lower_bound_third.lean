/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses

/-! # P009, `thm:main`(ii), lower bound at the third order (Gaussian family)

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:main`(ii), lower bound] For the Gaussian family with the parameter set
`ℝ` and every `K ≥ 2`, there is a threshold above which, at every horizon `T`, every learner using
the horizon `T` has, for every `ε > 0`, an instance `θ ∈ ℝ^K` and a sub-optimal arm `a` with
`E_θ[N_a(T)] ≥ (log T - (3/2) log log T - log log log T - 31 - ε) / 𝒦_inf + 1`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1` (`𝒩(0, 1)`, `ψ(θ) = θ² / 2`); its instance
  `θ` is `expFamilyBandit (gaussianReal 0 1) θ`, the laws `𝒩(θ_k, 1)`.
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons); the threshold `T₀` depends on `α` only.
* A learner using the horizon `T` is an LML `Algorithm Unit α ℝ` (P007's `def:learner`).
* `E_θ[N_a(T)]` is the integral of LML's `pullCount IT.action a T` (rounds `0, …, T - 1`, the
  paper's `1, …, T`) under `trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))`; "`a`
  sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf 𝔪 θ a).toReal` (`= Δ_a² / 2`). -/
theorem Incognita.Statements.P009.lower_bound_third {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ θ : α → ℝ, ∃ a, θ a < (⨆ k, θ k) ∧
        (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) - 31 - ε) /
            (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
              a).toReal + 1 ≤
          ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                θ))) := by
  sorry
