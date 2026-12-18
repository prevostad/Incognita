/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses

/-! # P009, `thm:main`(iv): lower bound for anytime learners at the third order (Gaussian family)

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:main`(iv)] For the Gaussian family with the parameter set `ℝ` and every
`K ≥ 2`, there is a threshold above which, at every `T`, every anytime learner has, for every
`ε > 0`, a round `t ∈ [√T, T]`, an instance `θ ∈ ℝ^K` and a sub-optimal arm `a` with
`E_θ[N_a(t)] ≥ (log t - (1/2) log log t - log log log T - 32 - ε) / 𝒦_inf + 1`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1` (`𝒩(0, 1)`, `ψ(θ) = θ² / 2`); its instance
  `θ` is `expFamilyBandit (gaussianReal 0 1) θ`, the laws `𝒩(θ_k, 1)`.
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons); the threshold `T₀` depends on `α` only.
* An anytime learner is one LML `Algorithm Unit α ℝ` (P007's `def:learner`); the round `t` is a
  natural number with `√T ≤ t ≤ T`; the third-order term is `log log log T`, at `T`, as in the
  paper.
* `E_θ[N_a(t)]` is the integral of LML's `pullCount IT.action a t` (rounds `0, …, t - 1`, the
  paper's `1, …, t`) under `trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))`; "`a`
  sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf 𝔪 θ a).toReal` (`= Δ_a² / 2`). -/
theorem Incognita.Statements.P009.lower_bound_anytime_third {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ t : ℕ, √(T : ℝ) ≤ t ∧ t ≤ T ∧ ∃ θ : α → ℝ, ∃ a, θ a < (⨆ k, θ k) ∧
        (Real.log t - 1 / 2 * Real.log (Real.log t) - Real.log (Real.log (Real.log T)) - 32 - ε) /
            (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
              a).toReal + 1 ≤
          ∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                θ))) := by
  sorry
