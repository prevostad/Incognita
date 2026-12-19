/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `prop:sc-empty`: no learner has `E[N_k(T)] ≤ C log T / Δ_k²` on all of `ℝ^K` (Gaussian)

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Proposition `prop:sc-empty`, first sentence] For the Gaussian family, `K ≥ 2`,
`C > 0` and `T₀ ≥ 2`, no horizon-dependent learner satisfies `E_θ[N_k(T)] ≤ C log T / Δ_k²` for
every `θ ∈ ℝ^K`, every sub-optimal arm `k` and every `T ≥ T₀`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1`; the instance `θ` is
  `expFamilyBandit (gaussianReal 0 1) θ`, the laws `𝒩(θ_k, 1)`.
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons); a horizon-dependent learner is `π : ℕ → Algorithm Unit α ℝ`.
* `Δ_k` is LML's `gap` of the instance at `k` (`θ⋆ - θ_k`), as in P007's class `𝒮_C`; "`k`
  sub-optimal" is `θ k < ⨆ j, θ j`. -/
theorem Incognita.Statements.P009.scClass_empty_gaussian :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ C : ℝ, 0 < C → ∀ T₀ : ℕ, 2 ≤ T₀ →
      ∀ π : ℕ → Learning.Algorithm Unit α ℝ,
        ¬ ∀ T : ℕ, T₀ ≤ T → ∀ θ : α → ℝ, ∀ k, θ k < (⨆ j, θ j) →
          ∫ ω, (Learning.pullCount Learning.IT.action k T ω : ℝ)
              ∂(Learning.trajMeasure (π T) (Learning.Environment.bandit
                (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                  θ))) ≤
            C * Real.log T / Bandits.gap (Incognita.StochasticBandits.expFamilyBandit
              (ProbabilityTheory.gaussianReal 0 1) θ) k ^ 2 := by
  sorry
