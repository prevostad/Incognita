/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:continuity`: Gaussian expected counts are `T^{3/2}/2`-Lipschitz in each coordinate

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:continuity`, Gaussian family] Fix a horizon `T`, a learner used with the
horizon `T` and an arm `k`. For the Gaussian family, `θ ↦ E_θ[N_k(T)]` is Lipschitz in each
coordinate, with the constant `T^{3/2} / 2`: changing the parameter of one arm `j` from `θ_j` to `x`
changes `E_θ[N_k(T)]` by at most `T^{3/2} / 2 · |θ_j - x|`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1`; the instance `θ` is
  `expFamilyBandit (gaussianReal 0 1) θ`, the laws `𝒩(θ_k, 1)`.
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons); the learner is an LML `Algorithm Unit α ℝ`.
* "Lipschitz in each coordinate" is the bound between `θ` and `Function.update θ j x`, for every
  `θ ∈ ℝ^K`, every arm `j` and every `x ∈ ℝ`; `T^{3/2}` is a real power. -/
theorem Incognita.Statements.P009.counts_lipschitz_gaussian :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ T : ℕ, ∀ alg : Learning.Algorithm Unit α ℝ, ∀ k : α,
      ∀ θ : α → ℝ, ∀ j : α, ∀ x : ℝ,
        |∫ ω, (Learning.pullCount Learning.IT.action k T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                θ))) -
          ∫ ω, (Learning.pullCount Learning.IT.action k T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                (Function.update θ j x))))| ≤
          (T : ℝ) ^ (3 / 2 : ℝ) / 2 * |θ j - x| := by
  sorry
