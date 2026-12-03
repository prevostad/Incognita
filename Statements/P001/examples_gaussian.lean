/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `cor:examples`: Gaussian rewards

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Corollary `cor:examples`, Gaussian rewards]
For every `K ≥ 2`, `a < b` and `σ̄ > 0`, `lim_T R⋆_K(T) / √T = σ̄ V_K` for the Gaussian
rewards `𝒩(μ, σ²)` with `μ ∈ [a, b]` and `σ ≤ σ̄`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, any enumeration),
  `[DecidableEq α]` (for the limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]`
  (every family of laws is an instance `Kernel α ℝ`; the roadmap's Lean convention).
* `R⋆_K(T)` is `minimaxRegret (productClass fun _ ↦ 𝒞) T` (Definition `def:regret`), in
  `[0, ∞]`: LML learners `Algorithm Unit α ℝ` (a horizon-dependent policy is evaluated at `T` by
  `π_T` alone), rounds `0, …, T - 1` (the paper's `1, …, T`).
* `V_K` is `LimitGame.value α` (Definition `def:risk`), in `[0, ∞]`.
* The limit `L` of `R⋆_K(T) / √T` in `[0, ∞]` is in eventual form (Section `sec:setting`):
  `c √T ≤ R⋆_K(T)` eventually for every `c < L`, and `R⋆_K(T) ≤ c √T` eventually for every
  `c > L`.
* The Gaussian laws `𝒩(μ, σ²)` with `μ ∈ [a, b]` and `σ ≤ σ̄` are `gaussianReal μ v` with
  `v : ℝ≥0`, `v ≤ σ̄²` (`v = σ²`, `σ ≥ 0`; `v = 0` is the Dirac mass, Mathlib's convention). The
  paper's `a < b` and `σ̄ > 0` (the conventions of Definition `def:class`) are the hypotheses
  `hab` and `hσ`.
* `σ̄` is `ENNReal.ofReal σbar`. -/
theorem Incognita.Statements.P001.examples_gaussian
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {a b σbar : ℝ} (hab : a < b) (hσ : 0 < σbar) :
    (∀ c < ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            {ν | ∃ μ ∈ Set.Icc a b, ∃ v : NNReal, (v : ℝ) ≤ σbar ^ 2 ∧
              ν = ProbabilityTheory.gaussianReal μ v}) T) ∧
    (∀ c > ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            {ν | ∃ μ ∈ Set.Icc a b, ∃ v : NNReal, (v : ℝ) ≤ σbar ^ 2 ∧
              ν = ProbabilityTheory.gaussianReal μ v}) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) := by
  sorry
