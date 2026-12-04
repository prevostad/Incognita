/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `cor:u-gauss`: the non-asymptotic Gaussian lower bound, variance `σ̄²`

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Corollary `cor:u-gauss`, subclass σ = σ̄] Let `K ≥ 2`, `a < b`, `σ̄ > 0`, and let
`𝒞_G` be the class of the Gaussian laws `𝒩(μ, σ̄²)` with `μ ∈ [a, b]`. Then, for every `M > 0`
and every `T ≥ (2 σ̄ M / (b - a))²`, `R⋆_{K,𝒞_G}(T) ≥ σ̄ √T V_K([-M, M]^K)`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, any enumeration),
  `[DecidableEq α]` (for the limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]`
  (every family of laws is an instance `Kernel α ℝ`).
* The class is `{gaussianReal μ σ̄² | μ ∈ [a, b]}` (Mathlib's `gaussianReal μ v` with
  `v = (σ̄²).toNNReal = σ̄²`). The paper's other class, `σ ≤ σ̄`, is the frozen statement
  `examples_gaussian_box`.
* `R⋆_{K,𝒞_G}(T)` is `minimaxRegret (productClass fun _ ↦ 𝒞_G) T` (Definition `def:regret`), in
  `[0, ∞]`: LML learners `Algorithm Unit α ℝ`, rounds `0, …, T - 1` (the paper's `1, …, T`).
* `V_K([-M, M]^K)` is `LimitGame.valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M)` (Definition
  `def:batched`), in `[0, ∞]`; the real factor `σ̄ √T` is embedded by `ENNReal.ofReal`. The
  horizon `T` is a natural number compared with `(2 σ̄ M / (b - a))²` as a real number. -/
theorem Incognita.Statements.P001.gaussian_box_fixed_variance
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {a b σbar : ℝ} (hab : a < b) (hσ : 0 < σbar) {M : ℝ}
    (hM : 0 < M) (T : ℕ) (hT : (2 * σbar * M / (b - a)) ^ 2 ≤ T) :
    ENNReal.ofReal (σbar * Real.sqrt T) *
        Incognita.StochasticBandits.LimitGame.valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M) ≤
      Incognita.StochasticBandits.minimaxRegret
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          {ν | ∃ μ ∈ Set.Icc a b, ν = ProbabilityTheory.gaussianReal μ (σbar ^ 2).toNNReal}) T := by
  sorry
