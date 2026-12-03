/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.MinimaxConstants

/-! # P001, `thm:bounds`: the non-asymptotic Gaussian lower bound

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Theorem `thm:bounds`, the Gaussian bound] For every `K ≥ 2` and every
`T ≥ 2u⋆(K - 1)`, the minimax regret over the unit-variance Gaussian laws with means in
`[0, 1]` satisfies `R⋆_K(T) ≥ κ λ_K √((K - 1) T)`.

Differences of form with the paper:

* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, `Fintype.card α`)
  and `[MeasurableSpace α] [MeasurableSingletonClass α]`, so that every family of laws is a
  kernel `Kernel α ℝ` (the roadmap's Lean convention).
* The unit-variance Gaussian laws with means in `[0, 1]` are `gaussianReal m 1`, `m ∈ [0, 1]`.
* `R⋆_{K,𝒞}(T)` is `minimaxRegret (productClass fun _ ↦ 𝒞) T` (Definition `def:regret`), in
  `[0, ∞]`: LML learners `Algorithm Unit α ℝ` (a horizon-dependent policy is evaluated at `T` by
  `π_T` alone), rounds `0, …, T - 1` (the paper's `1, …, T`).
* `κ`, `λ_K` and `u⋆` are `kappa`, `lambdaK K` and `uStar` (Definition `def:kappa`). The horizon
  `T` is a natural number; `T ≥ 2u⋆(K - 1)` compares it as a real number. The bound is a real
  number embedded by `ENNReal.ofReal`.
* The two-sided bound on `V_K` of the same theorem is the frozen statement `bounds`. -/
theorem Incognita.Statements.P001.bounds_gaussian
    {α : Type*} [Fintype α] [Nontrivial α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (T : ℕ)
    (hT : 2 * Incognita.StochasticBandits.uStar * ((Fintype.card α : ℝ) - 1) ≤ T) :
    ENNReal.ofReal (Incognita.StochasticBandits.kappa *
        Incognita.StochasticBandits.lambdaK (Fintype.card α) *
        Real.sqrt (((Fintype.card α : ℝ) - 1) * T)) ≤
      Incognita.StochasticBandits.minimaxRegret
        (Incognita.StochasticBandits.productClass
          fun _ : α ↦ {Q | ∃ m ∈ Set.Icc (0 : ℝ) 1, Q = ProbabilityTheory.gaussianReal m 1}) T := by
  sorry
