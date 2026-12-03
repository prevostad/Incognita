/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `cor:examples` and `cor:u-gauss`: the non-asymptotic Gaussian lower bound on boxes

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Corollary `cor:examples` (last claim) and Corollary `cor:u-gauss` (class σ ≤ σ̄)]
Gaussian rewards, the bound on boxes. For every `K ≥ 2`,
`a < b`, `σ̄ > 0`, for the Gaussian rewards `𝒩(μ, σ²)` with `μ ∈ [a, b]` and `σ ≤ σ̄`:
`R⋆_K(T) ≥ σ̄ √T V_K([-M, M]^K)` for every `M` and every `T ≥ (2 σ̄ M / (b - a))²`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, any enumeration),
  `[DecidableEq α]` (for the limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]`
  (every family of laws is an instance `Kernel α ℝ`; the roadmap's Lean convention).
* The Gaussian laws `𝒩(μ, σ²)` with `μ ∈ [a, b]` and `σ ≤ σ̄` are `gaussianReal μ v` with
  `v : ℝ≥0`, `v ≤ σ̄²` (`v = σ²`, `σ ≥ 0`; `v = 0` is the Dirac mass, Mathlib's convention). The
  paper's `a < b` and `σ̄ > 0` (the conventions of Definition `def:class`) are the hypotheses
  `hab` and `hσ`.
* `R⋆_K(T)` is `minimaxRegret (productClass fun _ ↦ 𝒞) T` (Definition `def:regret`), in
  `[0, ∞]`: LML learners `Algorithm Unit α ℝ`, rounds `0, …, T - 1` (the paper's `1, …, T`).
* `V_K([-M, M]^K)` is `LimitGame.valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M)` (Definition
  `def:batched`), in `[0, ∞]`; the real factor `σ̄ √T` is embedded by `ENNReal.ofReal`. The
  horizon `T` is a natural number compared with `(2 σ̄ M / (b - a))²` as a real number.
* `M` is any real number, as in `cor:examples` ("for every `M`"); Corollary `cor:u-gauss` asks
  for `M > 0`. When `M ≤ 0` the box is `∅` (`M < 0`) or `{0}` (`M = 0`), so `V_K` of it is `0` and
  the bound is trivial: for `M > 0` the statement is the paper's.
* Of `cor:u-gauss`, only the class `σ ≤ σ̄` is here; its subclass `σ = σ̄` needs a statement of
  its own. -/
theorem Incognita.Statements.P001.examples_gaussian_box
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {a b σbar : ℝ} (hab : a < b) (hσ : 0 < σbar) (M : ℝ) (T : ℕ)
    (hT : (2 * σbar * M / (b - a)) ^ 2 ≤ T) :
    ENNReal.ofReal (σbar * Real.sqrt T) *
        Incognita.StochasticBandits.LimitGame.valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M) ≤
      Incognita.StochasticBandits.minimaxRegret
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          {ν | ∃ μ ∈ Set.Icc a b, ∃ v : NNReal, (v : ℝ) ≤ σbar ^ 2 ∧
            ν = ProbabilityTheory.gaussianReal μ v}) T := by
  sorry
