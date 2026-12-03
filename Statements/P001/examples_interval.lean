/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `cor:examples`: rewards in `[a, b]`

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Corollary `cor:examples`, rewards in `[a, b]`]
For every `K ≥ 2` and `a < b`, `lim_T R⋆_K(T) / √T = (b - a) V_K / 2` for the rewards in
`[a, b]`.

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
* The laws on `[a, b]` are the probability measures `Q` on `ℝ` with `Q([a, b]) = 1`, written
  `∀ᵐ x ∂Q, x ∈ [a, b]`. The paper's `a < b` (the convention of Definition `def:class`) is the
  hypothesis `hab`.
* `(b - a)/2` is `ENNReal.ofReal ((b - a) / 2)`. -/
theorem Incognita.Statements.P001.examples_interval
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {a b : ℝ} (hab : a < b) :
    (∀ c < ENNReal.ofReal ((b - a) / 2) * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            {Q : MeasureTheory.Measure ℝ | MeasureTheory.IsProbabilityMeasure Q ∧
              ∀ᵐ x ∂Q, x ∈ Set.Icc a b}) T) ∧
    (∀ c > ENNReal.ofReal ((b - a) / 2) * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦
            {Q : MeasureTheory.Measure ℝ | MeasureTheory.IsProbabilityMeasure Q ∧
              ∀ᵐ x ∂Q, x ∈ Set.Icc a b}) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) := by
  sorry
