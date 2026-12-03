/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `thm:main`(i): the lower bound under (R2)

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Theorem `thm:main`(i)] Let `K ≥ 2` and let `𝒞` satisfy (R2) with the constant `σ̄`.
Then `liminf_{T → ∞} R⋆_{K,𝒞}(T) / √T ≥ σ̄ V_K`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, any enumeration),
  `[DecidableEq α]` (for the limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]`
  (every family of laws is an instance `Kernel α ℝ`; the roadmap's Lean convention).
* (R2) is `RegularR2 C σbar` (Definitions `def:regular` and `def:lowR2`): for every
  `σ₀ ∈ (0, σ̄)` a law `ν₀ ∈ 𝒞` with finite mean and variance at least `σ₀²` through which `𝒞`
  contains an exponential family (on both sides or one side) or the bounded perturbations. (R1)
  is not assumed, as in the paper ("only uses (R2)"); without (R1) `R⋆` may be infinite, which
  `[0, ∞]` allows. For `σ̄ ≤ 0`, (R2) asks nothing and the conclusion says nothing
  (`σ̄ V_K = 0`).
* `R⋆_{K,𝒞}(T)` is `minimaxRegret (productClass fun _ ↦ 𝒞) T` (Definition `def:regret`), in
  `[0, ∞]`: LML learners `Algorithm Unit α ℝ` (a horizon-dependent policy is evaluated at `T` by
  `π_T` alone), rounds `0, …, T - 1` (the paper's `1, …, T`).
* `V_K` is `LimitGame.value α` (Definition `def:risk`), in `[0, ∞]`.
* The `liminf` in `[0, ∞]` is in eventual form (the roadmap's convention; Section
  `sec:setting`): `c √T ≤ R⋆(T)` eventually for every `c < σ̄ V_K`.
* The quantitative form of the paper's sentence (the error `O(T^{-1/4})`) is Theorem `thm:lowEF`
  and Proposition `prop:lowtilt`, frozen separately. -/
theorem Incognita.Statements.P001.lower_bound
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.RegularR2 C σbar) :
    (∀ c < ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T) := by
  sorry
