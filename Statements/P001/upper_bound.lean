/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `thm:main`(ii): the upper bound under (R1)

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Theorem `thm:main`(ii), the bound on `R⋆`] Let `K ≥ 2` and let `𝒞` satisfy (R1) with
variance `σ̄`. Then `limsup_{T → ∞} R⋆_{K,𝒞}(T) / √T ≤ σ̄ V_K`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, any enumeration),
  `[DecidableEq α]` (for the limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]`
  (every family of laws is an instance `Kernel α ℝ`; the roadmap's Lean convention).
* (R1) is `RegularR1 C σbar` (Definition `def:regular`): `0 < σ̄` and `𝒞 ⊆ 𝒞(a, b, σ̄, σ_p)` for
  some `a < b` and `σ_p ≥ σ̄`. (R2) is not assumed, as in the paper ("only uses (R1)").
* `R⋆_{K,𝒞}(T)` is `minimaxRegret (productClass fun _ ↦ 𝒞) T` (Definition `def:regret`), in
  `[0, ∞]`: LML learners `Algorithm Unit α ℝ` (a horizon-dependent policy is evaluated at `T` by
  `π_T` alone), rounds `0, …, T - 1` (the paper's `1, …, T`).
* `V_K` is `LimitGame.value α` (Definition `def:risk`), in `[0, ∞]`.
* The `limsup` in `[0, ∞]` is in eventual form (the roadmap's convention; Section
  `sec:setting`): `R⋆(T) ≤ c √T` eventually for every `c > σ̄ V_K`.
* The second claim of (ii), that the policy Screen-Core with parameters depending on `ε` has
  worst-case regret at most `(σ̄ V_K + ε) √T` for `T` large, is not part of this statement:
  Screen-Core is not defined in Lean yet (`blueprint.md`, Open problems). This statement is its
  consequence for the minimax regret, the bound `limsup ≤ σ̄ V_K` that `thm:main` uses. -/
theorem Incognita.Statements.P001.upper_bound
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.RegularR1 C σbar) :
    (∀ c > ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) := by
  sorry
