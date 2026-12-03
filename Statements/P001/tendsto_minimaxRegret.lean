/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame

/-! # P001, `thm:main`: the limit of the normalized minimax regret

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Theorem `thm:main`] Let `K ≥ 2` and let `𝒞` be a regular class with variance `σ̄`.
Then `lim_{T → ∞} R⋆_{K,𝒞}(T) / √T = σ̄ V_K`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, any enumeration),
  `[DecidableEq α]` (for the limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]`
  (every family of laws is an instance `Kernel α ℝ`; the roadmap's Lean convention).
* A class is a set `C` of measures on `ℝ`; `𝒞^K` is `productClass fun _ ↦ C`; "regular with
  variance `σ̄`" is `IsRegular C σbar` (Definition `def:regular`: (R1) and (R2), with (R2) in
  the precise form of Definition `def:lowR2`).
* `R⋆_{K,𝒞}(T)` is `minimaxRegret (productClass fun _ ↦ 𝒞) T` (Definition `def:regret`), in
  `[0, ∞]`: LML learners `Algorithm Unit α ℝ` (a horizon-dependent policy is evaluated at `T` by
  `π_T` alone), rounds `0, …, T - 1` (the paper's `1, …, T`).
* `V_K` is `LimitGame.value α` (Definition `def:risk`), in `[0, ∞]`.
* The limit `L` of `R⋆(T) / √T` in `[0, ∞]` is in eventual form (the roadmap's convention;
  Section `sec:setting`): `c √T ≤ R⋆(T)` eventually for every `c < L`, and `R⋆(T) ≤ c √T`
  eventually for every `c > L`.
* Parts (i) and (ii) are the frozen statements `lower_bound` and `upper_bound`; the claim of
  (ii) on the policy Screen-Core is not frozen yet (`blueprint.md`, Open problems). -/
theorem Incognita.Statements.P001.tendsto_minimaxRegret
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.IsRegular C σbar) :
    (∀ c < ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T) ∧
    (∀ c > ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) := by
  sorry
