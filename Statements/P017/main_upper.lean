/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Incognita.StochasticBandits.WorstCaseRegret

/-! # P017, `thm:main`(ii): anytime policies whose constant is close to the best one -/

@[expose] public section

/-- [INC-P017, Theorem `thm:main`(ii)] For every `K ≥ 2`, every regular class `𝒞` with variance
`σ̄²` and every `ε > 0`, there are an anytime policy `π` and a constant `C` such that `R_T(π, ν) ≤
(σ̄ W_K + ε) √T + C` for every `ν ∈ 𝒞^K` and every `T ≥ 1`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]` (for the
  limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a `Kernel α ℝ`).
* "Regular with variance `σ̄²`" is `IsRegular C σbar` (Definition `def:regular`); the class is `C`
  and the constant is `B`.
* An anytime policy is one LML learner `alg : Algorithm Unit α ℝ`, chosen before `T` and `ν`. The
  bound for every `ν ∈ 𝒞^K` is written on the supremum
  `worstCaseRegret alg (productClass fun _ ↦ C) T`, in `[0, ∞]` (the two are the same:
  `worstCaseRegret_le_iff`), for the rounds `0, …, T - 1` (the paper's `1, …, T`).
* `W_K` is `LimitGame.anytimeValue α` (Definition `def:anytime`), in `[0, ∞]`; it is finite by
  Proposition `prop:value`(iii), so the bound says something. -/
theorem Incognita.Statements.P017.main_upper
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.IsRegular C σbar) {ε : ℝ} (hε : 0 < ε) :
    ∃ (alg : Learning.Algorithm Unit α ℝ) (B : ℝ), ∀ T : ℕ, 1 ≤ T →
      Incognita.StochasticBandits.worstCaseRegret alg
          (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T ≤
        (ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.anytimeValue α +
          ENNReal.ofReal ε) * ENNReal.ofReal (Real.sqrt T) + ENNReal.ofReal B := by
  sorry
