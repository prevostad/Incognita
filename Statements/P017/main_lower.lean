/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Incognita.StochasticBandits.WorstCaseRegret

/-! # P017, `thm:main`(i): the lower bound for anytime policies -/

@[expose] public section

/-- [INC-P017, Theorem `thm:main`(i)] For every `K ≥ 2`, every class `𝒞` that is rich at variance
`σ̄²` and every anytime policy `π`, `limsup_{T → ∞} sup_{ν ∈ 𝒞^K} R_T(π, ν) / √T ≥ σ̄ W_K`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]` (for the
  limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a `Kernel α ℝ`).
* "Rich at variance `σ̄²`" is `RegularR2 C σbar` (Definition `def:regular`). The paper's `σ̄ > 0` is
  not assumed: for `σ̄ ≤ 0` the left-hand side is `0`.
* An anytime policy is one LML learner `alg : Algorithm Unit α ℝ`. `sup_{ν ∈ 𝒞^K} R_T(π, ν)` is
  `worstCaseRegret alg (productClass fun _ ↦ C) T`, in `[0, ∞]`, for the rounds `0, …, T - 1` (the
  paper's `1, …, T`).
* `W_K` is `LimitGame.anytimeValue α` (Definition `def:anytime`), in `[0, ∞]`. The upper limit is
  Mathlib's `Filter.limsup` in `[0, ∞]`, a complete lattice, where it is the usual one. -/
theorem Incognita.Statements.P017.main_lower
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.RegularR2 C σbar)
    (alg : Learning.Algorithm Unit α ℝ) :
    ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.anytimeValue α ≤
      Filter.limsup (fun T : ℕ ↦
        Incognita.StochasticBandits.worstCaseRegret alg
            (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T /
          ENNReal.ofReal (Real.sqrt T)) Filter.atTop := by
  sorry
