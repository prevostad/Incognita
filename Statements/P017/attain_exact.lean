/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Incognita.StochasticBandits.WorstCaseRegret

/-! # P017, `thm:attain`, `eq:exact`: the best anytime constant of a regular class -/

@[expose] public section

/-- [INC-P017, Theorem `thm:attain`, second claim `eq:exact`] Let `K ≥ 2` and let `𝒞` be regular
with variance `σ̄²`. Then `inf_{π anytime} limsup_{T → ∞} sup_{ν ∈ 𝒞^K} R_T(π, ν) / √T = σ̄ W_K`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]` (for the
  limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a `Kernel α ℝ`).
* "Regular with variance `σ̄²`" is `IsRegular C σbar` (Definition `def:regular`). It contains the
  conditions on the laws of the first claim (for some `a`, `b` and `σ_p`), which are not repeated.
* An anytime policy is one LML learner `alg : Algorithm Unit α ℝ`; the infimum is outside the upper
  limit. `sup_{ν ∈ 𝒞^K} R_T(π, ν)` is `worstCaseRegret alg (productClass fun _ ↦ C) T`, in `[0, ∞]`,
  for the rounds `0, …, T - 1` (the paper's `1, …, T`).
* `W_K` is `LimitGame.anytimeValue α` (Definition `def:anytime`), in `[0, ∞]`. The upper limit is
  Mathlib's `Filter.limsup` in `[0, ∞]`, a complete lattice, where it is the usual one. -/
theorem Incognita.Statements.P017.attain_exact
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.IsRegular C σbar) :
    ⨅ alg : Learning.Algorithm Unit α ℝ, Filter.limsup (fun T : ℕ ↦
        Incognita.StochasticBandits.worstCaseRegret alg
            (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T /
          ENNReal.ofReal (Real.sqrt T)) Filter.atTop =
      ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.anytimeValue α := by
  sorry
