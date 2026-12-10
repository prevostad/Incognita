/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED
public import Incognita.StochasticBandits.UCB

/-! # P004, `cor:optimal`(b): IMED is consistent and uniformly fast convergent on `ℳ_r`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Corollary `cor:optimal`(b), consistency] Let `r ≥ 2`. IMED, with any tie rule, is
consistent and uniformly fast convergent on `ℳ_r`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:model`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
* "IMED with any tie rule" is every LML learner `alg` with `IsIMED alg` (Definition `def:imed`).
* `ℳ_r^α` is `productClass (fun _ ↦ semiBoundedMomentLaws r \ {Measure.dirac 1})`. Consistency
  on `ℳ_r` is LMLExplore's `IsConsistent alg ℳ_r^α` (for every Markov instance of the class and
  every `p > 0`, `E R_T / T^p → 0`) and uniform fast convergence is Incognita's
  `IsUniformlyFastConvergent alg ℳ_r^α` (for every Markov instance of the class, every arm with
  `0 < gap ν a` and every `p ∈ (0, 1]`, `E N_a(T) / T^p → 0`), Definition `def:classes`. The
  quantification over Markov kernels only is harmless: every kernel of `ℳ_r^α` is Markov. -/
theorem Incognita.Statements.P004.imed_isConsistent {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {r : ℝ} (hr : 2 ≤ r)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    LMLExplore.Bandits.IsConsistent alg
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          Incognita.StochasticBandits.semiBoundedMomentLaws r \
            {MeasureTheory.Measure.dirac 1}) ∧
      Incognita.StochasticBandits.IsUniformlyFastConvergent alg
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          Incognita.StochasticBandits.semiBoundedMomentLaws r \
            {MeasureTheory.Measure.dirac 1}) := by
  sorry
