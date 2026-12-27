/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Incognita.StochasticBandits.WorstCaseRegret

/-! # P017, `thm:main`(iii): the price of an unknown horizon for every regular class -/

@[expose] public section

/-- [INC-P017, Theorem `thm:main`(iii), the display and the ratio] Let `K ≥ 2`. For every regular
class `𝒞` and every anytime policy `π`,
`limsup_{T → ∞} sup_{ν ∈ 𝒞^K} R_T(π, ν) / √T > lim_{T → ∞} inf_{π'} sup_{ν ∈ 𝒞^K} R_T(π', ν) / √T`,
where the infimum is over the policies `π'` that know `T`. The ratio of the two sides is at least
`W_K / V_K`, which depends neither on `π` nor on `𝒞`.

The first claim of (iii), `W_K > V_K`, is the frozen statement `strict`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]` (for the
  limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a `Kernel α ℝ`).
* "Regular with variance `σ̄²`" is `IsRegular C σbar` (Definition `def:regular`).
* An anytime policy is one LML learner `alg : Algorithm Unit α ℝ`, with worst-case regret
  `worstCaseRegret alg (productClass fun _ ↦ C) T`. The infimum over the policies that know `T` is
  `minimaxRegret (productClass fun _ ↦ C) T`: at a fixed `T`, a policy that depends on `T` is one
  learner. Both are in `[0, ∞]`, for the rounds `0, …, T - 1` (the paper's `1, …, T`).
* The limit on the right is a number `L ∈ [0, ∞]` with a `Tendsto`, so its existence is part of the
  statement. The upper limit is Mathlib's `Filter.limsup` in `[0, ∞]`.
* `V_K` and `W_K` are `LimitGame.value α` and `LimitGame.anytimeValue α`, in `[0, ∞]`. The quotients
  are those of `[0, ∞]`; `V_K` and `L` are positive and finite, so they are the usual ones. -/
theorem Incognita.Statements.P017.main_price
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.IsRegular C σbar)
    (alg : Learning.Algorithm Unit α ℝ) :
    ∃ L : ENNReal,
      Filter.Tendsto (fun T : ℕ ↦
        Incognita.StochasticBandits.minimaxRegret
            (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T /
          ENNReal.ofReal (Real.sqrt T)) Filter.atTop (nhds L) ∧
      L < Filter.limsup (fun T : ℕ ↦
        Incognita.StochasticBandits.worstCaseRegret alg
            (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T /
          ENNReal.ofReal (Real.sqrt T)) Filter.atTop ∧
      Incognita.StochasticBandits.LimitGame.anytimeValue α /
          Incognita.StochasticBandits.LimitGame.value α ≤
        Filter.limsup (fun T : ℕ ↦
          Incognita.StochasticBandits.worstCaseRegret alg
              (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T /
            ENNReal.ofReal (Real.sqrt T)) Filter.atTop / L := by
  sorry
