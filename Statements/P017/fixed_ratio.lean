/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import Incognita.StochasticBandits.WorstCaseRegret

/-! # P017, after `thm:lower`: the price is visible on a window of fixed ratio

One frozen statement of the paper P017 (`papers/P017-price-of-unknown-horizon`), for the entry SC2
of its `statement-corrections.md`. -/

@[expose] public section

/-- [INC-P017, Theorem `thm:lower`, the paragraph "A fixed ratio of times is enough" after it] For
every `K ≥ 2` there are `η ∈ (0, 1)` and `c > V_K` with the following property. For every class `𝒞`
that is rich at variance `σ̄²` there is `T₀` such that, for every `T ≥ T₀` and every policy `π`,
which may depend on `T`, some integer `n ∈ [η T, T]` has
`sup_{ν ∈ 𝒞^K} R_n(π, ν) ≥ c σ̄ √n`.

Differences of form with the paper:

* Order of the quantifiers. The paper says "for every `K` there are `η ∈ (0, 1)`, `c > V_K` and
  `T₀`", with the class `𝒞` of Theorem `thm:lower`, which is fixed before. Here `η` and `c` depend
  on `K` only, as printed ("a fixed ratio"), and `T₀` may depend on `𝒞`, as in the theorem. No
  `T₀` serves all the classes: for Gaussian laws of variance `σ̄²` with means in a small enough
  interval, the regret in at most `T₀` rounds is too small. This statement implies the form written
  in the entry SC2, where `η` is chosen after `𝒞`.
* "A policy that is good at all times of `[η T, T]`" is every policy: the bound holds without a
  condition on `π`.
* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]` (for the
  limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a `Kernel α ℝ`).
* "Rich at variance `σ̄²`" is `RegularR2 C σbar`, with the convention `σ̄ > 0` of Definition
  `def:regular`.
* A policy is an LML learner `alg : Algorithm Unit α ℝ`, chosen after `T`. `sup_{ν ∈ 𝒞^K} R_n(π, ν)`
  is `worstCaseRegret alg (productClass fun _ ↦ C) n`, in `[0, ∞]`, for the rounds `0, …, n - 1`
  (the paper's `1, …, n`).
* `V_K` is `LimitGame.value α` (Definition `def:risk`) and `c` is in `[0, ∞]`, as `V_K` is. -/
theorem Incognita.Statements.P017.fixed_ratio
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ c : ENNReal,
      Incognita.StochasticBandits.LimitGame.value α < c ∧
      ∀ (C : Set (MeasureTheory.Measure ℝ)) (σbar : ℝ), 0 < σbar →
        Incognita.StochasticBandits.RegularR2 C σbar →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ,
          ∃ n : ℕ, η * T ≤ n ∧ n ≤ T ∧
            c * ENNReal.ofReal σbar * ENNReal.ofReal (Real.sqrt n) ≤
              Incognita.StochasticBandits.worstCaseRegret alg
                (Incognita.StochasticBandits.productClass fun _ : α ↦ C) n := by
  sorry
