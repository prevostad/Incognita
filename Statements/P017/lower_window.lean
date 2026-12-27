/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Incognita.StochasticBandits.WorstCaseRegret

/-! # P017, `thm:lower`: the lower bound on a window of times -/

@[expose] public section

/-- [INC-P017, Theorem `thm:lower`] Let `K ≥ 2` and let `𝒞` be rich at variance `σ̄²`. For every `ε
> 0` there are `η ∈ (0, 1)` and `T₀` such that, for every `T ≥ T₀` and every policy `π`, which may
depend on `T`, `max_{ηT ≤ n ≤ T} sup_{ν ∈ 𝒞^K} R_n(π, ν) / √n ≥ σ̄ W_K - ε`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]` (for the
  limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a `Kernel α ℝ`).
* "Rich at variance `σ̄²`" is `RegularR2 C σbar` (Definition `def:regular`). The paper's `σ̄ > 0` is
  not assumed: for `σ̄ ≤ 0` the bound is trivial.
* A policy is an LML learner `alg : Algorithm Unit α ℝ`, chosen after `T`: it may depend on `T`.
  `sup_{ν ∈ 𝒞^K} R_n(π, ν)` is `worstCaseRegret alg (productClass fun _ ↦ C) n`, in `[0, ∞]`, for
  the rounds `0, …, n - 1` (the paper's `1, …, n`).
* The maximum over the finite set of the integers `n ∈ [ηT, T]` is written `∃ n`.
* `W_K` is `LimitGame.anytimeValue α` (Definition `def:anytime`), in `[0, ∞]`, and `x ≥ σ̄ W_K - ε`
  is written `σ̄ W_K ≤ x + ε`, without subtraction. -/
theorem Incognita.Statements.P017.lower_window
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.RegularR2 C σbar) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ alg : Learning.Algorithm Unit α ℝ, ∃ n : ℕ, η * T ≤ n ∧ n ≤ T ∧
        ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.anytimeValue α ≤
          Incognita.StochasticBandits.worstCaseRegret alg
              (Incognita.StochasticBandits.productClass fun _ : α ↦ C) n /
            ENNReal.ofReal (Real.sqrt n) + ENNReal.ofReal ε := by
  sorry
