/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ScreenCorePolicy

/-! # P001, `thm:main`(ii): the policy Screen-Core attains the upper bound under (R1)

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Theorem `thm:main`(ii), the bound on Screen-Core] Let `K ≥ 2` and let `𝒞` satisfy
(R1) with variance `σ̄`: `𝒞 ⊆ 𝒞(a, b, σ̄, σ_p)`, with `a < b` and `0 < σ̄ ≤ σ_p`. Then for every
`ε > 0` there are parameters `δ ∈ (0, 1/2]`, `A ≥ 8` and a continuous batched policy `π°`, depending
on `ε`, such that `sup_{ν ∈ 𝒞^K} R_T(SC(δ, A, π°), ν) ≤ (σ̄ V_K + ε) √T` for `T` large enough.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]`,
  `[MeasurableSpace α] [MeasurableSingletonClass α]` (the roadmap's Lean convention). The order of
  the arms that Screen-Core uses is an enumeration `e : α ≃ Fin K`, any one, chosen before the
  parameters, as in `screenCore_upper` (the paper's arm `k` is `e.symm (k - 1)`).
* (R1) (Definition `def:regular`, `RegularR1 C σbar`) is the existence of `a`, `b`, `σ_p` with
  `0 < σ̄`, `a < b`, `σ̄ ≤ σ_p` and `𝒞 ⊆ 𝒞(a, b, σ̄, σ_p)`. They are named here because
  Screen-Core is defined for `𝒞(a, b, σ̄, σ_p)` and has `σ̄` and `σ_p` as inputs (Definition
  `def:sc`): the statement holds for every such choice. (R2) is not assumed, as in the paper.
* The conditions on the parameters are those of the inputs of Definition `def:sc`; a continuous
  batched policy (Definition `def:u-batched`) is a `DiscretePolicy α` with `IsPathContinuous`.
* `𝒞^K` is `productClass fun _ ↦ 𝒞`; the supremum over `𝒞^K` is written as a bound for every
  instance `ν` of the class (an LML bandit `Kernel α ℝ`, Markov since its laws are probabilities),
  the threshold on `T` being the same for all of them.
* `R_T(SC(δ, A, π°), ν)` is `ScreenCore.expectedRegret e σ̄ σ_p δ A π° ν T`, in `[0, ∞]`, as in
  `screenCore_upper`: the average over the external randomization of the policy of LML's regrets of
  the deterministic learners that it selects. Rounds are `0, …, T - 1` (the paper's `1, …, T`).
* `V_K` is `LimitGame.value α` (Definition `def:risk`), in `[0, ∞]`; the bound is
  `(ofReal σ̄ * V_K + ofReal ε) * ofReal √T` in `[0, ∞]`.
* The other claims of the theorem are the frozen statements `tendsto_minimaxRegret` (the limit),
  `lower_bound` (i) and `upper_bound` (the bound on `R⋆` in (ii)). -/
theorem Incognita.Statements.P001.upper_bound_screenCore
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (e : α ≃ Fin (Fintype.card α))
    {C : Set (MeasureTheory.Measure ℝ)} {a b σbar σp : ℝ} (hab : a < b) (hσbar : 0 < σbar)
    (hσp : σbar ≤ σp) (hC : C ⊆ Incognita.StochasticBandits.subGaussClass a b σbar σp)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ A : ℝ, 8 ≤ A ∧
      ∃ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α, π.IsPathContinuous ∧
        ∀ᶠ T : ℕ in Filter.atTop,
          ∀ ν ∈ Incognita.StochasticBandits.productClass (fun _ : α ↦ C),
            ∀ [ProbabilityTheory.IsMarkovKernel ν],
              Incognita.StochasticBandits.ScreenCore.expectedRegret e σbar σp δ A π ν T ≤
                (ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α +
                  ENNReal.ofReal ε) * ENNReal.ofReal (Real.sqrt T) := by
  sorry
