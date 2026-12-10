/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ScreenCorePolicy

/-! # P001, `thm:u-upper`: the quantitative upper bound for Screen-Core

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Theorem `thm:u-upper`, the bound on Screen-Core] Let `K ≥ 2`, `a < b` and
`0 < σ̄ ≤ σ_p`. Then for every `ε ∈ (0, 1]` there are `δ ∈ (0, 1/2]`, `A ≥ 8`, a continuous batched
policy `π°` and `T_1 ∈ ℕ` such that for every `T ≥ T_1`,
`sup_{ν ∈ 𝒞(a, b, σ̄, σ_p)^K} R_T(SC(δ, A, π°), ν) ≤ (σ̄ V_K + (3σ̄ + 4) ε) √T`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]`,
  `[MeasurableSpace α] [MeasurableSingletonClass α]` (the roadmap's Lean convention). The paper's
  arms are `1, …, K`, and Screen-Core uses their order (ties broken by the smallest index, the
  fallback arm `1`, the pulls of a batch in increasing index); here the order is an enumeration
  `e : α ≃ Fin K`, any one (the paper's arm `k` is `e.symm (k - 1)`), chosen before the
  parameters: for `α = Fin K` and `e` the identity this is the paper's statement.
* `𝒞(a, b, σ̄, σ_p)^K` is `productClass fun _ ↦ subGaussClass a b σ̄ σ_p` (Definition `def:class`);
  the supremum is written as a bound for every instance `ν` of the class (an LML bandit
  `Kernel α ℝ`, Markov since its laws are probabilities).
* A continuous batched policy (Definition `def:u-batched`) is a `DiscretePolicy α` with
  `IsPathContinuous`, as in `transfer_continuous`.
* `R_T(SC(δ, A, π°), ν)` is `ScreenCore.expectedRegret e σ̄ σ_p δ A π° ν T` (Definitions `def:sc`,
  `def:u-disc`, `def:regret`), in `[0, ∞]`: the policy draws its randomization `(U, (G_t)_t)` once
  (`U` uniform on `[0, 1]`, the randomization of the core; `G_t` i.i.d. standard Gaussian, the noise
  `√(w_{c(k)}) G_t` of the round `t` of Stage 2), independently of the rewards; for each value it is
  a deterministic LML learner (`ScreenCore.algorithm`), and the regret is the average over the
  randomization of LML's regret `𝔼[∑_{s < T} Δ_{A_s}]` of these learners. Rounds are
  `0, …, T - 1` (the paper's `1, …, T`).
* `V_K` is `LimitGame.value α` (Definition `def:risk`), in `[0, ∞]`; the bound is
  `(ofReal σ̄ * V_K + ofReal ((3σ̄ + 4) ε)) * ofReal √T` in `[0, ∞]`.
* The last sentence of the theorem ("in particular Theorem `thm:main`(ii) holds": `limsup` of
  `R⋆/√T` at most `σ̄ V_K` under (R1)) is the frozen statement `upper_bound`. -/
theorem Incognita.Statements.P001.screenCore_upper
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (e : α ≃ Fin (Fintype.card α))
    {a b σbar σp : ℝ} (hab : a < b) (hσbar : 0 < σbar) (hσp : σbar ≤ σp)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ A : ℝ, 8 ≤ A ∧
      ∃ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α, π.IsPathContinuous ∧
        ∃ T₁ : ℕ, ∀ T ≥ T₁,
          ∀ ν ∈ Incognita.StochasticBandits.productClass
              (fun _ : α ↦ Incognita.StochasticBandits.subGaussClass a b σbar σp),
            ∀ [ProbabilityTheory.IsMarkovKernel ν],
              Incognita.StochasticBandits.ScreenCore.expectedRegret e σbar σp δ A π ν T ≤
                (ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α +
                  ENNReal.ofReal ((3 * σbar + 4) * ε)) * ENNReal.ofReal (Real.sqrt T) := by
  sorry
