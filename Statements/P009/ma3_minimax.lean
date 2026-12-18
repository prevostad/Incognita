/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:ma3`(i): the minimax bound of `MA-3`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:ma3`(i)] For the Gaussian family, `MA-3` with the frozen values
`k_M = 16`, `c_M = 1/2`, `γ = 1`, `Y₀ = 3`, `y = 0`, `ϑ = 1` satisfies, for every `K ≥ 2`, every
horizon `T ≥ 3` and every instance `θ ∈ ℝ^K`, `R_T ≤ ∑_a Δ_a + 51.1 √(K T)`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4 and 8):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1` (`𝒩(0, 1)`); its instance `θ` is
  `expFamilyBandit (gaussianReal 0 1) θ`, the laws `𝒩(θ_k, 1)`.
* The `K ≥ 2` arms are a type `α` (`[Fintype α] [Nontrivial α]`, decidable and measurable
  singletons), `K = Fintype.card α`.
* `MA-3` at the horizon `T` with any tie rule is any learner `alg` with
  `IsIndexPolicy alg (gaussianIndex fun _ N ↦ ma3Level 16 (1/2) 1 3 0 1 K T N)` (Algorithm
  `alg:ma3`, the level `λ_T(n)` of Section `sec:ma3`, which depends on the count only).
* `R_T = ∑_a Δ_a E[N_a(T)]` is the integral of LML's `regret ν IT.action T` under
  `trajMeasure alg (Environment.bandit ν)` (P007's `def:regret`), `ν` the instance; `Δ_a` is LML's
  `gap ν a`. -/
theorem Incognita.Statements.P009.ma3_minimax {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {T : ℕ} (hT : 3 ≤ T)
    {alg : Learning.Algorithm Unit α ℝ}
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex
        (fun _ N ↦ Incognita.StochasticBandits.ma3Level 16 (1 / 2) 1 3 0 1 (Fintype.card α) T N)))
    (θ : α → ℝ) :
    ∫ ω, Bandits.regret (Incognita.StochasticBandits.expFamilyBandit
        (ProbabilityTheory.gaussianReal 0 1) θ) Learning.IT.action T ω
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit
          (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1) θ))) ≤
      ∑ a, Bandits.gap (Incognita.StochasticBandits.expFamilyBandit
          (ProbabilityTheory.gaussianReal 0 1) θ) a +
        51.1 * √(Fintype.card α * T : ℝ) := by
  sorry
