/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:main`(iii), upper bound: `UCB-R` on the Gaussian family

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:main`(iii), upper bound, `𝒜 = ℝ`] For the Gaussian family with the
parameter set `ℝ`, there is a constant `C₃` such that for every `K ≥ 2` the anytime learner `UCB-R`
with the default parameters (`β = 1/2`, `ϑ = 1`, `κ = 0`, `ℓ_min = 1`) satisfies, for every
instance `θ ∈ ℝ^K`, every sub-optimal arm `a` and every round `t ≥ 3`,
`E_θ[N_a(t)] ≤ (log t - (1/2) log log t + C₃) / 𝒦_inf + 1`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4 and 8):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1` (`𝒩(0, 1)`, `ψ(θ) = θ² / 2`); its instance
  `θ` is `expFamilyBandit (gaussianReal 0 1) θ`, the laws `𝒩(θ_k, 1)`. `C₃` depends on nothing
  (`ψ` and `𝒜` are fixed): it comes before `α`.
* The `K ≥ 2` arms are a type `α` (`[Fintype α] [Nontrivial α]`, decidable and measurable
  singletons).
* `UCB-R` with any tie rule is any learner `alg` with
  `IsIndexPolicy alg (gaussianIndex (raisedLevel (1/2) 0 1 1))` (Algorithm `alg:ucbr`, level
  `λ(t, n)` of (`eq:raise`), taken at LML's round `n = t` with the count `N_k(t)`).
* `E_θ[N_a(t)]` is the integral of LML's `pullCount IT.action a t` (rounds `0, …, t - 1`, the
  paper's `1, …, t`) under `trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))`; "`a`
  sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf 𝔪 θ a).toReal` (`= Δ_a² / 2`). -/
theorem Incognita.Statements.P009.ucbR_upper_anytime :
    ∃ C₃ : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex
            (Incognita.StochasticBandits.raisedLevel (1 / 2) 0 1 1)) →
      ∀ t : ℕ, 3 ≤ t → ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
        ∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                θ))) ≤
          (Real.log t - 1 / 2 * Real.log (Real.log t) + C₃) /
            (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
              a).toReal + 1 := by
  sorry
