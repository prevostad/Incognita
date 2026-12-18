/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:main`(i), upper bound: `UCB-2L` on the Gaussian family

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:main`(i), upper bound, `𝒜 = ℝ`] For the Gaussian family with the
parameter set `ℝ`, there is a constant `C₂` such that for every `K ≥ 2` there is a threshold above
which, at every horizon `T`, `UCB-2L` satisfies, for every instance `θ ∈ ℝ^K` and every
sub-optimal arm `a`, `E_θ[N_a(T)] ≤ (log T - (3/2) log log T + C₂) / 𝒦_inf + 1`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4, 8 and 9):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1` (`𝒩(0, 1)`, `ψ(θ) = θ² / 2`); its instance
  `θ` is `expFamilyBandit (gaussianReal 0 1) θ`, the laws `𝒩(θ_k, 1)`. `C₂` depends on nothing
  (`ψ` and `𝒜` are fixed): it comes before `α`, the threshold `T₀` after it.
* The `K ≥ 2` arms are a type `α` (`[Fintype α] [Nontrivial α]`, decidable and measurable
  singletons).
* `UCB-2L` with any tie rule is any learner `alg` with
  `IsIndexPolicy alg (gaussianIndex fun _ N ↦ ucb2lLevel T N)` (Algorithm `alg:ucb2l`; the high
  level `ucb2lHighLevel T` is the solution of the paper's equation when `log T` is large,
  `ucb2lHighLevel_eq`).
* `E_θ[N_a(T)]` is the integral of LML's `pullCount IT.action a T` (rounds `0, …, T - 1`, the
  paper's `1, …, T`) under `trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))`; "`a`
  sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf 𝔪 θ a).toReal` (`= Δ_a² / 2`). -/
theorem Incognita.Statements.P009.ucb2l_upper :
    ∃ C₂ : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex
            (fun _ N ↦ Incognita.StochasticBandits.ucb2lLevel T N)) →
      ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
        ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                θ))) ≤
          (Real.log T - 3 / 2 * Real.log (Real.log T) + C₂) /
            (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
              a).toReal + 1 := by
  sorry
