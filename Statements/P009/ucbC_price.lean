/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `prop:fixed`(iii): the price of the constant level of `UCB-C` at the gap `1 / b_C`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Proposition `prop:fixed`(iii)] Let `β ≥ 0` and `κ ∈ ℝ`. There is a threshold,
depending only on `(β, κ)`, such that for every horizon `T` above it, `UCB-C` at the horizon `T`
(the Gaussian index policy at the level `ℓ_C = log T - β log log T - κ`) satisfies, on the
two-armed Gaussian instance `((2 ℓ_C)^{-1/2}, 0)`,
`E[N_2(T)] ≥ e^κ (log T)^{β - 3/2} / (175 𝒦_inf(2)) + 1`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–8 and 11):
* The two arms are `Bool`: the paper's arm `1` is `true`, of parameter `(2 ℓ_C)^{-1/2}`, written
  `(√(2 * constantLevel β κ T))⁻¹`, and its arm `2` is `false`, of parameter `0`. The Gaussian
  family is that of `𝔪 = gaussianReal 0 1`, the instance `expFamilyBandit (gaussianReal 0 1) θ`
  with the laws `𝒩(θ_k, 1)`.
* `UCB-C` at the horizon `T`, with any tie rule, is any learner `alg` with
  `IsIndexPolicy alg (gaussianIndex fun _ _ ↦ constantLevel β κ T)`, quantified after `T`
  (decision 11).
* `E[N_2(T)]` is the integral of LML's `pullCount IT.action false T` under
  `trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))`; `𝒦_inf(2)` is
  `(expFamilyKinf (gaussianReal 0 1) θ false).toReal` (`= Δ_T² / 2`); `(log T)^{β - 3/2}` is a real
  power. -/
theorem Incognita.Statements.P009.ucbC_price :
    ∀ β : ℝ, 0 ≤ β → ∀ κ : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ alg : Learning.Algorithm Unit Bool ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex
            fun _ _ ↦ Incognita.StochasticBandits.constantLevel β κ T) →
        Real.exp κ * Real.log T ^ (β - 3 / 2) /
            (175 * (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1)
              (fun b : Bool ↦
                if b then (√(2 * Incognita.StochasticBandits.constantLevel β κ T))⁻¹ else 0)
              false).toReal) + 1 ≤
          ∫ ω, (Learning.pullCount Learning.IT.action false T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                (fun b : Bool ↦ if b then
                  (√(2 * Incognita.StochasticBandits.constantLevel β κ T))⁻¹ else 0)))) := by
  sorry
