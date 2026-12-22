/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Probability.CDF

/-! # P009, `lem:3-unif`: the uniform remainder of a constant level

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:3-unif`] Let `ℓ > 0`, `b = √(2ℓ)` and `T ≥ 2`, and let a learner pull
every arm once and then the arm of largest Gaussian index `μ̂_{k,n} + b / √n` (`UCB-C` at the
horizon `T` when `ℓ` is its level). Then, for every `θ ∈ ℝ^K` and every sub-optimal arm `a`,
`𝒦_inf (E N_a(T) - 1) ≤ ℓ + 1/2 + 4T Ψ₂(-b) + 4 (b² + 1) p*(b, T - 1)`, with
`Ψ₂(-b) = E[(Z - b)₊²]` and `p*` the crossing bound of `lem:crossing`(ii).

Differences of form with the paper (conventions of `blueprint.md`, decisions 2, 4, 8, 11, 21):
* The learner with any tie rule is any learner `alg` with
  `IsIndexPolicy alg (gaussianIndex fun _ _ ↦ ℓ)`: the Gaussian index at the constant level `ℓ`,
  `μ̂ + √(2ℓ / N) = μ̂ + b / √N`, at every round (the paper's rounds `K + 1, …, T` are the only ones
  that enter `N_a(T)`). The arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and
  measurable singletons); nothing depends on `K`.
* The Gaussian instance is `expFamilyBandit (gaussianReal 0 1) θ` (laws `𝒩(θ_k, 1)`); `E N_a(T)`
  is the integral of LML's `pullCount IT.action a T` (rounds `0, …, T - 1`, the paper's
  `1, …, T`) under the run; "`a` sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is
  `(expFamilyKinf (gaussianReal 0 1) θ a).toReal` (`= Δ_a² / 2`).
* `Ψ₂(-x)` is `∫ z, max (z - x) 0 ^ 2 ∂gaussianReal 0 1` and `p*(x, m)` the indexed infimum over
  `η ∈ Ioi 0` of `2 (⌊log m / log (1 + η)⌋₊ + 1) Φ̄(x / √(1 + η))`, `Φ̄(x) = cdf (gaussianReal 0 1)
  (-x)`, as in `crossing_sqrt` (decision 21). -/
theorem Incognita.Statements.P009.constant_level_remainder {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ℓ : ℝ} (hℓ : 0 < ℓ) {T : ℕ} (hT : 2 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex fun _ _ ↦ ℓ))
    (θ : α → ℝ) (a : α) (ha : θ a < ⨆ k, θ k) :
    let b : ℝ := √(2 * ℓ)
    let Ψ₂neg : ℝ → ℝ := fun x ↦ ∫ z, max (z - x) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1
    let pstar : ℝ → ℕ → ℝ := fun x m ↦
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(x / √(1 + (η : ℝ))))
    (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ a).toReal *
        (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit
            (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
              θ))) - 1) ≤
      ℓ + 1 / 2 + 4 * T * Ψ₂neg b + 4 * (b ^ 2 + 1) * pstar b (T - 1) := by
  sorry
