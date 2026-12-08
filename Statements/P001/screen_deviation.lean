/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ScreenCore
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

/-! # P001, `lem:u-dev`: the maximal deviation of the screening

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:u-dev`] Let `X_1, X_2, …` be i.i.d. with mean `μ` and
`E e^{λ(X_1 - μ)} ≤ e^{λ² σ_p² / 2}` for all `λ ∈ ℝ`. Let `N ≥ 1`, `A > 0`,
`ρ_n := σ_p √((2/n)(A + 2 log(N/n)))` for `n ∈ [N]`, `μ̂(n)` the mean of `X_1, …, X_n`, and
`D' := max_{1 ≤ n ≤ N} (|μ̂(n) - μ| - ρ_n)_+`. Then, for every `x ≥ 0`,
`P(D' > x) ≤ 2 e^{-A/2} ∑_{ℓ ≥ 0} 2^{-ℓ} exp(-N 2^{-ℓ} x² / (8 σ_p²))`. In particular
`P(D' > 0) ≤ 4 e^{-A/2}` and `E[D'] ≤ C_D σ_p e^{-A/2} / √N`, where
`C_D := 2√(2π) / (1 - 2^{-1/2}) < 17.2`.

Differences of form with the paper:

* The sequence is `X : ℕ → Ω → ℝ` on a probability space `(Ω, P)`, 0-based (`X i` is the paper's
  `X_{i+1}`); "i.i.d." is `iIndepFun X P` with every `X i` identically distributed to `X 0`; the
  mean is `∫ X 0 dP = μ`; the sub-Gaussian bound is Mathlib's
  `HasSubgaussianMGF (X 0 - μ) σ_p² P`, which also contains the integrability of `e^{λ(X_1 - μ)}`
  that the inequality presupposes. `σ_p > 0` is the convention of Definition `def:class`
  (`0 < σ̄ ≤ σ_p`), where the lemma's `σ_p` comes from.
* `ρ_n` is `ScreenCore.radius σp A N n` and `D'` is `ScreenCore.excess σp A N μ (X · ω)` (a real
  maximum over the cycles `n ∈ [N]`).
* The probabilities are in `[0, ∞]`, and so is the series (`∑'` of `ENNReal.ofReal` of its terms,
  which converges since its terms are at most `2^{-ℓ}`); `E[D']` is the lower Lebesgue integral of
  the nonnegative `D'`. `2^{-ℓ}` is `(1/2)^ℓ` and `2^{-1/2}` is `1/√2`. -/
theorem Incognita.Statements.P001.screen_deviation
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (μ σp A : ℝ) (N : ℕ)
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P)
    (hmean : ∫ ω, X 0 ω ∂P = μ) (hσp : 0 < σp)
    (hsub : ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X 0 ω - μ) (σp ^ 2).toNNReal P)
    (hN : 1 ≤ N) (hA : 0 < A) :
    (∀ x : ℝ, 0 ≤ x →
      P {ω | x < Incognita.StochasticBandits.ScreenCore.excess σp A N μ (fun i ↦ X i ω)} ≤
        ENNReal.ofReal (2 * Real.exp (-A / 2)) *
          ∑' ℓ : ℕ, ENNReal.ofReal
            ((1 / 2 : ℝ) ^ ℓ * Real.exp (-(N * (1 / 2 : ℝ) ^ ℓ * x ^ 2) / (8 * σp ^ 2)))) ∧
    P {ω | 0 < Incognita.StochasticBandits.ScreenCore.excess σp A N μ (fun i ↦ X i ω)} ≤
      ENNReal.ofReal (4 * Real.exp (-A / 2)) ∧
    ∫⁻ ω, ENNReal.ofReal
        (Incognita.StochasticBandits.ScreenCore.excess σp A N μ (fun i ↦ X i ω)) ∂P ≤
      ENNReal.ofReal
        (2 * √(2 * Real.pi) / (1 - 1 / √2) * σp * Real.exp (-A / 2) / √N) ∧
    2 * √(2 * Real.pi) / (1 - 1 / √2) < 17.2 := by
  sorry
