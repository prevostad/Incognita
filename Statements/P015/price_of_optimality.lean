/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `thm:price`: the price of the constant `x²` at one instance

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Theorem `thm:price`] Consider the Gaussian case, `x ∈ (1, ∞)`, a grid with `x_ℓ → x`
and a consistent batched learner, which may know the grid. Assume that for one instance
`μ ∈ [0, 1]^α` with `μ⋆ < 1` and one sub-optimal arm `a`,
`limsup_ℓ E_μ[N_a(t_ℓ)] / log t_ℓ ≤ 2 x² / Δ_a²`. Then, for every `β > 0` and `η > 0`, there is `ℓ₀`
such that for every `ℓ ≥ ℓ₀` there is `σ ∈ (0, 1 - μ⋆]`, `σ ≤ μ⋆`, with
`max(E_{μ^{(μ⋆ - σ)}}[N_a(t_ℓ)], ∑_{c ≠ a} E_{μ^{(μ⋆ + σ)}}[N_c(t_ℓ)]) ≥
σ^{-2β} t_ℓ^{(x - 1)/(x + β) - η}`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* The Gaussian case is `ρ = gaussianReal 0 1` and `J = Set.Icc 0 1`; `Δ_a` is `(⨆ c, μ c) - μ a`.
* `limsup u ≤ L` is `∀ b > L, ∀ᶠ ℓ in atTop, u ℓ < b`: the real `Filter.limsup` takes a junk value
  on unbounded sequences.
* The constant is assumed at the instance `μ` and the arm `a` only; consistency is assumed on
  `[0, 1]^α`. `β` and `η` are fixed before `ℓ₀`, and `σ` depends on `ℓ`.
* The powers are real powers. The instances of the conclusion are Markov kernels for every `σ`, by
  an instance of the library. -/
theorem Incognita.Statements.P015.price_of_optimality {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (meanClass (gaussianReal 0 1) (Set.Icc 0 1)))
    {μ : α → ℝ} (hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) (hM : ⨆ c, μ c < 1)
    {a : α} (ha : μ a < ⨆ c, μ c)
    (hopt : ∀ b > 2 * x ^ 2 / ((⨆ c, μ c) - μ a) ^ 2, ∀ᶠ ℓ in atTop,
      (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (meanBandit (gaussianReal 0 1) μ)))) /
          Real.log (g.t ℓ) < b)
    {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ →
      ∃ σ ∈ Set.Ioc 0 (1 - ⨆ c, μ c), σ ≤ ⨆ c, μ c ∧
        σ ^ (-2 * β) * (g.t ℓ : ℝ) ^ ((x - 1) / (x + β) - η) ≤
          max (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit
              (meanBandit (gaussianReal 0 1) (Function.update μ a ((⨆ c, μ c) - σ))))))
            (∑ c ∈ Finset.univ.erase a, ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
              ∂(trajMeasure alg (Environment.bandit
                (meanBandit (gaussianReal 0 1) (Function.update μ a ((⨆ c, μ c) + σ)))))) := by
  sorry
