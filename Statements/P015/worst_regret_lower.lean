/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `prop:threshold`: (ii), the worst-case regret of all batched learners

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Proposition `prop:threshold`(ii)] Let `x ∈ (1, ∞)`, a grid with `x_ℓ → x` and a
batched learner, which may know the grid. For every `p > 0` there is `ℓ₀` such that, for every
`ℓ ≥ ℓ₀`, `sup_{μ ∈ J^α} Reg_μ(t_ℓ) ≥ t_ℓ^{1 - 1/(2x) - p}`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* The paper's exponent `α` is `p`, and `Reg_μ(t_ℓ) = ∑_c Δ_c E_μ[N_c(t_ℓ)]` is written out.
* The bound is stated at one instance `μ` (for each `ℓ`), instead of for the supremum. This implies
  the claim for the supremum, and follows from it at `p / 2`, since
  `t_ℓ^{1 - 1/(2x) - p/2} > t_ℓ^{1 - 1/(2x) - p}`. As `μ` is in the conclusion, so is the fact that
  its kernel is Markov. -/
theorem Incognita.Statements.P015.worst_regret_lower {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g) {p : ℝ} (hp : 0 < p) :
    ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ → ∃ (μ : α → ℝ) (_ : IsMarkovKernel (meanBandit ρ μ)),
      (∀ c, μ c ∈ Set.Icc j₀ j₁) ∧
      (g.t ℓ : ℝ) ^ (1 - 1 / (2 * x) - p) ≤
        ∑ c, ((⨆ b, μ b) - μ c) * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (meanBandit ρ μ))) := by
  sorry
