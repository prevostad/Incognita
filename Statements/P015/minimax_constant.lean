/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `cor:minimax`: the constant `x²` with the minimax exponent, up to any margin

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Corollary `cor:minimax`] Consider the Gaussian case and `x ∈ (1, ∞)`. For every
`ε ∈ (0, 1)` there is a learner of `𝓜_0` which, on every grid with `x_ℓ → x`, satisfies
`lim_ℓ E_μ[N_c(t_ℓ)] / log t_ℓ ≤ (1 + ε) 2 x² / Δ_c²` for every `μ ∈ [0, 1]^α` and every sub-optimal
arm `c`, and `sup_{μ ∈ [0, 1]^α} Reg_μ(t_ℓ) ≤ C t_ℓ^{1 - 1/(2x) + ε}` for `ℓ ≥ 1`, where `C` depends
only on the grid, `K`, `x` and `ε`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* A learner of `𝓜_0` is a family `π` indexed by the grids, with `InfoModel 0 π`. It is chosen before
  the grid. That the limit exists is part of the claim.
* The regret is written as in `Incognita.Statements.P015.upper_regret`. `C` is chosen after the grid
  and before the instance and the batch. -/
theorem Incognita.Statements.P015.minimax_constant {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, InfoModel 0 π ∧
      ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) →
        (∀ μ : α → ℝ, (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) → ∀ c, μ c < ⨆ b, μ b →
          ∃ L ≤ (1 + ε) * (2 * x ^ 2 / ((⨆ b, μ b) - μ c) ^ 2),
            Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
              ∂(trajMeasure (π g) (Environment.bandit (meanBandit (gaussianReal 0 1) μ)))) /
                Real.log (g.t ℓ)) atTop (nhds L)) ∧
        ∃ C : ℝ, ∀ μ : α → ℝ, (∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) → ∀ ℓ : ℕ, 1 ≤ ℓ →
          ∑ c, ((⨆ b, μ b) - μ c) * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
            C * (g.t ℓ : ℝ) ^ (1 - 1 / (2 * x) + ε) := by
  sorry
