/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GapUniform
public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `thm:main`: (i), the lower bound for Gaussian rewards

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Theorem `thm:main`(i)] Consider the Gaussian case, `x ∈ (1, ∞)` and a grid with
`x_ℓ → x`. For every `β > 0`, every `β`-uniform batched learner, even one that knows the grid, every
`μ ∈ [0, 1]^α` with `μ⋆ < 1` and every sub-optimal arm `a`,
`limsup_ℓ E_μ[N_a(t_ℓ)] / log t_ℓ ≥ (2 / Δ_a²) x² (x + β) / (1 + β)`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* It is Theorem `thm:lower`(ii)-(iii), whose frozen statements are
  `Incognita.Statements.P015.lower_limsup` and `Incognita.Statements.P015.lower_sup_gaussian`, in
  one statement. The items (ii) and (iii) of `thm:main` are in
  `Incognita.Statements.P015.upper_finite_time`, `Incognita.Statements.P015.upper_limit` and
  `Incognita.Statements.P015.boundary_uniform`. -/
theorem Incognita.Statements.P015.main_lower {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {β : ℝ} (hβ : 0 < β) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hu : IsGapUniform alg g (meanClass (gaussianReal 0 1) (Set.Icc 0 1)) β)
    {μ : α → ℝ} (hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) (hM : ⨆ c, μ c < 1)
    {a : α} (ha : μ a < ⨆ c, μ c) :
    ∀ c < 2 / ((⨆ c, μ c) - μ a) ^ 2 * x ^ 2 * ((x + β) / (1 + β)), ∃ᶠ ℓ in atTop,
      c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (meanBandit (gaussianReal 0 1) μ)))) /
          Real.log (g.t ℓ) := by
  sorry
