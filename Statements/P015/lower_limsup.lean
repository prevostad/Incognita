/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GapUniform
public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `thm:lower`: (ii), the constant of uniform learners is above `x²/kl`

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Theorem `thm:lower`(ii)] In the setting of Theorem `thm:lower`(i) (a grid with
`x_ℓ → x > 1`, a `β`-uniform batched learner, `μ ∈ J^α` with `μ⋆ < max J`, a sub-optimal arm `a`),
`limsup_ℓ E_μ[N_a(t_ℓ)] / log t_ℓ ≥ sup_{r, ξ} x³ / (Φ₁(ξ) + (x - 1) Φ₂(r, ξ)) > x² / kl(μ_a, μ⋆)`,
where the supremum is over `r ∈ [μ_a, μ⋆]` and `ξ ∈ [μ_a, μ⋆)`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* The supremum is a real `⨆` over the pairs `p = (r, ξ)`. It is the true supremum: the set of pairs
  is not empty, and the values are at most `x³ / kl(μ_a, μ⋆)`, since the costs are positive and
  `Φ₁(ξ) ≥ kl(μ_a, μ⋆) > 0`. -/
theorem Incognita.Statements.P015.lower_limsup {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {β : ℝ} (hβ : 0 < β) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hu : IsGapUniform alg g (meanClass ρ (Set.Icc j₀ j₁)) β)
    {μ : α → ℝ} [IsMarkovKernel (meanBandit ρ μ)] (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁)
    (hM : ⨆ c, μ c < j₁) {a : α} (ha : μ a < ⨆ c, μ c) :
    (∀ c < (⨆ p : Set.Icc (μ a) (⨆ c, μ c) × Set.Ico (μ a) (⨆ c, μ c),
      x ^ 3 / (tiltCost ρ β (⨆ c, μ c) (μ a) p.2 +
        (x - 1) * tiltCost ρ β (⨆ c, μ c) p.1 p.2)),
      ∃ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (meanBandit ρ μ)))) / Real.log (g.t ℓ)) ∧
    x ^ 2 / ρ.expFamilyDiv id (μ a) (⨆ c, μ c) <
      (⨆ p : Set.Icc (μ a) (⨆ c, μ c) × Set.Ico (μ a) (⨆ c, μ c),
      x ^ 3 / (tiltCost ρ β (⨆ c, μ c) (μ a) p.2 +
        (x - 1) * tiltCost ρ β (⨆ c, μ c) p.1 p.2)) := by
  sorry
