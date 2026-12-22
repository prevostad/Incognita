/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `cor:two`(i): the regret at `θ°` is at least `x / (2 k_p)`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:two`(i)] Let `p ∈ (1/2, 1)`, `x ∈ [1, ∞)` and take a grid with ratio
limit `x`. Every learner batched on the grid and consistent at its batch ends on `Θ_p` has
`liminf_ℓ R_{θ°}(t_ℓ) / log t_ℓ ≥ x / (2 k_p)`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`. The class `Θ_p`,
`k_p` and `w^p` are written as in `Incognita.Statements.P012.twoInstance_constants`. -/
theorem Incognita.Statements.P012.twoInstance_regret_lower {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p})
    {k : ℝ} (hk : k = Real.log (1 / (1 - (p : ℝ))))
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit Bool ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      Θ) :
    ENNReal.ofReal (x / (2 * k)) ≤
      Filter.liminf (fun ℓ : ℕ ↦
          ENNReal.ofReal ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance 0) b *
              ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                ∂(Learning.trajMeasure alg
                  (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance 0)))) /
              Real.log (g.t ℓ))) Filter.atTop := by
  sorry
