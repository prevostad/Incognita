/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, after `cor:two`: the optimal batch-end constant of `Θ_p` is `x C(θ°)`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`), for the entry
SC3 of its `statement-corrections.md`; its docstring gives the statement in words and every
difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:two`, the infimum in the text after it] Let `p ∈ (1/2, 1)`. For every
`x ∈ [1, ∞)` and every grid with ratio limit `x`, `x C(θ°) = x / (2 k_p)` is the infimum, over the
learners batched on the grid and consistent at its batch ends on `Θ_p`, of the batch-end constant
`limsup_ℓ R_{θ°}(t_ℓ) / log t_ℓ`: `κ(θ°) = x C(θ°)`. It is approached by learners of `𝓜_0` that do
not know `x`: for every `δ > 0` there is one learner of `𝓜_0` that, for every `x ∈ [1, ∞)` and on
every grid with ratio limit `x`, is consistent at the batch ends on `Θ_p` with
`limsup_ℓ R_{θ°}(t_ℓ) / log t_ℓ ≤ (1 + δ) x C(θ°)`.

Differences of form with the paper: the infimum is `κ(θ°)` (Definition `def:kappa`), that is
`batchEndConstant Θ g (twoArmInstance 0)`, whose learners are batched on the grid, as in item (i) of
the corollary. A learner for imposed grids is a family `alg` of algorithms indexed by the grids, and
`𝓜_0` is `InfoModel 0`; "does not know `x`" is the order of the quantifiers, the family being chosen
before `x` and the grid. The class `Θ_p` and `k_p` are written as in
`Incognita.Statements.P012.twoInstance_constants`. The equalities and the inequality are in
`ℝ≥0∞`. -/
theorem Incognita.Statements.P012.twoInstance_batchEndConstant {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p})
    {k : ℝ} (hk : k = Real.log (1 / (1 - (p : ℝ)))) :
    (∀ (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) (x : ℝ), 1 ≤ x →
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
      Incognita.BatchedBandits.batchEndConstant Θ g (Incognita.BatchedBandits.twoArmInstance 0) =
          ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ
            (Incognita.BatchedBandits.twoArmInstance 0) ∧
        Incognita.BatchedBandits.batchEndConstant Θ g
          (Incognita.BatchedBandits.twoArmInstance 0) = ENNReal.ofReal (x / (2 * k))) ∧
    ∀ δ : ℝ, 0 < δ → ∃ alg : Incognita.BatchedBandits.Grid (Fintype.card Bool) →
        Learning.Algorithm Unit Bool ℝ,
      Incognita.BatchedBandits.InfoModel (0 : ℕ∞) alg ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) (x : ℝ), 1 ≤ x →
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds (alg g) g Θ ∧
        Filter.limsup (fun ℓ : ℕ ↦
            ENNReal.ofReal ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance 0) b *
                ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                  ∂(Learning.trajMeasure (alg g)
                    (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance 0)))) /
                Real.log (g.t ℓ))) Filter.atTop ≤
          ENNReal.ofReal ((1 + δ) * x) * Incognita.BatchedBandits.structuredConstant Θ
            (Incognita.BatchedBandits.twoArmInstance 0) := by
  sorry
