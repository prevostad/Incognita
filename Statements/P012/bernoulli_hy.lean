/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses
public import Incognita.BatchedBandits.HY

/-! # P012, `cor:bernoulli`(iii): HY attains `x² C(θ)` on `Θ_B`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:bernoulli`(iii)] For every `x ∈ [1, ∞)`, the learner HY of [INC-P000]
with its default parameters belongs to `𝓜_0`, does not depend on `x`, is consistent at the batch
ends on `Θ_B` on every grid with ratio limit `x`, and for `θ ∈ Θ_B`
`lim_ℓ R_θ(t_ℓ) / log t_ℓ = x² C(θ)`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`; `Θ_B` is
`bernoulliClass α`. HY with its default parameters is P000's family `g ↦ hy 1 2 g` (`w₀ = 1`,
`β = 2`), which has no parameter `x`; `𝓜_0` is `InfoModel 0` of this family. The limit is taken in
`ℝ≥0∞`, of the nonnegative ratios, because `C(θ)` is in `ℝ≥0∞` (it is finite, by
`Incognita.Statements.P012.bernoulli_constants`). -/
theorem Incognita.Statements.P012.bernoulli_hy {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (x : ℝ), 1 ≤ x →
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds
            (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ) g
            (Incognita.BatchedBandits.bernoulliClass α) ∧
          ∀ (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ],
            θ ∈ Incognita.BatchedBandits.bernoulliClass α →
            Filter.Tendsto (fun ℓ : ℕ ↦
                ENNReal.ofReal ((∑ b, Bandits.gap θ b *
                    ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                      ∂(Learning.trajMeasure (Incognita.BatchedBandits.hy 1 2 g)
                        (Learning.Environment.bandit θ))) /
                    Real.log (g.t ℓ)))
              Filter.atTop (nhds (ENNReal.ofReal (x ^ 2) *
                Incognita.BatchedBandits.structuredConstant
                  (Incognita.BatchedBandits.bernoulliClass α) θ)) := by
  sorry
