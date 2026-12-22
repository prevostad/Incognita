/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `prop:lower`(ii): the regret at `t_ℓ` against the horizon `t_{ℓ+1}`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Proposition `prop:lower`(ii), first claim] Let `Θ ⊆ 𝒫` satisfy Assumption
`ass:class` (finite or not), take a grid and a learner batched on it and consistent at its batch
ends on `Θ`, and let `θ ∈ Θ`. If `Λ(θ)` is finite, then
`liminf_ℓ R_θ(t_ℓ) / log t_{ℓ+1} ≥ C(θ)`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`. `Λ(θ)` is
`confusing Θ θ` and `C(θ)` is `structuredConstant Θ θ ∈ ℝ≥0∞`; the ratio is compared in `ℝ≥0∞`
(the regret is nonnegative and `log t_{ℓ+1} > 0`). -/
theorem Incognita.Statements.P012.regret_one_batch_ahead {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hfin : (Incognita.BatchedBandits.confusing Θ θ).Finite) :
    Incognita.BatchedBandits.structuredConstant Θ θ ≤ Filter.liminf (fun ℓ : ℕ ↦
      ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
        Real.log (g.t (ℓ + 1)))) Filter.atTop := by
  sorry
