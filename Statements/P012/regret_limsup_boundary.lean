/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `thm:boundary`(ii): the regret is infinitely often at least `x² C_∂(θ)`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:boundary`(ii)] Let `Θ ⊆ 𝒫` satisfy Assumption `ass:class` (finite or
not), let `x ∈ (1, ∞)`, take a grid with ratio limit `x` and a learner batched on it and consistent
at its batch ends on `Θ`, and let `θ ∈ Θ`. Then `limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x² C_∂(θ)`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`. `C_∂(θ)` is
`boundaryConstant Θ θ ∈ ℝ≥0∞` and `x² C_∂(θ)` is `ENNReal.ofReal (x ^ 2) * C_∂(θ)`; the ratio is
taken in `ℝ≥0∞` through `ENNReal.ofReal`, whose `limsup` exists without junk values. -/
theorem Incognita.Statements.P012.regret_limsup_boundary {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.boundaryConstant Θ θ ≤
      Filter.limsup (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ b, Bandits.gap θ b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop := by
  sorry
