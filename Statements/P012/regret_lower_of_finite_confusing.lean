/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `prop:lower`(ii): the factor `x` when there are finitely many confusing instances

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Proposition `prop:lower`(ii), second claim] Let `Θ ⊆ 𝒫` satisfy Assumption
`ass:class` (finite or not), take a grid with ratio limit `x` and a learner batched on it and
consistent at its batch ends on `Θ`, and let `θ ∈ Θ`. If `Λ(θ)` is finite, then
`liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x C(θ)`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead` (in particular the
ratio limit `x ∈ [1, ∞)` of Definition `def:grid` is `1 ≤ x` and `Tendsto g.ratio atTop (𝓝 x)`).
`Λ(θ)` is `confusing Θ θ` and `C(θ)` is `structuredConstant Θ θ ∈ ℝ≥0∞`; `x C(θ)` is
`ENNReal.ofReal x * C(θ)`. The ratio is taken in `ℝ≥0∞` through `ENNReal.ofReal`, so that
`R_θ(0) / log 0` (a division by `0`, junk value `0`) does not matter for the `liminf`. -/
theorem Incognita.Statements.P012.regret_lower_of_finite_confusing {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hfin : (Incognita.BatchedBandits.confusing Θ θ).Finite) :
    ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ θ ≤ Filter.liminf (fun ℓ : ℕ ↦
      ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
        Real.log (g.t ℓ))) Filter.atTop := by
  sorry
