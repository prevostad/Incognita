/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `cor:order`: `0 < C_𝒫(θ) < ∞`, and HY attains `x² C_𝒫(θ)` on every structured class

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:order`, the constant `C_𝒫` and the learner HY] Let `Θ ⊆ 𝒫` satisfy
Assumption `ass:class`. Then `0 < C_𝒫(θ) < ∞` for every `θ ∈ Θ`; the learner HY of [INC-P000] with
its default parameters belongs to `𝓜_0`, does not depend on `x`, and on every grid with ratio limit
`x ∈ [1, ∞)` it is consistent at the batch ends on `Θ`, with
`lim_ℓ R_θ(t_ℓ) / log t_ℓ = x² C_𝒫(θ)` for every `θ ∈ Θ`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`, and those of HY,
listed in the docstring of `Incognita.Statements.P012.bernoulli_hy` (the family `g ↦ hy 1 2 g`,
which has no parameter `x`; the limit is in `ℝ≥0∞`). `C_𝒫(θ)` is `allLawsConstant θ ∈ ℝ≥0∞`
(Definition `def:cp`). The grid and `x` are quantified after the claims that do not involve
them. -/
theorem Incognita.Statements.P012.order_hy {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) :
    (∀ θ ∈ Θ, 0 < Incognita.BatchedBandits.allLawsConstant θ ∧
        Incognita.BatchedBandits.allLawsConstant θ < ⊤) ∧
      Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (x : ℝ), 1 ≤ x →
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds
            (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ) g Θ ∧
          ∀ (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ],
            θ ∈ Θ →
            Filter.Tendsto (fun ℓ : ℕ ↦
                ENNReal.ofReal ((∑ b, Bandits.gap θ b *
                    ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                      ∂(Learning.trajMeasure (Incognita.BatchedBandits.hy 1 2 g)
                        (Learning.Environment.bandit θ))) /
                    Real.log (g.t ℓ)))
              Filter.atTop (nhds (ENNReal.ofReal (x ^ 2) *
                Incognita.BatchedBandits.allLawsConstant θ)) := by
  sorry
