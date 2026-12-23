/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses
public import Incognita.BatchedBandits.HY

/-! # P012, `cor:lipschitz`(ii): HY on `Θ_Lip`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:lipschitz`(ii)] The learner HY of [INC-P000] belongs to `𝓜_0`, does
not depend on `x`, and on every grid with ratio limit `x ∈ (1, ∞)` it is consistent at the batch
ends on `Θ_Lip`, with `lim_ℓ R_θ(t_ℓ) / log t_ℓ = x² ∑_{b ≠ a} Δ_b(θ) / kl(m_b(θ), m⋆)` for
`θ ∈ Θ_Lip`, `a = a⋆(θ)`.

Differences of form with the paper: those listed in the docstrings of
`Incognita.Statements.P012.bernoulli_hy` (HY with its default parameters is the family
`g ↦ hy 1 2 g`, the limit is in `ℝ≥0∞`) and `Incognita.Statements.P012.lipschitz_constants` (the
class). -/
theorem Incognita.Statements.P012.lipschitz_hy {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : α → α → ℝ} (hd0 : ∀ b c, d b c = 0 ↔ b = c) (hds : ∀ b c, d b c = d c b)
    (hdt : ∀ b c c', d b c' ≤ d b c + d c c') {L : ℝ} (hL : 0 < L)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Θ = Incognita.BatchedBandits.lipschitzClass d L) :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (x : ℝ), 1 < x →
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
                ∑ b ∈ Finset.univ.erase (Bandits.bestArm θ), ENNReal.ofReal (Bandits.gap θ b) /
                  LMLExplore.klBer (Incognita.BatchedBandits.meanVec θ b)
                    (⨆ c, Incognita.BatchedBandits.meanVec θ c))) := by
  sorry
