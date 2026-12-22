/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `thm:twolevel`(i): the two-level lower bound with logarithmic counts

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:twolevel`(i)] Let `Θ ⊆ 𝒫` satisfy Assumption `ass:class` (finite or
not), let `x ∈ [1, ∞)`, take a grid with ratio limit `x` and a learner batched on it and consistent
at its batch ends on `Θ`, and let `θ ∈ Θ`. If the counts are logarithmic, that is
`E_θ[N_b(t_ℓ)] = O(log t_ℓ)` for every `b ≠ a⋆(θ)`, then `liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ C_x(θ)`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`. `C_x(θ)` is
`twoLevelConstant Θ x θ ∈ ℝ≥0∞`; `O(log t_ℓ)` is `Asymptotics.IsBigO` along `atTop`; the ratio is
taken in `ℝ≥0∞` through `ENNReal.ofReal`. -/
theorem Incognita.Statements.P012.regret_liminf_twoLevel {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hlog : ∀ b, b ≠ Bandits.bestArm θ → Asymptotics.IsBigO Filter.atTop
      (fun ℓ : ℕ ↦ ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)))
      (fun ℓ : ℕ ↦ Real.log (g.t ℓ))) :
    Incognita.BatchedBandits.twoLevelConstant Θ x θ ≤
      Filter.liminf (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ b, Bandits.gap θ b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop := by
  sorry
