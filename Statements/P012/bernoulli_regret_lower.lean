/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `cor:bernoulli`(i): the regret is at least `x² C(θ)` on `Θ_B` for `x > 1`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:bernoulli`(i)] Let `θ ∈ Θ_B` and take a grid with ratio limit `x > 1`.
Every learner batched on the grid and consistent at its batch ends on `Θ_B` has
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x² C(θ)`, and the same with a `liminf` if its counts are logarithmic.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`; `Θ_B` is
`bernoulliClass α`. "Logarithmic counts" is `E_θ[N_b(t_ℓ)] = O(log t_ℓ)` for every `b ≠ a⋆(θ)`, as
in Theorem `thm:boundary`(i). The two claims are the two sides of the conjunction. -/
theorem Incognita.Statements.P012.bernoulli_regret_lower {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      (Incognita.BatchedBandits.bernoulliClass α))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ]
    (hθ : θ ∈ Incognita.BatchedBandits.bernoulliClass α) :
    ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant
        (Incognita.BatchedBandits.bernoulliClass α) θ ≤
      Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop ∧
    ((∀ b, b ≠ Bandits.bestArm θ → Asymptotics.IsBigO Filter.atTop
      (fun ℓ : ℕ ↦ ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)))
      (fun ℓ : ℕ ↦ Real.log (g.t ℓ))) →
      ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant
          (Incognita.BatchedBandits.bernoulliClass α) θ ≤
        Filter.liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
            Real.log (g.t ℓ))) Filter.atTop) := by
  sorry
