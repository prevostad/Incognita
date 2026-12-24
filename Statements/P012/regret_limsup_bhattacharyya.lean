/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `thm:fluct`: the last batch is worth a Bhattacharyya distance

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:fluct`, the lower bound] Let `Θ ⊆ 𝒫` satisfy Assumption `ass:class`
(finite or not), let `x ∈ (1, ∞)`, take a grid with ratio limit `x` and a learner batched on it and
consistent at its batch ends on `Θ`, and let `θ ∈ Θ`. Let `λ ∈ Λ(θ)` differ from `θ` on one arm `b`
only, with `KL(θ_b, λ_b) < ∞`. Then
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x² Δ_b(θ) / (KL(θ_b, λ_b) + 2 (x - 1) Ch_{1/2}(θ_b, λ_b))`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`. `Λ(θ)` is
`confusing Θ θ`; "differs from `θ` on one arm `b` only" is `λ_b ≠ θ_b` and `λ_c = θ_c` for `c ≠ b`.
The bound is a quotient in `ℝ≥0∞` of finite numbers, with a positive denominator; the regret over
`log t_ℓ` is taken in `ℝ≥0∞` through `ENNReal.ofReal`. The claims of the theorem that do not involve
a learner are `Incognita.Statements.P012.two_mul_chernoffCoeff_half_le_klDiv` -/
theorem Incognita.Statements.P012.regret_limsup_bhattacharyya {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Incognita.BatchedBandits.confusing Θ θ) {b : α}
    (hlb : l b ≠ θ b) (hlc : ∀ c, c ≠ b → l c = θ c)
    (hkl : InformationTheory.klDiv (θ b) (l b) ≠ ⊤) :
    ENNReal.ofReal (x ^ 2 * Bandits.gap θ b) /
        (InformationTheory.klDiv (θ b) (l b) + ENNReal.ofReal (2 * (x - 1)) *
          Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b)) ≤
      Filter.limsup (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ c, Bandits.gap θ c *
            ∫ ω, (Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop := by
  sorry
