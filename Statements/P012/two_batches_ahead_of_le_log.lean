/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `lem:twoahead`: two batches ahead, for an alternative at the boundary

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:twoahead`] Let `Θ` satisfy Assumption `ass:class`, take a grid with ratio
limit `x ∈ (1, ∞)` and a learner batched on it and consistent at its batch ends on `Θ`, let `θ ∈ Θ`
and `λ⁰ ∈ ∂Λ(θ)`, and assume that there is `c' < ∞` with `E_θ[N_b(t_ℓ)] ≤ c' log t_ℓ` for every
`ℓ ≥ 1` and every `b ≠ a⋆(θ)`. Then
`liminf_ℓ (1 / log t_{ℓ+1}) ∑_b E_θ[N_b(t_{ℓ-1})] KL(θ_b, λ⁰_b) ≥ 1`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`. The class, the
grid, the learner, `θ` and the tilt `λ⁰` are those that the appendix fixes before the lemma
(Definition `def:tilted`), with `λ⁰ ∈ ∂Λ(θ)` as announced there. `ℓ - 1` is the subtraction of `ℕ`:
only `ℓ = 0` differs, which does not matter for the `liminf`. -/
theorem Incognita.Statements.P012.two_batches_ahead_of_le_log {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {l0 : ProbabilityTheory.Kernel α ℝ}
    (hl0 : l0 ∈ Incognita.BatchedBandits.boundaryAlternatives Θ θ) {c' : ℝ}
    (hlog : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ b, b ≠ Bandits.bestArm θ →
      ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)) ≤
        c' * Real.log (g.t ℓ)) :
    1 ≤ Filter.liminf (fun ℓ : ℕ ↦
        (∑ b, ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action b (g.t (ℓ - 1)) ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) *
          InformationTheory.klDiv (θ b) (l0 b)) /
        ENNReal.ofReal (Real.log (g.t (ℓ + 1)))) Filter.atTop := by
  sorry
