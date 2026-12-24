/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `thm:boundary`(i): the information against an alternative at the boundary

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:boundary`(i), first claim] Let `Θ ⊆ 𝒫` satisfy Assumption `ass:class`
(finite or not), let `x ∈ (1, ∞)`, take a grid with ratio limit `x` and a learner batched on it and
consistent at its batch ends on `Θ`, and let `θ ∈ Θ`. If the counts are logarithmic, that is
`E_θ[N_b(t_ℓ)] = O(log t_ℓ)` for every `b ≠ a⋆(θ)`, then for every `λ⁰ ∈ ∂Λ(θ)`
`liminf_ℓ (1 / log t_ℓ) ∑_b E_θ[N_b(t_ℓ)] KL(θ_b, λ⁰_b) ≥ x²`.

Differences of form with the paper: those common to the frozen statements of P012 that involve a
learner, listed in the docstring of `Incognita.Statements.P012.one_batch_ahead`. `∂Λ(θ)` is
`boundaryAlternatives Θ θ` (Definition `def:boundary`); `O(log t_ℓ)` is `Asymptotics.IsBigO` along
`atTop`; the `liminf` is that of `ℝ≥0∞`, where the term `ℓ = 0` (`t 0 = 0`) does not matter. -/
theorem Incognita.Statements.P012.boundary_alternative_liminf {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hlog : ∀ b, b ≠ Bandits.bestArm θ → Asymptotics.IsBigO Filter.atTop
      (fun ℓ : ℕ ↦ ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)))
      (fun ℓ : ℕ ↦ Real.log (g.t ℓ)))
    {l0 : ProbabilityTheory.Kernel α ℝ}
    (hl0 : l0 ∈ Incognita.BatchedBandits.boundaryAlternatives Θ θ) :
    ENNReal.ofReal (x ^ 2) ≤ Filter.liminf (fun ℓ : ℕ ↦
        (∑ b, ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) *
          InformationTheory.klDiv (θ b) (l0 b)) /
        ENNReal.ofReal (Real.log (g.t ℓ))) Filter.atTop := by
  sorry
