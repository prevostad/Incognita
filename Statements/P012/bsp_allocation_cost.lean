/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `lem:bsp-alloc`(iii): the cost of the strictly convex allocation

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:bsp-alloc`(iii)] Let `Θ ⊆ Θ_B`, `ε ∈ (0, 1)` and
`σ = log(1 + ε/10) / log K`. For `θ ∈ Θ`, `a = a⋆(θ)` and `η⋆ = η_σ(μ(θ), a, 0)`: `C(θ) < ∞`;
`C(θ) > 0` if `Λ(θ) ≠ ∅`; `∑_{b ≠ a} η⋆_b Δ_b(θ) ≤ K^{σ/(1+σ)} C(θ)`; and
`∑_{b ≠ a} η⋆_b Δ_b(θ) < (1 + ε/10) C(θ)` if `Λ(θ) ≠ ∅`.

Differences of form with the paper: those common to the statements on the strictly convex
allocation, listed in the docstring of `Incognita.Statements.P012.bsp_allocation_unique`. `Λ(θ)` is
`confusing Θ θ`, `μ(θ)` is `meanVec θ`. The inequalities are in `ℝ≥0∞`, where `C(θ)` is, the real
sum and the real factors entering through `ENNReal.ofReal` (they are non-negative). The arm `a`,
`ϑ` and `ρ` of the preamble are those given by `θ`. -/
theorem Incognita.Statements.P012.bsp_allocation_cost {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {σ : ℝ}
    (hσ : σ = Incognita.BatchedBandits.BSP.exponent (Fintype.card α) ε)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) {η : α → ℝ}
    (hη : η = Incognita.BatchedBandits.BSP.allocation Θ σ (Incognita.BatchedBandits.meanVec θ)
      (Bandits.bestArm θ) 0) :
    Incognita.BatchedBandits.structuredConstant Θ θ < ⊤ ∧
      ((Incognita.BatchedBandits.confusing Θ θ).Nonempty →
        0 < Incognita.BatchedBandits.structuredConstant Θ θ) ∧
      ENNReal.ofReal (∑ b ∈ Finset.univ.erase (Bandits.bestArm θ), η b * Bandits.gap θ b) ≤
        ENNReal.ofReal ((Fintype.card α : ℝ) ^ (σ / (1 + σ))) *
          Incognita.BatchedBandits.structuredConstant Θ θ ∧
      ((Incognita.BatchedBandits.confusing Θ θ).Nonempty →
        ENNReal.ofReal (∑ b ∈ Finset.univ.erase (Bandits.bestArm θ), η b * Bandits.gap θ b) <
          ENNReal.ofReal (1 + ε / 10) * Incognita.BatchedBandits.structuredConstant Θ θ) := by
  sorry
