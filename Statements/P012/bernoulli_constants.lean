/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `cor:bernoulli`: the class `Θ_B` and its constants

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:bernoulli`, the class and the constants] The class `Θ_B` is included
in `𝒫` and satisfies Assumption `ass:class`. For `θ ∈ Θ_B`, `a = a⋆(θ)` and `m⋆ = m⋆(θ)`,
`C_∂(θ) = C(θ) = ∑_{b ≠ a} Δ_b(θ) / kl(m_b(θ), m⋆)`.

Differences of form with the paper: those of the class, listed in the docstring of
`Incognita.Statements.P012.boundary_le_structured`. `Θ_B` is `bernoulliClass α` and an instance of
`Θ_B` is LMLExplore's `bernoulliBandit` (Definition `def:bernoulli`). `IsStructuredClass` contains
the inclusion in `𝒫`. `m_b(θ)` is `meanVec θ b`, `kl` is LMLExplore's `klBer`, and the sum is in
`ℝ≥0∞` (each `kl(m_b, m⋆)` is in `(0, ∞)`). -/
theorem Incognita.Statements.P012.bernoulli_constants {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    Incognita.BatchedBandits.IsStructuredClass (Incognita.BatchedBandits.bernoulliClass α) ∧
      ∀ θ ∈ Incognita.BatchedBandits.bernoulliClass α,
        Incognita.BatchedBandits.boundaryConstant
              (Incognita.BatchedBandits.bernoulliClass α) θ =
            Incognita.BatchedBandits.structuredConstant
              (Incognita.BatchedBandits.bernoulliClass α) θ ∧
          Incognita.BatchedBandits.structuredConstant
              (Incognita.BatchedBandits.bernoulliClass α) θ =
            ∑ b ∈ Finset.univ.erase (Bandits.bestArm θ), ENNReal.ofReal (Bandits.gap θ b) /
              LMLExplore.klBer (Incognita.BatchedBandits.meanVec θ b)
                (⨆ c, Incognita.BatchedBandits.meanVec θ c) := by
  sorry
