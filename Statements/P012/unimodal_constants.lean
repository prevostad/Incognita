/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # P012, `cor:unimodal`: the class `Θ_U`, its regularity and its constants

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:unimodal`, the class and the constants] The class `Θ_U = Θ_U(G)` is
included in `Θ_B ⊆ 𝒫` and satisfies Assumption `ass:class`, and every `θ ∈ Θ_U` is regular in
`Θ_U`. For `θ ∈ Θ_U`, `a = a⋆(θ)` and `m⋆ = m⋆(θ)`,
`C_∂(θ) = C(θ) = ∑_{b ∈ N(a)} Δ_b(θ) / kl(m_b(θ), m⋆)`, `N(a)` the neighbours of `a` in `G`.

Differences of form with the paper: those of the class, listed in the docstring of
`Incognita.Statements.P012.boundary_le_structured`. The graph is a `SimpleGraph α` (undirected,
without loops), `Θ_U(G)` is the variable `Θ`, given by its defining equation
`Θ = unimodalClass G` (Definition `def:unimodal`), and `N(a)` is Mathlib's `G.neighborFinset a`,
for which adjacency is decidable. `IsStructuredClass` contains the inclusion in `𝒫`; the
constants are written as in `Incognita.Statements.P012.bernoulli_constants`. -/
theorem Incognita.Statements.P012.unimodal_constants {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.unimodalClass G) :
    Θ ⊆ Incognita.BatchedBandits.bernoulliClass α ∧
      Incognita.BatchedBandits.IsStructuredClass Θ ∧
      ∀ θ ∈ Θ,
        Incognita.BatchedBandits.IsRegularIn Θ θ ∧
          Incognita.BatchedBandits.boundaryConstant Θ θ =
            Incognita.BatchedBandits.structuredConstant Θ θ ∧
          Incognita.BatchedBandits.structuredConstant Θ θ =
            ∑ b ∈ G.neighborFinset (Bandits.bestArm θ), ENNReal.ofReal (Bandits.gap θ b) /
              LMLExplore.klBer (Incognita.BatchedBandits.meanVec θ b)
                (⨆ c, Incognita.BatchedBandits.meanVec θ c) := by
  sorry
