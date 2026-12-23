/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `cor:order`: `C_∂(θ) = C(θ) > 0` on the four Bernoulli classes

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:order`, the condition on the four classes] The condition
`C_∂(θ) = C(θ) > 0` holds on the classes `Θ_B`, `Θ_U` and `Θ_Lip` at every instance, and on `Θ_lin`
(distinct features) at every instance `θ` with `Λ(θ) ≠ ∅`.

Differences of form with the paper: the four classes are those of
`Incognita.Statements.P012.bernoulli_constants`, `Incognita.Statements.P012.unimodal_constants`,
`Incognita.Statements.P012.lipschitz_constants` and `Incognita.Statements.P012.linear_constants`,
with the hypotheses of these statements on the graph, the metric and `L`, the features and the set
`D` of parameters (Definitions `def:unimodal`, `def:lipschitz` and `def:linear`); each side of the
conjunction is for every such datum. `Λ(θ)` is `confusing Θ θ`. -/
theorem Incognita.Statements.P012.order_classes {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    (∀ θ ∈ Incognita.BatchedBandits.bernoulliClass α,
      Incognita.BatchedBandits.boundaryConstant (Incognita.BatchedBandits.bernoulliClass α) θ =
          Incognita.BatchedBandits.structuredConstant
            (Incognita.BatchedBandits.bernoulliClass α) θ ∧
        0 < Incognita.BatchedBandits.structuredConstant
          (Incognita.BatchedBandits.bernoulliClass α) θ) ∧
    (∀ G : SimpleGraph α, ∀ θ ∈ Incognita.BatchedBandits.unimodalClass G,
      Incognita.BatchedBandits.boundaryConstant (Incognita.BatchedBandits.unimodalClass G) θ =
          Incognita.BatchedBandits.structuredConstant
            (Incognita.BatchedBandits.unimodalClass G) θ ∧
        0 < Incognita.BatchedBandits.structuredConstant
          (Incognita.BatchedBandits.unimodalClass G) θ) ∧
    (∀ (d : α → α → ℝ) (L : ℝ), (∀ b c, d b c = 0 ↔ b = c) → (∀ b c, d b c = d c b) →
      (∀ b c c', d b c' ≤ d b c + d c c') → 0 < L →
      ∀ θ ∈ Incognita.BatchedBandits.lipschitzClass d L,
        Incognita.BatchedBandits.boundaryConstant
              (Incognita.BatchedBandits.lipschitzClass d L) θ =
            Incognita.BatchedBandits.structuredConstant
              (Incognita.BatchedBandits.lipschitzClass d L) θ ∧
          0 < Incognita.BatchedBandits.structuredConstant
            (Incognita.BatchedBandits.lipschitzClass d L) θ) ∧
    (∀ (d : ℕ) (φ : α → EuclideanSpace ℝ (Fin d)) (D : Set (EuclideanSpace ℝ (Fin d))),
      Function.Injective φ → D.Nonempty → IsOpen D → Convex ℝ D →
      (∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1) →
      ∀ θ ∈ Incognita.BatchedBandits.linearClass φ D,
        (Incognita.BatchedBandits.confusing
          (Incognita.BatchedBandits.linearClass φ D) θ).Nonempty →
        Incognita.BatchedBandits.boundaryConstant
              (Incognita.BatchedBandits.linearClass φ D) θ =
            Incognita.BatchedBandits.structuredConstant
              (Incognita.BatchedBandits.linearClass φ D) θ ∧
          0 < Incognita.BatchedBandits.structuredConstant
            (Incognita.BatchedBandits.linearClass φ D) θ) := by
  sorry
