/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `cor:linear`: the class `Θ_lin`, and `C_∂ = C` on it

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:linear`, the class and the constants] Assume the features distinct.
The class `Θ_lin` is included in `Θ_B ⊆ 𝒫` and satisfies Assumption `ass:class`, and every
`θ ∈ Θ_lin` has `C_∂(θ) = C(θ)`.

Differences of form with the paper: those of the class, listed in the docstring of
`Incognita.Statements.P012.boundary_le_structured`. `Θ_lin` is the variable `Θ`, given by its
defining equation `Θ = linearClass φ D` (Definition `def:linear`), with features `φ b ∈ ℝ^d`
(`EuclideanSpace ℝ (Fin d)`) and the set of parameters `D`; the conditions of that definition
(`D` non-empty, open and convex, `⟨φ_b, β⟩ ∈ (0, 1)` on `D`) are the hypotheses `hDn`, `hDo`,
`hDc` and `hD`, and "distinct features" is `hφ`. The condition `d ≥ 1` follows from `hφ`, there
being at least two arms. `IsStructuredClass` contains the inclusion in `𝒫`. -/
theorem Incognita.Statements.P012.linear_constants {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} {φ : α → EuclideanSpace ℝ (Fin d)} (hφ : Function.Injective φ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDn : D.Nonempty) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hD : ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.linearClass φ D) :
    Θ ⊆ Incognita.BatchedBandits.bernoulliClass α ∧
      Incognita.BatchedBandits.IsStructuredClass Θ ∧
      ∀ θ ∈ Θ,
        Incognita.BatchedBandits.boundaryConstant Θ θ =
          Incognita.BatchedBandits.structuredConstant Θ θ := by
  sorry
