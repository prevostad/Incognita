/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, `cor:linear`(iii): regular instances of `Θ_lin`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:linear`(iii)] An instance `θ ∈ Θ_lin`, with `a = a⋆(θ)` and
`m⋆ = m⋆(θ)`, is regular whenever, for every arm `c ≠ a`: if some `v` in the closure of the set
of mean vectors `{(⟨φ_b, β⟩)_b : β ∈ D}` has `v_a = m⋆` and `v_c ≥ m⋆`, then some `β' ∈ D` has
`⟨φ_a, β'⟩ = m⋆` and `⟨φ_c, β'⟩ > m⋆`. In particular, every `θ ∈ Θ_lin` is regular when some
vector of `ℝ^d` has inner product `1` with every feature and
`D = {β : ⟨φ_b, β⟩ ∈ (0, 1) for every b}`.

Differences of form with the paper: those of the class, listed in the docstring of
`Incognita.Statements.P012.linear_constants`; "regular" is `IsRegularIn`, and the closure is
taken in `ℝ^α`, as in that definition. The two claims are the two sides of the conjunction. -/
theorem Incognita.Statements.P012.linear_isRegularIn {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} {φ : α → EuclideanSpace ℝ (Fin d)} (hφ : Function.Injective φ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDn : D.Nonempty) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hD : ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.linearClass φ D) :
    (∀ θ ∈ Θ,
      (∀ c, c ≠ Bandits.bestArm θ →
        (∃ v ∈ closure ((fun β b ↦ inner ℝ (φ b) β) '' D : Set (α → ℝ)),
          v (Bandits.bestArm θ) = ⨆ b, Incognita.BatchedBandits.meanVec θ b ∧
            ⨆ b, Incognita.BatchedBandits.meanVec θ b ≤ v c) →
        ∃ β ∈ D, inner ℝ (φ (Bandits.bestArm θ)) β = ⨆ b, Incognita.BatchedBandits.meanVec θ b ∧
          ⨆ b, Incognita.BatchedBandits.meanVec θ b < inner ℝ (φ c) β) →
      Incognita.BatchedBandits.IsRegularIn Θ θ) ∧
    ((∃ u : EuclideanSpace ℝ (Fin d), ∀ b, inner ℝ (φ b) u = (1 : ℝ)) →
      D = {β | ∀ b, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1} →
      ∀ θ ∈ Θ, Incognita.BatchedBandits.IsRegularIn Θ θ) := by
  sorry
