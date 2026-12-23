/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `thm:struct-upper`: `BSP(ε)` is a deterministic learner of `𝓜_0`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:struct-upper`, first claim] Let `Θ ⊆ Θ_B` and `ε ∈ (0, 1)`. Then
`BSP(ε)` is a deterministic learner of the doubly anytime model `𝓜_0`, and it does not depend on
`x`.

Differences of form with the paper: those common to the frozen statements of P012 about `BSP`,
listed in the docstring of `Incognita.Statements.P012.bsp_batch_bounds`. The learner for imposed
grids is the family `g ↦ bsp Θ e ε g`, for every order `e` of the arms ("an ordered set of arms",
Algorithm 2); it has no parameter `x`. "Deterministic" is LML's `Algorithm.IsDeterministic`, on
every grid, and `𝓜_0` is `InfoModel 0`. "A class of Bernoulli instances with unique optimal arms"
is `Θ ⊆ bernoulliClass α`, whose instances have a unique optimal arm by definition. -/
theorem Incognita.Statements.P012.bsp_infoModel_zero {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        (Incognita.BatchedBandits.bsp Θ e ε g).IsDeterministic) ∧
      Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          Incognita.BatchedBandits.bsp Θ e ε g) := by
  sorry
