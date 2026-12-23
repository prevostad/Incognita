/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `lem:bsp-alloc`(i), (ii): the strictly convex allocation exists and is unique

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:bsp-alloc`(i), (ii)] Let `Θ ⊆ Θ_B`, `ε ∈ (0, 1)`,
`σ = log(1 + ε/10) / log K`, `a` an arm, `ϑ ∈ (0, 1)^α` with `Δ_ϑ = min_{b ≠ a} (ϑ_a - ϑ_b) > 0`,
and `ρ ∈ [0, Δ_ϑ / 2)`. Then (i) `𝓕(ϑ, a, ρ)` is a non-empty closed convex set; (ii) `F_σ(·; ϑ, a)`
attains its minimum on it at a unique point `η_σ(ϑ, a, ρ)`, which is `0` when `Λ_ρ(ϑ, a)` is empty.

Differences of form with the paper. Those of the class, common to the frozen statements of P012,
are listed in the docstring of `Incognita.Statements.P012.boundary_le_structured`. Those common to
the statements on the strictly convex allocation:
* `Θ_B` is `bernoulliClass α`, `ϑ` is `v`, `Λ_ρ(ϑ, a)`, `𝓕(ϑ, a, ρ)` and `F_σ(·; ϑ, a)` are
  `BSP.localAlternatives Θ v a ρ`, `BSP.feasible Θ v a ρ` and `BSP.objective σ v a`; allocations
  are real vectors, non-negative by the definition of `𝓕`. `σ` is `BSP.exponent K ε`,
  `K = Fintype.card α`.
* `η_σ(ϑ, a, ρ)` is `BSP.allocation Θ σ v a ρ`: a minimiser if there is one, `0` otherwise. That it
  is a minimiser and the only one is the content of (ii).
* The minimum over `b ≠ a` is an infimum over the finite non-empty type `{b // b ≠ a}`; `Δ_ϑ` and
  `σ` are variables with their defining equations. -/
theorem Incognita.Statements.P012.bsp_allocation_unique {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {σ : ℝ}
    (hσ : σ = Incognita.BatchedBandits.BSP.exponent (Fintype.card α) ε)
    (a : α) {v : α → ℝ} (hv : ∀ b, v b ∈ Set.Ioo (0 : ℝ) 1) {Δ : ℝ}
    (hΔ : Δ = ⨅ b : {b // b ≠ a}, (v a - v b)) (hΔ0 : 0 < Δ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) (Δ / 2)) :
    ((Incognita.BatchedBandits.BSP.feasible Θ v a ρ).Nonempty ∧
        IsClosed (Incognita.BatchedBandits.BSP.feasible Θ v a ρ) ∧
        Convex ℝ (Incognita.BatchedBandits.BSP.feasible Θ v a ρ)) ∧
      (Incognita.BatchedBandits.BSP.allocation Θ σ v a ρ ∈
          Incognita.BatchedBandits.BSP.feasible Θ v a ρ ∧
        IsMinOn (Incognita.BatchedBandits.BSP.objective σ v a)
          (Incognita.BatchedBandits.BSP.feasible Θ v a ρ)
          (Incognita.BatchedBandits.BSP.allocation Θ σ v a ρ) ∧
        ∀ η ∈ Incognita.BatchedBandits.BSP.feasible Θ v a ρ,
          IsMinOn (Incognita.BatchedBandits.BSP.objective σ v a)
            (Incognita.BatchedBandits.BSP.feasible Θ v a ρ) η →
          η = Incognita.BatchedBandits.BSP.allocation Θ σ v a ρ) ∧
      (Incognita.BatchedBandits.BSP.localAlternatives Θ v a ρ = ∅ →
        Incognita.BatchedBandits.BSP.allocation Θ σ v a ρ = 0) := by
  sorry
