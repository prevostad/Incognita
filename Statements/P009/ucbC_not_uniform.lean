/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `prop:fixed`(ii): the pointwise coefficient of `UCB-C` is not uniform when `β > 3/2`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Proposition `prop:fixed`(ii)] For the Gaussian family, `𝒜 = ℝ` and `K ≥ 2`,
`𝒰_c = ∅` for every `c < -3/2`. Hence, when `β > 3/2` (and `κ ∈ ℝ`), `UCB-C` is in no class `𝒰_c`
with `c < -3/2`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–8):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1` (`𝒩(0, 1)`, `ψ(θ) = θ² / 2`) with the
  parameter set `Set.univ`; `𝒰_c` is `uniformClass (gaussianReal 0 1) Set.univ c`.
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons).
* `UCB-C` with any tie rule is any family `π : ℕ → Algorithm Unit α ℝ` with
  `IsIndexPolicy (π T) (gaussianIndex fun _ _ ↦ constantLevel β κ T)` at every horizon `T ≥ 3`
  (Algorithm `alg:ucbc`). -/
theorem Incognita.Statements.P009.ucbC_not_uniform :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α],
      (∀ c : ℝ, c < -3 / 2 →
        Incognita.StochasticBandits.uniformClass (α := α) (ProbabilityTheory.gaussianReal 0 1)
          Set.univ c = ∅) ∧
      ∀ β : ℝ, 3 / 2 < β → ∀ κ : ℝ, ∀ π : ℕ → Learning.Algorithm Unit α ℝ,
        (∀ T : ℕ, 3 ≤ T → Incognita.StochasticBandits.IsIndexPolicy (π T)
          (Incognita.StochasticBandits.gaussianIndex
            fun _ _ ↦ Incognita.StochasticBandits.constantLevel β κ T)) →
        ∀ c : ℝ, c < -3 / 2 →
          π ∉ Incognita.StochasticBandits.uniformClass (ProbabilityTheory.gaussianReal 0 1)
            Set.univ c := by
  sorry
