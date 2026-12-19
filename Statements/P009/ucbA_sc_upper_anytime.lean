/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:sc`(iv): `UCB-A` (`β = 3/2`) is in `𝒮_{C_A}`, with the pointwise coefficient `-3/2`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:sc`(iv)] For the Gaussian family, `𝒜' = (-M, M)` with `M > 0`, `κ ∈ ℝ`
and `ℓ_min ≥ max {1, 1 - κ}`, there is a constant `C_A > 0`, depending only on `(M, κ, ℓ_min)`,
such that for every `K ≥ 2` the anytime learner `UCB-A` with `β = 3/2` (and these `κ`, `ℓ_min`)
is in the class `𝒮_{C_A}(𝒜')` and satisfies the anytime pointwise bound (`eq:pointwise`) with the
coefficient `-3/2` at every instance `θ ∈ (𝒜')^K` and every sub-optimal arm `a`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–8):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1` (`𝒩(0, 1)`, `ψ(θ) = θ² / 2`); its instance
  `θ` is `expFamilyBandit (gaussianReal 0 1) θ`, the laws `𝒩(θ_k, 1)`.
* `C_A` comes after `M`, `κ`, `ℓ_min` and before the type of arms `α` (`[Fintype α]
  [Nontrivial α]`, decidable and measurable singletons): it does not depend on `K`. The class
  `𝒮_C` is defined for `C > 0`, hence `0 < C_A`.
* `UCB-A` with any tie rule is any learner `alg` with
  `IsIndexPolicy alg (gaussianIndex fun t _ ↦ anytimeLevel (3/2) κ ℓ_min t)` (Algorithm `alg:ucba`,
  level `ℓ(t)` of (`eq:level`), taken at LML's round `n = t`).
* "`UCB-A ∈ 𝒮_{C_A}(𝒜')`" is P007's `IsUniformlySuperFastConvergent alg
  (expFamilyClass (gaussianReal 0 1) (Set.Ioo (-M) M)) C_A`; the anytime pointwise bound is
  `SatisfiesPointwiseBoundAnytime (gaussianReal 0 1) (-3/2) alg θ a`; "`a` sub-optimal" is
  `θ a < ⨆ k, θ k`. -/
theorem Incognita.Statements.P009.ucbA_sc_upper_anytime :
    ∀ M : ℝ, 0 < M → ∀ κ ℓmin : ℝ, max 1 (1 - κ) ≤ ℓmin → ∃ C_A : ℝ, 0 < C_A ∧
      ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex
            fun t _ ↦ Incognita.StochasticBandits.anytimeLevel (3 / 2) κ ℓmin t) →
        Incognita.StochasticBandits.IsUniformlySuperFastConvergent alg
          (Incognita.StochasticBandits.expFamilyClass (ProbabilityTheory.gaussianReal 0 1)
            (Set.Ioo (-M) M)) C_A ∧
        ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Ioo (-M) M) → ∀ a, θ a < (⨆ k, θ k) →
          Incognita.StochasticBandits.SatisfiesPointwiseBoundAnytime
            (ProbabilityTheory.gaussianReal 0 1) (-3 / 2) alg θ a := by
  sorry
