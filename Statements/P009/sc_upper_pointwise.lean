/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:sc`(iii): a family of `𝒮_C` with the pointwise coefficient `-5/2` (Gaussian)

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:sc`(iii)] For the Gaussian family, `𝒜' = (-M, M)` with `M > 0`, `K ≥ 2`
and `C > 2`: if the class `𝒮_C(𝒜')` is not empty, it contains a horizon-dependent learner that
satisfies the pointwise bound (`eq:pointwise`) with the coefficient `-5/2` at every instance
`θ ∈ (𝒜')^K` and every sub-optimal arm `a`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–6):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1` (`𝒩(0, 1)`, `ψ(θ) = θ² / 2`); its instance
  `θ` is `expFamilyBandit (gaussianReal 0 1) θ`, the laws `𝒩(θ_k, 1)`.
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons); a horizon-dependent learner is `π : ℕ → Algorithm Unit α ℝ`.
* `(π_T) ∈ 𝒮_C(𝒜')` is P007's `IsUniformlySuperFastConvergentFamily π
  (expFamilyClass (gaussianReal 0 1) (Set.Ioo (-M) M)) C`, and "`𝒮_C(𝒜') ≠ ∅`" is the existence of
  such a `π`; the pointwise bound is `SatisfiesPointwiseBound (gaussianReal 0 1) (-5/2) π θ a`;
  "`a` sub-optimal" is `θ a < ⨆ k, θ k`. -/
theorem Incognita.Statements.P009.sc_upper_pointwise :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ M : ℝ, 0 < M → ∀ C : ℝ, 2 < C →
      (∃ π : ℕ → Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily π
          (Incognita.StochasticBandits.expFamilyClass (ProbabilityTheory.gaussianReal 0 1)
            (Set.Ioo (-M) M)) C) →
      ∃ π : ℕ → Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily π
          (Incognita.StochasticBandits.expFamilyClass (ProbabilityTheory.gaussianReal 0 1)
            (Set.Ioo (-M) M)) C ∧
        ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Ioo (-M) M) → ∀ a, θ a < (⨆ k, θ k) →
          Incognita.StochasticBandits.SatisfiesPointwiseBound (ProbabilityTheory.gaussianReal 0 1)
            (-5 / 2) π θ a := by
  sorry
