/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `prop:sc-empty`: the class `𝒮_C(ℝ)` of the Gaussian family is empty

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Proposition `prop:sc-empty`, "in particular"] For the Gaussian family, `K ≥ 2` and
`C > 0`, the class `𝒮_C(ℝ)` contains neither a horizon-dependent learner nor an anytime learner.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–6):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1`; `𝒮_C(ℝ)` is P007's
  `IsUniformlySuperFastConvergentFamily π (expFamilyClass (gaussianReal 0 1) Set.univ) C` for a
  horizon-dependent learner `π : ℕ → Algorithm Unit α ℝ`, and `IsUniformlySuperFastConvergent alg
  (expFamilyClass (gaussianReal 0 1) Set.univ) C` for an anytime learner `alg`.
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons). -/
theorem Incognita.Statements.P009.scClass_empty_gaussian_class :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ C : ℝ, 0 < C →
      (∀ π : ℕ → Learning.Algorithm Unit α ℝ,
        ¬ Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily π
          (Incognita.StochasticBandits.expFamilyClass (ProbabilityTheory.gaussianReal 0 1)
            Set.univ) C) ∧
      ∀ alg : Learning.Algorithm Unit α ℝ,
        ¬ Incognita.StochasticBandits.IsUniformlySuperFastConvergent alg
          (Incognita.StochasticBandits.expFamilyClass (ProbabilityTheory.gaussianReal 0 1)
            Set.univ) C := by
  sorry
