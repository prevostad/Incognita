/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses

/-! # P007, `lem:classes`(i): the classes of learners are inherited by subclasses

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:classes`(i)] For classes `E ⊆ E'`, a learner `π`, `C > 0` and
`γ ∈ [0, 1)`, each property of Definitions `def:consistent`–`def:smarter` on `E'` implies the same
property on `E`: `γ`-consistency, consistency, uniform fast convergence, uniform super-fast
convergence with the constant `C`, and being smarter than the uniform learner.

Differences of form with the paper:
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
  Classes are sets of kernels; the convention that their laws lie in `𝒫_1` is not needed and not
  assumed.
* The properties are `IsAlphaConsistent γ`, LMLExplore's `IsConsistent` (`γ = 0`,
  `isAlphaConsistent_zero_iff`), `IsUniformlyFastConvergent`, `IsUniformlySuperFastConvergent · · C`
  and `IsSmarterThanUniform`, one conjunct each. The horizon-dependent consistency of Definition
  `def:consistent` is a property of a family, not of the learner `π` of the lemma, and is not
  included. The parameter `γ'` of the lemma's preamble is not used by item (i). -/
theorem Incognita.Statements.P007.classes_mono {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E E' : Set (ProbabilityTheory.Kernel α ℝ)} (hEE' : E ⊆ E')
    (π : Learning.Algorithm Unit α ℝ) {C : ℝ} (hC : 0 < C) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (Incognita.StochasticBandits.IsAlphaConsistent γ π E' →
        Incognita.StochasticBandits.IsAlphaConsistent γ π E) ∧
      (LMLExplore.Bandits.IsConsistent π E' → LMLExplore.Bandits.IsConsistent π E) ∧
      (Incognita.StochasticBandits.IsUniformlyFastConvergent π E' →
        Incognita.StochasticBandits.IsUniformlyFastConvergent π E) ∧
      (Incognita.StochasticBandits.IsUniformlySuperFastConvergent π E' C →
        Incognita.StochasticBandits.IsUniformlySuperFastConvergent π E C) ∧
      (Incognita.StochasticBandits.IsSmarterThanUniform π E' →
        Incognita.StochasticBandits.IsSmarterThanUniform π E) := by
  sorry
