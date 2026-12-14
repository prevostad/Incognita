/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses

/-! # P007, `lem:family`: constant families

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:family`] Let `E` be a class and `π` a learner. The constant
horizon-dependent learner `(π)_{T ≥ 1}` has a property of Definition `def:family` on `E` if and only
if `π` has the same property on `E`: `γ`-consistency, uniform fast convergence, uniform super-fast
convergence with the constant `C`, being smarter than the uniform learner, pairwise symmetry for
optimal arms, monotonicity, `f`-upper tailed counts and `f`-upper tailed pseudo-regret.

Differences of form with the paper:
* The arms are a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`), `[DecidableEq α]` and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
  Classes are sets of kernels; the convention that their laws lie in `𝒫_1` is not needed and not
  assumed.
* The constant family is `fun _ : ℕ ↦ π`. The eight properties are one conjunct each, an
  equivalence between the family predicate (`IsAlphaConsistentFamily γ`,
  `IsUniformlyFastConvergentFamily`, `IsUniformlySuperFastConvergentFamily · · C`,
  `IsSmarterThanUniformFamily`, `IsPairwiseSymmetricOptimalFamily`, `IsMonotonicFamily`,
  `HasUpperTailedPullCountFamily f`, `HasUpperTailedRegretFamily f`) and its anytime predicate.
* The parameters `γ`, `C` and `f` range over all of `ℝ` and `ℕ → ℝ` rather than over the paper's
  `γ ∈ [0, 1)`, `C > 0` and `f : {2, 3, …} → (0, ∞)`, which only strengthens the statement. -/
theorem Incognita.Statements.P007.family_const_iff {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (E : Set (ProbabilityTheory.Kernel α ℝ)) (π : Learning.Algorithm Unit α ℝ) (γ C : ℝ)
    (f : ℕ → ℝ) :
    (Incognita.StochasticBandits.IsAlphaConsistentFamily γ (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.IsAlphaConsistent γ π E) ∧
      (Incognita.StochasticBandits.IsUniformlyFastConvergentFamily (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.IsUniformlyFastConvergent π E) ∧
      (Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily (fun _ ↦ π) E C ↔
        Incognita.StochasticBandits.IsUniformlySuperFastConvergent π E C) ∧
      (Incognita.StochasticBandits.IsSmarterThanUniformFamily (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.IsSmarterThanUniform π E) ∧
      (Incognita.StochasticBandits.IsPairwiseSymmetricOptimalFamily (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.IsPairwiseSymmetricOptimal π E) ∧
      (Incognita.StochasticBandits.IsMonotonicFamily (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.IsMonotonic π E) ∧
      (Incognita.StochasticBandits.HasUpperTailedPullCountFamily f (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.HasUpperTailedPullCount f π E) ∧
      (Incognita.StochasticBandits.HasUpperTailedRegretFamily f (fun _ ↦ π) E ↔
        Incognita.StochasticBandits.HasUpperTailedRegret f π E) := by
  sorry
