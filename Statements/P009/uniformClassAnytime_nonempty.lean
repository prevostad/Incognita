/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses

/-! # P009, `thm:main`(iii): the class `𝒰^any_{-1/2}` is not empty

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:main`(iii), "in particular", `𝒰^any_{-1/2} ≠ ∅`] For every parameter
set `𝒜` and every `K ≥ 2`, the class `𝒰^any_{-1/2}` of anytime learners is not empty.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1, 2 and 5):
* `𝔪` is σ-finite, non-zero and not supported on a single point (`∀ c, ¬ id =ᵐ[𝔪] fun _ ↦ c`);
  "`𝒜` is a parameter set" is `IsParameterSet 𝔪 𝒜`.
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons).
* `𝒰^any_c` is `uniformClassAnytime 𝔪 𝒜 c`, a set of LML learners `Algorithm Unit α ℝ`
  (Definition `def:values`). -/
theorem Incognita.Statements.P009.uniformClassAnytime_nonempty {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (𝔪 : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A) :
    (Incognita.StochasticBandits.uniformClassAnytime (α := α) 𝔪 A (-1 / 2)).Nonempty := by
  sorry
