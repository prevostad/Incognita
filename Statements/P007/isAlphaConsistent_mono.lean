/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses

/-! # P007, `lem:classes`(ii): `γ`-consistency implies `γ'`-consistency for `γ ≤ γ'`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:classes`(ii)] For a class `E`, a learner `π` and
`0 ≤ γ ≤ γ' < 1`, `γ`-consistency on `E` implies `γ'`-consistency on `E`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`) and `[MeasurableSpace α] [MeasurableSingletonClass α]`.
  Classes are sets of kernels; the convention that their laws lie in `𝒫_1` is not needed and not
  assumed.
* `γ`-consistency is `IsAlphaConsistent γ` (Definition `def:consistent`). The class `E'` and the
  constant `C` of the lemma's preamble are not used by item (ii) and do not appear. -/
theorem Incognita.Statements.P007.isAlphaConsistent_mono {α : Type*} [Finite α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {π : Learning.Algorithm Unit α ℝ} {γ γ' : ℝ}
    (hγ0 : 0 ≤ γ) (hγγ' : γ ≤ γ') (hγ'1 : γ' < 1)
    (h : Incognita.StochasticBandits.IsAlphaConsistent γ π E) :
    Incognita.StochasticBandits.IsAlphaConsistent γ' π E := by
  sorry
