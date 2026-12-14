/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.SemiBounded

/-! # P007, `lem:semi`(ii): `m⋆ < 1` on `𝒮^α` iff no arm has the law `δ_1`

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:semi`(ii)] For every instance `ν` of `𝒮^α`, `m⋆ < 1` if and only if no
arm has the law `δ_1`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:instance`) and a measurable space, so that instances are kernels `Kernel α ℝ`.
* `𝒮^α` is `productClass (fun _ : α ↦ semiBoundedLaws)`, and `m⋆` is `⨆ a, ∫ x, id x ∂(ν a)`.
* The unused `P`, `μ`, `ε` and `B` of the lemma's preamble are omitted. -/
theorem Incognita.Statements.P007.semiBounded_bestMean_lt_one_iff {α : Type*} [Finite α]
    [Nontrivial α] [MeasurableSpace α] {ν : ProbabilityTheory.Kernel α ℝ}
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws) :
    (⨆ a, ∫ x, id x ∂(ν a)) < 1 ↔ ∀ a, ν a ≠ MeasureTheory.Measure.dirac 1 := by
  sorry
