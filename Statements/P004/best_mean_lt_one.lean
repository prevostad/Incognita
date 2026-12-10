/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.IMED

/-! # P004, `cor:optimal`(b), first claim: every instance of `ℳ_r^α` has `m⋆ < 1`

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Corollary `cor:optimal`(b), `m⋆ < 1`] Let `r ≥ 2`. Every instance of `ℳ_r^α`
has `m⋆ < 1`.

Differences of form with the paper:
* The arms are a type `α` with `[Finite α] [Nontrivial α]` (`K = |α| ≥ 2`, Definition
  `def:model`) and a measurable space, so that instances are kernels `Kernel α ℝ`.
* `ℳ_r = 𝒮_r \ {δ_1}` is `semiBoundedMomentLaws r \ {Measure.dirac 1}` and `ℳ_r^α` is
  `productClass (fun _ ↦ ℳ_r)` (Definition `def:model`); `m⋆` is `⨆ a, ∫ x, id x ∂(ν a)`. -/
theorem Incognita.Statements.P004.best_mean_lt_one {α : Type*} [Finite α] [Nontrivial α]
    [MeasurableSpace α] {r : ℝ} (hr : 2 ≤ r) {ν : ProbabilityTheory.Kernel α ℝ}
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1}) :
    (⨆ a, ∫ x, id x ∂(ν a)) < 1 := by
  sorry
