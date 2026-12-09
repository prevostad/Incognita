/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # P008, `lem:positive-part`: the positive part of an affine function

Proofs of the two frozen statements of [INC-P008, Lemma `lem:positive-part`].

This module imports only what the frozen statements import: with more of Mathlib in scope (inner
product spaces), the instance `NormedSpace ℝ ℝ` of the Bochner integral is found through `RCLike`,
and the elaborated type would no longer be syntactically the frozen one.

## Main statements

* `pos_part_sub`: [INC-P008, Lemma `lem:positive-part`(a)].
* `pos_part_expectation`: [INC-P008, Lemma `lem:positive-part`(b)], the `L¹`-stability of the
  positive part `x ↦ (δ - D x)_+`.
-/

@[expose] public section

open MeasureTheory

namespace Incognita.P008

/-- [INC-P008, Lemma `lem:positive-part`(a)] For all `a, b ∈ ℝ`, `a_+ - b_+ ≤ (a - b)_+` and
`|a_+ - b_+| ≤ |a - b|` (Mathlib's `max_sub_max_le_max` and `abs_max_sub_max_le_abs`). -/
theorem pos_part_sub (a b : ℝ) :
    max a 0 - max b 0 ≤ max (a - b) 0 ∧ |max a 0 - max b 0| ≤ |a - b| := by
  refine ⟨(max_sub_max_le_max a 0 b 0).trans_eq ?_, abs_max_sub_max_le_abs a b 0⟩
  rw [sub_self]

/-- [INC-P008, Lemma `lem:positive-part`(b)] For all `δ ∈ ℝ`, `D ≥ 0` and every integrable real
random variable `N`, `|E[(δ - D N)_+] - (δ - D E[N])_+| ≤ D E[|N - E[N]|]`: integrate the pointwise
bound `|(δ - D N)_+ - (δ - D E[N])_+| ≤ D |N - E[N]|` of item (a). -/
theorem pos_part_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : Integrable N μ) (δ : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    |(∫ ω, max (δ - D * N ω) 0 ∂μ) - max (δ - D * ∫ ω, N ω ∂μ) 0| ≤
      D * ∫ ω, |N ω - ∫ ω', N ω' ∂μ| ∂μ := by
  set m := ∫ ω, N ω ∂μ
  have h1 : Integrable (fun ω ↦ max (δ - D * N ω) 0) μ :=
    ((integrable_const δ).sub (hN.const_mul D)).sup (integrable_const 0)
  have h2 : Integrable (fun ω ↦ D * |N ω - m|) μ :=
    ((hN.sub (integrable_const m)).norm).const_mul D
  calc |(∫ ω, max (δ - D * N ω) 0 ∂μ) - max (δ - D * m) 0|
      = |∫ ω, (max (δ - D * N ω) 0 - max (δ - D * m) 0) ∂μ| := by
        rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ω, |max (δ - D * N ω) 0 - max (δ - D * m) 0| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, D * |N ω - m| ∂μ := by
        refine integral_mono (h1.sub (integrable_const _)).abs h2 fun ω ↦ ?_
        calc |max (δ - D * N ω) 0 - max (δ - D * m) 0|
            ≤ |(δ - D * N ω) - (δ - D * m)| := abs_max_sub_max_le_abs _ _ _
          _ = |D * (m - N ω)| := by ring_nf
          _ = D * |N ω - m| := by rw [abs_mul, abs_of_nonneg hD, abs_sub_comm]
    _ = D * ∫ ω, |N ω - m| ∂μ := integral_const_mul D _

end Incognita.P008
