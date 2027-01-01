/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian

/-! # Hoeffding's inequality for a finite i.i.d. sample

`Incognita.measureReal_pi_sum_ge_le`: under the product of `n` copies of a law `P`, the mean of a
function `X` that is sub-Gaussian under `P` is at least `δ ≥ 0` with probability at most
`exp (-(δ² / (2 c)) n)`. This is Mathlib's `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` on the
space of the samples. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace Incognita

/-- **Hoeffding's inequality for an i.i.d. sample** of `n` points of law `P`, for a function `X`
that is `c`-sub-Gaussian under `P`. -/
lemma measureReal_pi_sum_ge_le {𝓨 : Type*} [MeasurableSpace 𝓨] {P : Measure 𝓨}
    [IsProbabilityMeasure P] {X : 𝓨 → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c P) (n : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {y | n * δ ≤ ∑ i, X (y i)} ≤
      Real.exp (-(δ ^ 2 / (2 * c) * n)) := by
  have hi (i : Fin n) : HasSubgaussianMGF (fun y : Fin n → 𝓨 ↦ X (y i)) c
      (Measure.pi fun _ : Fin n ↦ P) := by
    refine HasSubgaussianMGF.of_map (X := X) (Y := fun y : Fin n → 𝓨 ↦ y i)
      (measurable_pi_apply i).aemeasurable ?_
    rwa [(measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq]
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ)
    (iIndepFun_pi (μ := fun _ : Fin n ↦ P) (X := fun _ ↦ X) fun _ ↦ hX.aemeasurable)
    (c := fun _ ↦ c) (fun i _ ↦ hi i) (by positivity)).trans_eq ?_
  congr 1
  rcases eq_or_ne (n : ℝ) 0 with hn | hn
  · simp [hn]
  rcases eq_or_ne (c : ℝ) 0 with hc | hc
  · simp [hc]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast]
  field_simp

end Incognita
