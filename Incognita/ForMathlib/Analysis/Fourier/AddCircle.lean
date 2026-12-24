/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle

/-! # Parseval's identity for two functions on an interval

Mathlib's `hasSum_sq_fourierCoeffOn` is Parseval's identity for the norm of a square integrable
function on `(a, b]`. Here is its polarised form, for the inner product of two functions.

## Main statements

* `hasSum_conj_fourierCoeffOn_mul`: `∑_n conj(f̂ n) ĝ n = (b - a)⁻¹ ∫_a^b conj(f) g`.
-/

@[expose] public section

open MeasureTheory Set AddCircle

open scoped ComplexConjugate

/-- **Parseval's identity** for two functions `f, g` square integrable on `(a, b]`:
`∑_n conj(f̂ n) ĝ n = (b - a)⁻¹ ∫_a^b conj(f) g`. -/
lemma hasSum_conj_fourierCoeffOn_mul {a b : ℝ} {f g : ℝ → ℂ} (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) (hg : MemLp g 2 (volume.restrict (Ioc a b))) :
    HasSum (fun n ↦ conj (fourierCoeffOn hab f n) * fourierCoeffOn hab g n)
      ((b - a)⁻¹ • ∫ x in a..b, conj (f x) * g x) := by
  have := Fact.mk (by linarith : 0 < b - a)
  rw [← add_sub_cancel a b] at hf hg
  have hf' := hf.memLp_liftIoc.haarAddCircle
  have hg' := hg.memLp_liftIoc.haarAddCircle
  convert (fourierBasis (T := b - a)).hasSum_inner_mul_inner hf'.toLp hg'.toLp using 1
  · ext n
    rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
      fourierBasis_repr, fourierBasis_repr, fourierCoeff_congr_ae hf'.coeFn_toLp,
      fourierCoeff_congr_ae hg'.coeFn_toLp, fourierCoeff_liftIoc_eq, fourierCoeff_liftIoc_eq]
    simp only [add_sub_cancel]
  · rw [L2.inner_def]
    nth_rw 2 [← add_sub_cancel a b]
    rw [← AddCircle.integral_liftIoc_eq_intervalIntegral, ← AddCircle.integral_haarAddCircle]
    refine integral_congr_ae ?_
    filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply']
    rfl
