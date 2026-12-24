/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Bertrand's series

`Real.summable_inv_mul_log_rpow`: `∑ₙ 1 / (n (log n)^p)` converges for `p > 1`, by Cauchy's
condensation test, as Mathlib's `Real.summable_nat_rpow_inv`.
-/

@[expose] public section

open Filter

namespace Real

/-- **Bertrand's series**: `∑ₙ 1 / (n (log n)^p)` converges for `p > 1`. -/
lemma summable_inv_mul_log_rpow {p : ℝ} (hp : 1 < p) :
    Summable fun n : ℕ ↦ ((n : ℝ) * log n ^ p)⁻¹ := by
  rw [← summable_condensed_iff_of_eventually_nonneg]
  · refine ((summable_nat_rpow_inv.2 hp).mul_left (log 2 ^ p)⁻¹).congr fun k ↦ ?_
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow,
      mul_rpow (Nat.cast_nonneg k) (log_nonneg one_le_two), mul_inv, mul_inv]
    field_simp
  · exact .of_forall fun n ↦ inv_nonneg.2
      (mul_nonneg (Nat.cast_nonneg n) (rpow_nonneg (log_natCast_nonneg n) p))
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
    have hlog : 0 < log (k : ℝ) := log_pos hk1
    push_cast
    gcongr <;> linarith

end Real
