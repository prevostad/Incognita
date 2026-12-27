/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P008.ChangeOfMeasure

/-! # Logarithmic pulls are consistent

`tendsto_integral_onlineCount_div_rpow_of_limsup_le`: if `limsup_T E[N_k(T)] / log T` is finite,
then `E[N_k(T)] = o(T^p)` for every `p > 0`. It is the last step of the proofs that a learner with a
first-order upper bound is consistent: [INC-P002, Corollary `cor:optimal`] and [INC-P013,
Corollaries `cor:exact` and `cor:optimal`]. The laws of the game are any probability measures, so
the sizes of the source samples may be random.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal Topology

namespace Incognita.TransferBandits

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- If `limsup_T E[N_k(T)] / log T ≤ C < ∞`, then `E[N_k(T)] / T ^ p → 0` for every `p > 0`. -/
lemma tendsto_integral_onlineCount_div_rpow_of_limsup_le (k : α)
    (Q : (T : ℕ) → Measure (Source α × (Fin T → α × ℝ))) [∀ T, IsProbabilityMeasure (Q T)]
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : limsup (fun T : ℕ ↦ (∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(Q T)) /
      ENNReal.ofReal (Real.log T)) atTop ≤ C) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun T : ℕ ↦ (∫ x, (onlineCount k x.2 : ℝ) ∂(Q T)) / (T : ℝ) ^ p) atTop (𝓝 0) := by
  have hB : C < ENNReal.ofReal (C.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hC]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)
  have hlim : Tendsto (fun T : ℕ ↦ (C.toReal + 1) * (Real.log T / (T : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (C.toReal + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun T ↦ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)) ?_
  filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt hB), eventually_ge_atTop 3] with T hT hT3
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  rw [P008.lintegral_onlineCount_eq_ofReal, ← ENNReal.ofReal_div_of_pos hlog,
    ENNReal.ofReal_lt_ofReal_iff'] at hT
  rw [← mul_div_assoc]
  gcongr
  exact ((div_lt_iff₀ hlog).1 hT.1).le

end Incognita.TransferBandits
