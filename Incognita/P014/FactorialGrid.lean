/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Incognita.BatchedBandits.Grid

/-! # P014: the grid `t_{ℓ+1} = t_ℓ ^ (ℓ + 1)`

The example of a grid after [INC-P014, Corollary `cor:infinite`]: `t_1 = max 3 K` and
`t_{ℓ+1} = t_ℓ ^ (ℓ + 1)`, that is `t_ℓ = t_1 ^ ℓ!`. The lemmas are for any grid with this recursion
and `t_1 ≥ 3`; the grid `Incognita.P014.factorialGrid` of the witnesses is the case of two arms.

* `log_t_succ_of_pow`, `le_log_t_of_pow`, `log_t_add_two_le_of_pow`: `log t_{ℓ+1} = (ℓ+1) log t_ℓ`,
  `log t_ℓ ≥ ℓ` and `log t_{ℓ+2} ≤ 6 (log t_ℓ) ^ 3`;
* `infinite_ratio_hypotheses_of_pow`: the three hypotheses of the corollary;
* `infinite_ratio_example`: the frozen statement `Incognita.Statements.P014.infinite_ratio_example`.
-/

@[expose] public section

open Filter
open Incognita.BatchedBandits

namespace Incognita.P014

variable {K : ℕ} {g : Grid K}

lemma log_t_succ_of_pow (hg : ∀ ℓ, 1 ≤ ℓ → g.t (ℓ + 1) = g.t ℓ ^ (ℓ + 1)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.log (g.t (ℓ + 1)) = (ℓ + 1) * Real.log (g.t ℓ) := by
  rw [hg ℓ hℓ, Nat.cast_pow, Real.log_pow]
  push_cast
  ring

/-- `log t_ℓ ≥ ℓ`, by induction from `log 3 ≥ 1`. -/
lemma le_log_t_of_pow (h1 : 3 ≤ g.t 1) (hg : ∀ ℓ, 1 ≤ ℓ → g.t (ℓ + 1) = g.t ℓ ^ (ℓ + 1)) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) : (ℓ : ℝ) ≤ Real.log (g.t ℓ) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    have h3 : (3 : ℝ) ≤ g.t 1 := by exact_mod_cast h1
    rw [Nat.cast_one, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  | succ ℓ hℓ ih =>
    have h2 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    rw [log_t_succ_of_pow hg hℓ]
    push_cast
    nlinarith

/-- `log t_{ℓ+2} ≤ 6 (log t_ℓ) ^ 3`. -/
lemma log_t_add_two_le_of_pow (h1 : 3 ≤ g.t 1)
    (hg : ∀ ℓ, 1 ≤ ℓ → g.t (ℓ + 1) = g.t ℓ ^ (ℓ + 1)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.log (g.t (ℓ + 2)) ≤ 6 * Real.log (g.t ℓ) ^ 3 := by
  have h2 := le_log_t_of_pow h1 hg hℓ
  have h3 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [log_t_succ_of_pow hg (show 1 ≤ ℓ + 1 by omega), log_t_succ_of_pow hg hℓ]
  set L := Real.log (g.t ℓ)
  push_cast
  have h4 : ((ℓ : ℝ) + 1 + 1) * (ℓ + 1) ≤ 6 * L ^ 2 := by nlinarith
  calc ((ℓ : ℝ) + 1 + 1) * ((ℓ + 1) * L) = ((ℓ : ℝ) + 1 + 1) * (ℓ + 1) * L := by ring
    _ ≤ 6 * L ^ 2 * L := mul_le_mul_of_nonneg_right h4 (by linarith)
    _ = 6 * L ^ 3 := by ring

/-- A grid with `t_1 ≥ 3` and `t_{ℓ+1} = t_ℓ ^ (ℓ + 1)` satisfies the hypotheses of [INC-P014,
Corollary `cor:infinite`]: `x_ℓ → ∞`, `B_ℓ / log t_{ℓ+2} → ∞` and
`log log t_{ℓ+2} / log t_ℓ → 0`. -/
lemma infinite_ratio_hypotheses_of_pow (h1 : 3 ≤ g.t 1)
    (hg : ∀ ℓ, 1 ≤ ℓ → g.t (ℓ + 1) = g.t ℓ ^ (ℓ + 1)) :
    Tendsto g.ratio atTop atTop ∧
      Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop ∧
      Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop (nhds 0) := by
  have hL : Tendsto (fun ℓ ↦ Real.log (g.t ℓ)) atTop atTop := g.tendsto_logEnd_atTop
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_natCast_atTop_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ by omega)
    have hpos : 0 < Real.log (g.t m) := g.logEnd_pos (by omega)
    rw [g.ratio_of_two_le hℓ, Nat.add_sub_cancel, Grid.logEnd, Grid.logEnd,
      log_t_succ_of_pow hg (by omega), mul_div_cancel_right₀ _ hpos.ne']
    push_cast
    ring
  · -- `B_ℓ / log t_{ℓ+2} ≥ t_ℓ / (12 (log t_ℓ) ^ 3)`
    have h := ((Real.tendsto_exp_div_pow_atTop 3).comp hL).const_mul_atTop
      (show (0 : ℝ) < 1 / 12 by norm_num)
    refine tendsto_atTop_mono' _ ?_ h
    filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ by omega)
    have ht : (0 : ℝ) < g.t (m + 1) := by exact_mod_cast g.t_pos (show 1 ≤ m + 1 by omega)
    have hpos : 0 < Real.log (g.t (m + 1)) := g.logEnd_pos (by omega)
    have hpos' : 0 < Real.log (g.t (m + 1 + 2)) := g.logEnd_pos (by omega)
    have h2 : 2 * (g.t m : ℝ) ≤ g.t (m + 1) := by
      have h3 : 2 ≤ g.t m := g.two_le_t (by omega)
      have h4 : 2 * g.t m ≤ g.t (m + 1) := by
        rw [hg m (by omega)]
        calc 2 * g.t m ≤ g.t m * g.t m := Nat.mul_le_mul_right _ h3
          _ = g.t m ^ 2 := (sq _).symm
          _ ≤ g.t m ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast h4
    simp only [Function.comp_apply, Real.exp_log ht, Nat.add_sub_cancel]
    calc 1 / 12 * ((g.t (m + 1) : ℝ) / Real.log (g.t (m + 1)) ^ 3)
        = (g.t (m + 1) : ℝ) / 2 / (6 * Real.log (g.t (m + 1)) ^ 3) := by
          field_simp
          norm_num
      _ ≤ (g.t (m + 1) : ℝ) / 2 / Real.log (g.t (m + 1 + 2)) :=
          div_le_div_of_nonneg_left (by positivity) hpos'
            (log_t_add_two_le_of_pow h1 hg (by omega))
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hpos'.le
  · -- `log log t_{ℓ+2} ≤ log 6 + 3 log log t_ℓ`
    have h2 : Tendsto (fun x : ℝ ↦ (Real.log 6 + 3 * Real.log x) / x) atTop (nhds 0) := by
      have h3 := (tendsto_const_nhds (x := Real.log 6)).div_atTop tendsto_id
      have h4 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul 3
      rw [mul_zero] at h4
      have h5 := h3.add h4
      rw [add_zero] at h5
      refine h5.congr fun x ↦ ?_
      simp only [id]
      ring
    refine squeeze_zero' ?_ ?_ (h2.comp hL)
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have h3 := le_log_t_of_pow h1 hg (show 1 ≤ ℓ + 2 by omega)
      push_cast at h3
      have h4 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      exact div_nonneg (Real.log_nonneg (by linarith)) (g.logEnd_nonneg ℓ)
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have hpos : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
      refine div_le_div_of_nonneg_right ?_ hpos.le
      calc Real.log (Real.log (g.t (ℓ + 2))) ≤ Real.log (6 * Real.log (g.t ℓ) ^ 3) :=
            Real.log_le_log (g.logEnd_pos (by omega)) (log_t_add_two_le_of_pow h1 hg hℓ)
        _ = Real.log 6 + 3 * Real.log (Real.log (g.t ℓ)) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            norm_num

/-- [INC-P014, Corollary `cor:infinite`, the example `t_1 := max(3, K)`,
`t_{ℓ+1} := t_ℓ^{ℓ+1}`] There is a grid with these ends, `t_ℓ = (max 3 K) ^ ℓ!`, and it satisfies
the three hypotheses of the corollary. That `K ≥ 2` is not used. -/
@[nolint unusedArguments]
theorem infinite_ratio_example {K : ℕ} (_hK : 2 ≤ K) :
    ∃ g : Grid K, g.t 1 = max 3 K ∧ (∀ ℓ, 1 ≤ ℓ → g.t (ℓ + 1) = g.t ℓ ^ (ℓ + 1)) ∧
      Tendsto g.ratio atTop atTop ∧
      Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop ∧
      Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop (nhds 0) := by
  have hs : 3 ≤ max 3 K := le_max_left 3 K
  let g : Grid K :=
    { t := fun ℓ ↦ if ℓ = 0 then 0 else max 3 K ^ Nat.factorial ℓ
      t_zero := rfl
      strictMono := strictMono_nat_of_lt_succ fun ℓ ↦ by
        rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
        · simp
        · simp only [show ℓ ≠ 0 by omega, show ℓ + 1 ≠ 0 by omega, ite_false]
          exact Nat.pow_lt_pow_right (by omega) ((Nat.factorial_lt hℓ).2 (by omega))
      le_t_one := by simp; omega }
  have ht (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : g.t ℓ = max 3 K ^ Nat.factorial ℓ := by
    simp [g, show ℓ ≠ 0 by omega]
  have h1 : g.t 1 = max 3 K := by simp [ht 1 le_rfl]
  have hg (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : g.t (ℓ + 1) = g.t ℓ ^ (ℓ + 1) := by
    rw [ht ℓ hℓ, ht _ (by omega), ← pow_mul, Nat.factorial_succ, mul_comm]
  exact ⟨g, h1, hg, infinite_ratio_hypotheses_of_pow (h1 ▸ hs) hg⟩

end Incognita.P014
