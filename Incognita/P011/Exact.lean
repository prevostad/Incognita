/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Profile

/-! # P011, `lem:exact`: exact continuations are eventually exact grids of `𝒢_x`

[INC-P011, Lemma `lem:exact`]: for `x > 1` and a prefix `p`, the exact continuation `E_x(p)` is a
grid that extends `p`; after the prefix, `t_ℓ < t_(ℓ+1)` and
`x ≤ log t_(ℓ+1) / log t_ℓ ≤ x + log 2 / log t_ℓ`; it is an eventually exact grid of `𝒢_x`.

## Main statements

* `Incognita.P011.ceil_rpow_bounds`: one exact step `n ↦ ⌈n ^ x⌉` from `n ≥ 2` (Step 1).
* `Incognita.P011.exactSeq_strictMono`: the exact continuation increases strictly.
* `Incognita.P011.exact_continuation`: the frozen statement
  `Incognita.Statements.P011.exact_continuation`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Incognita.P011

open Incognita.BatchedBandits

/-- [INC-P011, proof of Lemma `lem:exact`, Step 1] One exact step from an integer `n ≥ 2`, for
`x > 1`: `n < ⌈n ^ x⌉` and `x ≤ log ⌈n ^ x⌉ / log n ≤ x + log 2 / log n`, since
`n ^ x ≤ ⌈n ^ x⌉ < n ^ x + 1 ≤ 2 n ^ x`. -/
lemma ceil_rpow_bounds {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 1 < x) :
    n < ⌈(n : ℝ) ^ x⌉₊ ∧
      x ≤ Real.log (⌈(n : ℝ) ^ x⌉₊ : ℕ) / Real.log n ∧
      Real.log (⌈(n : ℝ) ^ x⌉₊ : ℕ) / Real.log n ≤ x + Real.log 2 / Real.log n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := one_pos.trans hn1
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hy1 : (n : ℝ) < (n : ℝ) ^ x := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hn1 hx
  have hy0 : 0 < (n : ℝ) ^ x := Real.rpow_pos_of_pos hn0 x
  have hle : (n : ℝ) ^ x ≤ (⌈(n : ℝ) ^ x⌉₊ : ℕ) := Nat.le_ceil _
  have hlt : ((⌈(n : ℝ) ^ x⌉₊ : ℕ) : ℝ) < (n : ℝ) ^ x + 1 := Nat.ceil_lt_add_one hy0.le
  have hlogy : Real.log ((n : ℝ) ^ x) = x * Real.log n := Real.log_rpow hn0 x
  refine ⟨by exact_mod_cast hy1.trans_le hle, ?_, ?_⟩
  · rw [le_div_iff₀ hlog, ← hlogy]
    exact Real.log_le_log hy0 hle
  · rw [div_le_iff₀ hlog, add_mul, div_mul_cancel₀ _ hlog.ne']
    calc Real.log (⌈(n : ℝ) ^ x⌉₊ : ℕ) ≤ Real.log (2 * (n : ℝ) ^ x) :=
          Real.log_le_log (hy0.trans_le hle) (by linarith)
      _ = x * Real.log n + Real.log 2 := by
          rw [Real.log_mul two_ne_zero hy0.ne', hlogy]
          ring

variable {K : ℕ}

/-- The exact continuation of a prefix is at least `2` from the index `1` on, for `x > 1`. -/
lemma two_le_exactSeq (p : GridPrefix K) {x : ℝ} (hx : 1 < x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    2 ≤ p.exactSeq x ℓ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    rw [p.exactSeq_of_le x le_rfl p.one_le_len]
    exact (le_max_left 2 K).trans p.le_t_one
  | succ ℓ hℓ ih =>
    by_cases hlen : ℓ + 1 ≤ p.len
    · rw [p.exactSeq_of_le x (by omega) hlen]
      have := p.lt_succ ℓ hℓ (by omega)
      rw [p.exactSeq_of_le x hℓ (by omega)] at ih
      omega
    · rw [p.exactSeq_succ_of_le x (by omega)]
      exact ih.trans (ceil_rpow_bounds ih hx).1.le

/-- The exact continuation of a prefix increases strictly, for `x > 1`. -/
lemma exactSeq_strictMono (p : GridPrefix K) {x : ℝ} (hx : 1 < x) : StrictMono (p.exactSeq x) := by
  refine strictMono_nat_of_lt_succ fun ℓ ↦ ?_
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have := two_le_exactSeq p hx le_rfl
    change p.exactSeq x 0 < p.exactSeq x 1
    rw [GridPrefix.exactSeq_zero]
    omega
  · by_cases hlen : ℓ + 1 ≤ p.len
    · rw [p.exactSeq_of_le x hℓ (by omega), p.exactSeq_of_le x (by omega) hlen]
      exact p.lt_succ ℓ hℓ (by omega)
    · rw [p.exactSeq_succ_of_le x (by omega)]
      exact (ceil_rpow_bounds (two_le_exactSeq p hx hℓ) hx).1

/-- [INC-P011, Lemma `lem:exact`] Let `x > 1` and `p = (t_1, …, t_m)` a prefix. Then the exact
continuation `E_x(p)` is a grid that extends `p`, and, for every `ℓ ≥ m`, `t_ℓ < t_(ℓ+1)` and
`x ≤ log t_(ℓ+1) / log t_ℓ ≤ x + log 2 / log t_ℓ`. In particular `E_x(p)` is an eventually exact
grid of `𝒢_x`. -/
theorem exact_continuation {K : ℕ} {x : ℝ} (hx : 1 < x)
    (p : Incognita.BatchedBandits.GridPrefix K) :
    ∃ g : Incognita.BatchedBandits.Grid K, g.t = p.exactSeq x ∧ g.Extends p ∧
      (∀ ℓ, p.len ≤ ℓ → g.t ℓ < g.t (ℓ + 1) ∧
        x ≤ Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ) ∧
        Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ) ≤ x + Real.log 2 / Real.log (g.t ℓ)) ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ g.IsEventuallyExact x := by
  let g : Grid K :=
    { t := p.exactSeq x
      t_zero := rfl
      strictMono := exactSeq_strictMono p hx
      le_t_one := by rw [p.exactSeq_of_le x le_rfl p.one_le_len]; exact p.le_t_one }
  have hstep : ∀ ℓ, p.len ≤ ℓ → g.t ℓ < g.t (ℓ + 1) ∧
      x ≤ Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ) ∧
      Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ) ≤ x + Real.log 2 / Real.log (g.t ℓ) := by
    intro ℓ hℓ
    change p.exactSeq x ℓ < p.exactSeq x (ℓ + 1) ∧ _
    simp only [g]
    rw [p.exactSeq_succ_of_le x hℓ]
    exact ceil_rpow_bounds (two_le_exactSeq p hx (p.one_le_len.trans hℓ)) hx
  refine ⟨g, rfl, fun j hj hjm ↦ p.exactSeq_of_le x hj hjm, hstep, ?_,
    ⟨p.len, fun ℓ hℓ ↦ p.exactSeq_succ_of_le x hℓ⟩⟩
  -- the ratios: `x ≤ x_(ℓ+1) ≤ x + log 2 / log t_ℓ` after the prefix, and `log t_ℓ → ∞`
  have hup : Tendsto (fun ℓ ↦ x + Real.log 2 / g.logEnd (ℓ - 1)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (g.tendsto_logEnd_atTop.comp (tendsto_sub_atTop_nat 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (p.len + 1)] with ℓ hℓ
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
    rw [g.ratio_of_two_le (by have := p.one_le_len; omega)]
    exact (hstep ℓ' (by omega)).2.1
  · filter_upwards [eventually_ge_atTop (p.len + 1)] with ℓ hℓ
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
    rw [g.ratio_of_two_le (by have := p.one_le_len; omega)]
    exact (hstep ℓ' (by omega)).2.2

end Incognita.P011
