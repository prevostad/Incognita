/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.LowerThresholds

/-! # P009, `thm:price`(i), (ii): the conditions on `T`

The real analysis of the proof of [INC-P009, Theorem `thm:price`(i), (ii)], in the variable
`L = log T`.

* `eventually_budget_mem_Icc`: the size of the budget `log t + c log log t + b` of a class, `c < 0`,
  and of `√β e^{-β}` for this budget `β`; also used for `thm:sc`.
* `eventually_loss_ge`: a loss of order `L^q` exceeds a class constant of order `L^p`, `p < q`, and
  any multiple of `log L` (the paper's (C2)).
* `eventually_price_explosion_gt`: the cost given by `lem:explosion` exceeds the class bound at the
  gap `1 / (4 e² L²)` (the paper's (C4)).
* `eventually_price_threshold_le`: the threshold `n₂` of the explosion is small against `√T` (the
  paper's (C3)).
-/

@[expose] public section

open Set Filter

namespace Incognita.P009

/-- The budget `β = log t + c log log t + b` of a class with `c < 0`, at the rounds `t` with
`log t ∈ [L / 2, L]`: for `L` large, `β ∈ [L / 4, L]`, and `√β e^{-β}` is at least of order
`L^{-c + 1/2} / t`. -/
lemma eventually_budget_mem_Icc {c b : ℝ} (hc : c < 0) (hb : 0 ≤ b) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℕ, Real.log t ∈ Icc (L / 2) L →
      Real.log t + c * Real.log (Real.log t) + b ∈ Icc (L / 4) L ∧
      1 / 2 * (Real.exp (-b) * (1 / 2) ^ (-c)) * L ^ (-c + 1 / 2) ≤
        t * (√(Real.log t + c * Real.log (Real.log t) + b) *
          Real.exp (-(Real.log t + c * Real.log (Real.log t) + b))) := by
  have hlog := Real.isLittleO_log_id_atTop.bound (div_pos one_pos (by linarith : 0 < 4 * (-c)))
  filter_upwards [eventually_ge_atTop 2, hlog,
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const two_pos)).eventually_ge_atTop
      (b / (-c))] with L hL hlog1 hlog2 t ht
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < Real.log t := by linarith [ht.1]
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hl0)
  obtain ⟨β, hβ⟩ : ∃ β, Real.log t + c * Real.log (Real.log t) + b = β := ⟨_, rfl⟩
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), id, Real.norm_of_nonneg hL0.le,
    div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)] at hlog1
  simp only [Function.comp_apply, id, div_le_iff₀ (by linarith : 0 < -c)] at hlog2
  have h2 : Real.log (L / 2) ≤ Real.log (Real.log t) := Real.log_le_log (by linarith) ht.1
  have h3 : Real.log (Real.log t) ≤ Real.log L := Real.log_le_log hl0 ht.2
  have hβ1 : L / 4 ≤ β := by nlinarith [ht.1]
  have h6 : 1 / 2 * L ^ (1 / 2 : ℝ) ≤ √β := by
    rw [← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hL0.le]
    linarith
  have h7 : Real.exp (-b) * ((1 / 2) ^ (-c) * L ^ (-c)) ≤ t * Real.exp (-β) := by
    have e1 : t * Real.exp (-β) = Real.exp (-b) * Real.log t ^ (-c) := by
      rw [Real.rpow_def_of_pos hl0, ← Real.exp_add]
      nth_rw 1 [← Real.exp_log ht0]
      rw [← Real.exp_add, ← hβ]
      congr 1; ring
    rw [e1, ← Real.mul_rpow (by norm_num) hL0.le]
    gcongr <;> linarith [ht.1]
  rw [hβ]
  refine ⟨⟨hβ1, by nlinarith [ht.2]⟩, ?_⟩
  calc 1 / 2 * (Real.exp (-b) * (1 / 2) ^ (-c)) * L ^ (-c + 1 / 2)
      = (1 / 2 * L ^ (1 / 2 : ℝ)) * (Real.exp (-b) * ((1 / 2) ^ (-c) * L ^ (-c))) := by
        rw [Real.rpow_add hL0]; ring
    _ ≤ √β * (t * Real.exp (-β)) := by gcongr
    _ = t * (√β * Real.exp (-β)) := by ring

/-- A power `L^q` dominates `C L^p + M log L + D` for `p < q` and `0 < q`: the condition (C2) of
[INC-P009, proof of Theorem `thm:price`]. -/
lemma eventually_loss_ge {p q A : ℝ} (hq : 0 < q) (hpq : p < q) (hA : 0 < A) (C M D : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * L ^ p + M * Real.log L + D ≤ A * L ^ q := by
  have hconst : ∀ {s : ℝ}, 0 < s → ∀ d : ℝ, (fun _ : ℝ ↦ d) =o[atTop] fun L : ℝ ↦ L ^ s :=
    fun hs d ↦ Asymptotics.isLittleO_const_left.2 (Or.inr
      (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hs)))
  have h0 : (fun L : ℝ ↦ L ^ p) =o[atTop] fun L ↦ L ^ q := by
    refine ((Asymptotics.isBigO_refl (fun L : ℝ ↦ L ^ p) atTop).mul_isLittleO
      (hconst (sub_pos.2 hpq) 1)).congr' (.of_forall fun L ↦ mul_one _) ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [← Real.rpow_add hL, add_sub_cancel]
  have h := ((h0.const_mul_left C).add ((isLittleO_log_rpow_atTop hq).const_mul_left M)).add
    (hconst hq D)
  filter_upwards [h.bound hA, eventually_ge_atTop 0] with L hL hL0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 q)] at hL
  exact (le_abs_self _).trans hL

/-- The condition (C4) [INC-P009, proof of Theorem `thm:price`]: for `L = log T` large, the cost of
the arm `1` given by `lem:explosion` exceeds the bound `L + C L^{2p} + k` of the class when its
minimum is at least `min {e⁻¹ L^M, √T}` with `M ≥ 2p + 8`. `c` is the paper's `c_X`. -/
lemma eventually_price_explosion_gt {a c p : ℝ} (ha : 0 < a) (hc : 0 < c) (hp : 0 ≤ p) (C k : ℝ)
    {M : ℕ} (hM : 2 * p + 8 ≤ M) :
    ∀ᶠ L : ℝ in atTop, L + C * L ^ (2 * p) + k <
      c / (16 * Real.exp 4 * ((⌊Real.logb 2 (a * L ^ 4)⌋₊ : ℝ) + 1) ^ 4) * L ^ (-7 / 2 : ℝ) *
        min (Real.exp (-1) * L ^ M) √(Real.exp L) := by
  obtain ⟨c', hc'⟩ : ∃ c', c / (16 * Real.exp 4) = c' := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [← hc']; positivity
  filter_upwards [eventually_ge_atTop 1, eventually_dyadic_pow_le ha 4,
    eventually_loss_ge (by linarith) (by linarith : 2 * p < 2 * p + 2) one_pos C 0 k,
    eventually_gt_atTop (2 / (c' * Real.exp (-1))),
    BatchedBandits.eventually_mul_rpow_add_one_le_exp (2 / c') (2 * p + 7) one_half_pos]
    with L h1 hJ hCk h2 h3
  have hL0 : 0 < L := by linarith
  have hJ0 : 0 < ((⌊Real.logb 2 (a * L ^ 4)⌋₊ : ℝ) + 1) ^ 4 := by positivity
  rw [← div_div, hc']
  generalize ((⌊Real.logb 2 (a * L ^ 4)⌋₊ : ℝ) + 1) ^ 4 = J at hJ hJ0
  have h4 : L + C * L ^ (2 * p) + k ≤ 2 * L ^ (2 * p + 2) := by
    linarith [Real.self_le_rpow_of_one_le h1 (by linarith : 1 ≤ 2 * p + 2)]
  have h5 : c' / L * (L ^ 4)⁻¹ ≤ c' / J * L ^ (-7 / 2 : ℝ) := by
    have : (L ^ 4)⁻¹ ≤ L ^ (-7 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hL0.le]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    gcongr
  have h6 : L ^ (2 * p + 7) = L ^ (2 * p + 2) * L ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]; congr 1; push_cast; ring
  refine h4.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right h5 (by positivity)))
  rw [show c' / L * (L ^ 4)⁻¹ = c' / L ^ 5 by field_simp, div_mul_eq_mul_div,
    lt_div_iff₀ (by positivity), mul_assoc, ← h6, ← Real.exp_half]
  rcases min_choice (Real.exp (-1) * L ^ M) (Real.exp (L / 2)) with h | h <;> rw [h]
  · have h7 : L ^ (2 * p + 7) * L ≤ L ^ M := by
      rw [← Real.rpow_add_one hL0.ne', ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    rw [div_lt_iff₀ (by positivity)] at h2
    calc 2 * L ^ (2 * p + 7) < L * (c' * Real.exp (-1)) * L ^ (2 * p + 7) := by gcongr
      _ = c' * (Real.exp (-1) * (L ^ (2 * p + 7) * L)) := by ring
      _ ≤ _ := by gcongr
  · rw [div_mul_eq_mul_div, div_le_iff₀ hc'0, one_div_mul_eq_div] at h3
    nlinarith

/-- The condition (C3) [INC-P009, proof of Theorem `thm:price`], with `√T = e^{L / 2}`. -/
lemma eventually_price_threshold_le {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (C k : ℝ) :
    ∀ᶠ L : ℝ in atTop, 4 * (a * L ^ 4 + 1) * (L + C * L ^ p + k) ≤ Real.exp (L / 2) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_loss_ge (by linarith) (by linarith : p < p + 2) one_pos C 0 k,
    BatchedBandits.eventually_mul_rpow_add_one_le_exp (8 * (a + 1)) (p + 6) one_half_pos]
    with L h1 hCk h2
  have hL0 : 0 < L := by linarith
  have h3 : a * L ^ 4 + 1 ≤ (a + 1) * L ^ 4 := by linarith [one_le_pow₀ h1 (n := 4)]
  have h4 : L + C * L ^ p + k ≤ 2 * L ^ (p + 2) := by
    linarith [Real.self_le_rpow_of_one_le h1 (by linarith : 1 ≤ p + 2)]
  have h5 : L ^ (p + 6) = L ^ 4 * L ^ (p + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]; congr 1; push_cast; ring
  rw [one_div_mul_eq_div, h5] at h2
  calc _ ≤ 4 * (a * L ^ 4 + 1) * (2 * L ^ (p + 2)) := by gcongr
    _ ≤ 4 * ((a + 1) * L ^ 4) * (2 * L ^ (p + 2)) := by gcongr
    _ ≤ _ := by linarith

end Incognita.P009
