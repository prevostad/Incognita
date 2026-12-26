/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:constants`: the constants at a rank

Proof of the frozen statement `Incognita.Statements.P015.rank_constants` [INC-P015, Lemma
`lem:constants`]. The asymptotic relations are limits of quotients by `log t_ℓ`:
`tendsto_log_mul_t_succ_div_log_t` and `tendsto_ceiling_div_log_t`. The other lemmas of the upper
bound use the same two limits.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

variable {K : ℕ} {x : ℝ} {g : Grid K}

/-- `log(a t_{ℓ+1}) / log t_ℓ → x` for every constant `a > 0` (for `a = 1` it is
`Incognita.P011.tendsto_log_t_succ_div`). -/
lemma tendsto_log_mul_t_succ_div_log_t (hg : Tendsto g.ratio atTop (𝓝 x)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ℓ ↦ Real.log (a * g.t (ℓ + 1)) / Real.log (g.t ℓ)) atTop (𝓝 x) := by
  have h := (g.tendsto_logEnd_atTop.const_div_atTop (Real.log a)).add
    ((tendsto_add_atTop_iff_nat 1).2 hg)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have h1 := g.logEnd_succ_eq hℓ
  rw [Real.log_mul ha.ne' (g.t_pos (by omega)).ne', add_div]
  exact congrArg _ ((eq_div_iff (g.logEnd_pos hℓ).ne').2 h1.symm)

/-- `R_ℓ / log t_ℓ → κ x²`. -/
lemma tendsto_ceiling_div_log_t (hg : Tendsto g.ratio atTop (𝓝 x)) (w : ℝ) :
    Tendsto (fun ℓ ↦ NAP.ceiling g w ℓ / Real.log (g.t ℓ)) atTop (𝓝 ((1 + w / 4) * x ^ 2)) := by
  have h := (hg.const_mul (1 + w / 4)).mul (tendsto_log_mul_t_succ_div_log_t hg two_pos)
  rw [mul_assoc, ← sq] at h
  exact h.congr fun ℓ ↦ by rw [NAP.ceiling, mul_div_assoc]

/-- The error of a limit of quotients is `o(log t_ℓ)`: `|u - c L| = |u / L - c| L`. -/
lemma abs_sub_mul_log_t {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u c : ℝ) :
    |u - c * Real.log (g.t ℓ)| = |u / Real.log (g.t ℓ) - c| * Real.log (g.t ℓ) := by
  have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
  nth_rw 3 [← abs_of_pos hL]
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hL.ne']

/-- [INC-P015, Lemma `lem:constants`] The constants at a rank. -/
theorem rank_constants {K : ℕ} (_hK : 2 ≤ K) {x : ℝ}
    (hx : 1 < x) (g : Grid K) (hg : Tendsto g.ratio atTop (nhds x)) {b w : ℝ}
    (hw : w ∈ Set.Ioc 0 1) (hb : (1 + w) * x ≤ b) :
    w * x / 8 ≤ (1 + w / 4) * x - NAP.driftRate x b w - x ∧
    NAP.driftRate x b w < (1 + w / 4) * (1 - 1 / b) * x ^ 2 ∧
    (1 + w) * (1 + w / 4) * x ^ 2 ≤ b * (1 + w / 4) * x ∧
    (1 + w / 4) * x ^ 2 + b * NAP.driftRate x b w < (1 + w) * x ^ 2 ∧
    (1 + w / 4) * x ^ 2 + b * NAP.driftRate x b w = (1 + 3 * w / 8) * x ^ 2 ∧
    (∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∀ ℓ, 1 ≤ ℓ →
      |NAP.ceiling g w ℓ - (1 + w / 4) * x ^ 2 * Real.log (g.t ℓ)| ≤ δ ℓ * Real.log (g.t ℓ) ∧
      |Real.log (g.t (ℓ + 1)) - x * Real.log (g.t ℓ)| ≤ δ ℓ * Real.log (g.t ℓ)) ∧
    ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ → Real.log (g.t (ℓ + 1)) ≤
      NAP.ceiling g w ℓ - NAP.driftRate x b w * Real.log (g.t ℓ) := by
  obtain ⟨hw0, hw1⟩ := hw
  have hx0 : 0 < x := by linarith
  have hwx : 0 < w * x := mul_pos hw0 hx0
  have hxb : x < b := by linarith
  have hb0 : 0 < b := by linarith
  have hγb : b * NAP.driftRate x b w = w * x ^ 2 / 8 := by
    rw [NAP.driftRate]
    field_simp
  have hγ : NAP.driftRate x b w ≤ w * x / 8 := by
    rw [NAP.driftRate, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hwx2 : 0 < w * x ^ 2 := by positivity
  have h1 : w * x / 8 ≤ (1 + w / 4) * x - NAP.driftRate x b w - x := by linarith
  have h5 : (1 + w / 4) * x ^ 2 + b * NAP.driftRate x b w = (1 + 3 * w / 8) * x ^ 2 := by
    rw [hγb]
    ring
  have hR := tendsto_ceiling_div_log_t hg w
  have hS := tendsto_log_mul_t_succ_div_log_t hg one_pos
  simp only [one_mul] at hS
  refine ⟨h1, ?_, ?_, by rw [hγb]; linarith, h5, ⟨fun ℓ ↦
    |NAP.ceiling g w ℓ / Real.log (g.t ℓ) - (1 + w / 4) * x ^ 2| +
      |Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ) - x|, ?_, fun ℓ hℓ ↦ ?_⟩, ?_⟩
  · refine lt_of_mul_lt_mul_left ?_ hb0.le
    have h2 : b * ((1 + w / 4) * (1 - 1 / b) * x ^ 2) = (1 + w / 4) * (b - 1) * x ^ 2 := by
      field_simp
    rw [hγb, h2, mul_div_right_comm]
    gcongr
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (1 + w / 4) * x)]
  · have h := (hR.sub_const ((1 + w / 4) * x ^ 2)).abs.add (hS.sub_const x).abs
    rwa [sub_self, sub_self, abs_zero, add_zero] at h
  · have hL : 0 ≤ Real.log (g.t ℓ) := g.logEnd_nonneg ℓ
    exact ⟨(abs_sub_mul_log_t hℓ _ _).le.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hL),
      (abs_sub_mul_log_t hℓ _ _).le.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hL)⟩
  · have hlt : x < (1 + w / 4) * x ^ 2 - NAP.driftRate x b w := by
      nlinarith [mul_pos (mul_pos hx0 (sub_pos.2 hx)) (by linarith : 0 < 1 + w / 4)]
    obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 (hS.eventually_lt (hR.sub_const _) hlt)
    refine ⟨max ℓ₀ 1, fun ℓ hℓ ↦ ?_⟩
    have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos (le_of_max_le_right hℓ)
    have h := mul_le_mul_of_nonneg_right (hℓ₀ ℓ (le_of_max_le_left hℓ)).le hL.le
    rwa [sub_mul, div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne'] at h

end Incognita.P015
