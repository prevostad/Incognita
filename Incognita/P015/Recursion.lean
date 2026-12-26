/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.NAPSchedule

/-! # P015: the limiting recursion and its perturbations

Proofs of the frozen statements `Incognita.Statements.P015.rec_fixed_point` and
`Incognita.Statements.P015.rec_converges` [INC-P015, Lemmas `lem:fixed-point` and `lem:recursion`].

* `le_of_growth`: a sequence that grows geometrically until it reaches a level `c`, and stays above
  `c` afterwards, is above `c` from a rank that depends only on its first value (Step 1 of the
  paper's proof).
* `le_of_contraction`: a sequence with `d_{k+1} ≤ χ d_k + ϱ`, `χ < 1`, and `d_0 ≤ 1` is at most
  `2 ϱ / (1 - χ)` from a rank that depends only on `χ` and `ϱ` (Step 2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits
open Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- [INC-P015, Lemma `lem:fixed-point`] The map `F` of the limiting recursion is affine with slope
`-x / β` around its fixed point `z⋆`, and `F(z) ≥ 1 / (4 x³)` for `z ≤ 1 / x²`. -/
theorem rec_fixed_point {x : ℝ} (hx : 1 < x) {β : ENNReal}
    (hβ : ENNReal.ofReal x < β) {w : ℝ} (hw : w ∈ Set.Icc 0 1)
    (hwβ : ENNReal.ofReal ((1 + w) * x) ≤ β) (z : ℝ) :
    NAP.recMap x β w z - NAP.recPoint x β w =
        -(ENNReal.ofReal x / β).toReal * (z - NAP.recPoint x β w) ∧
      (z ≤ 1 / x ^ 2 → 1 / (4 * x ^ 3) ≤ NAP.recMap x β w z) := by
  obtain ⟨hw0, hw1⟩ := hw
  have hx0 : 0 < x := by linarith
  unfold NAP.recMap NAP.recPoint
  split_ifs with h
  · subst h
    refine ⟨by simp, fun _ ↦ ?_⟩
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : (1 + w) * x ^ 2 ≤ 2 * x ^ 2 := by gcongr; linarith
    have h2 : x ^ 2 * 1 ≤ x ^ 2 * x := by gcongr
    nlinarith [pow_pos hx0 2]
  have hb : 0 < β.toReal := ENNReal.toReal_pos (bot_lt_of_lt hβ).ne' h
  have hwb : (1 + w) * x ≤ β.toReal := (ENNReal.ofReal_le_iff_le_toReal h).1 hwβ
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hx0.le]
  set b := β.toReal
  refine ⟨by field_simp; ring, fun hz ↦ ?_⟩
  have h1 : 1 / b * ((1 + b) / ((1 + w) * x ^ 2) - x * (1 / x ^ 2)) ≤
      1 / b * ((1 + b) / ((1 + w) * x ^ 2) - x * z) := by gcongr
  refine le_trans ?_ h1
  have h2 : 1 / b * ((1 + b) / ((1 + w) * x ^ 2) - x * (1 / x ^ 2)) =
      (1 + b - (1 + w) * x) / (b * ((1 + w) * x ^ 2)) := by
    field_simp
  rw [h2, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  -- the bound is affine in `b`, and `b ≥ (1 + w) x`
  have h3 : b * (1 + w) ≤ 4 * x * (1 + b - (1 + w) * x) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hwb) (by linarith : 0 ≤ 4 * x - (1 + w)),
      mul_nonneg hx0.le (by nlinarith : 0 ≤ 4 - (1 + w) ^ 2)]
  calc b * ((1 + w) * x ^ 2) = b * (1 + w) * x ^ 2 := by ring
    _ ≤ 4 * x * (1 + b - (1 + w) * x) * x ^ 2 := by gcongr
    _ = _ := by ring

/-- A finite sequence with `min (y z_k) c ≤ z_{k+1}`, `y > 1`, and `z_0 ≥ b > 0` is at least `c`
from a rank that depends only on `y`, `b` and `c` [INC-P015, proof of Lemma `lem:recursion`,
Step 1]. -/
lemma le_of_growth {y b c : ℝ} (hy : 1 < y) (hb : 0 < b) (hc : 0 < c) :
    ∃ k₀ : ℕ, ∀ (k₁ : ℕ) (z : ℕ → ℝ), b ≤ z 0 →
      (∀ k < k₁, min (y * z k) c ≤ z (k + 1)) → ∀ k, k₀ ≤ k → k ≤ k₁ → c ≤ z k := by
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (c / b) hy
  refine ⟨k₀, fun k₁ z hz h k hk hk₁ ↦ ?_⟩
  have key : ∀ k ≤ k₁, min (y ^ k * b) c ≤ z k := by
    intro k
    induction k with
    | zero => exact fun _ ↦ (min_le_left _ _).trans (by simpa using hz)
    | succ k ih =>
      intro hk
      refine le_trans (le_min ?_ (min_le_right _ _)) (h k hk)
      have h1 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0 ≤ y)
      refine le_trans ?_ h1
      rw [mul_min_of_nonneg _ _ (by linarith)]
      refine min_le_min (by rw [pow_succ']; linarith) (by nlinarith)
  refine le_trans (le_min ?_ le_rfl) (key k hk₁)
  rw [div_lt_iff₀ hb] at hk₀
  exact hk₀.le.trans (by gcongr; exact hy.le)

/-- A finite sequence with `d_{k+1} ≤ χ d_k + ϱ`, `0 ≤ χ < 1`, and `d_0 ≤ 1` is at most
`2 ϱ / (1 - χ)` from a rank that depends only on `χ` and `ϱ` [INC-P015, proof of Lemma
`lem:recursion`, Step 2]. -/
lemma le_of_contraction {χ ϱ : ℝ} (hχ0 : 0 ≤ χ) (hχ : χ < 1) (hϱ : 0 < ϱ) :
    ∃ k₀ : ℕ, ∀ (k₁ : ℕ) (d : ℕ → ℝ), d 0 ≤ 1 → (∀ k < k₁, d (k + 1) ≤ χ * d k + ϱ) →
      ∀ k, k₀ ≤ k → k ≤ k₁ → d k ≤ 2 / (1 - χ) * ϱ := by
  have h1 : 0 < 1 - χ := sub_pos.2 hχ
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ϱ / (1 - χ)) hχ
  refine ⟨k₀, fun k₁ d hd h k hk hk₁ ↦ ?_⟩
  have key : ∀ k ≤ k₁, d k ≤ χ ^ k + ϱ / (1 - χ) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ hd.trans (by rw [pow_zero]; linarith [div_pos hϱ h1])
    | succ k ih =>
      intro hk
      refine (h k hk).trans ?_
      have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) hχ0
      have h3 : χ * (ϱ / (1 - χ)) + ϱ = ϱ / (1 - χ) := by
        field_simp
        ring
      rw [pow_succ']
      linarith
  have h2 := (pow_le_pow_of_le_one hχ0 hχ.le hk).trans hk₀.le
  calc d k ≤ χ ^ k + ϱ / (1 - χ) := key k hk₁
    _ ≤ ϱ / (1 - χ) + ϱ / (1 - χ) := by gcongr
    _ = _ := by ring

/-- [INC-P015, Lemma `lem:recursion`] A sequence in `(0, 1/x²]` that follows the limiting recursion
up to `ϱ`, or grows by the factor `(1 - ϱ) x`, is within `C ϱ` of the fixed point `z⋆` from a rank
that depends only on `x`, `β`, `ω`, `ϱ` and a lower bound of its first value. -/
theorem rec_converges {x : ℝ} (hx : 1 < x) {β : ENNReal}
    (hβ : ENNReal.ofReal x < β) {w : ℝ} (hw : w ∈ Set.Icc 0 1)
    (hwβ : ENNReal.ofReal ((1 + w) * x) ≤ β) :
    ∃ ϱ₀ : ℝ, 0 < ϱ₀ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ ϱ ∈ Set.Ioc 0 ϱ₀, ∀ b : ℝ, 0 < b →
      ∃ k₀ : ℕ, ∀ k₁, k₀ ≤ k₁ → ∀ z : ℕ → ℝ, (∀ k ≤ k₁, z k ∈ Set.Ioc 0 (1 / x ^ 2)) → b ≤ z 0 →
        (∀ k < k₁, min ((1 - ϱ) * x * z k) (NAP.recMap x β w (z k) - ϱ) ≤ z (k + 1) ∧
          z (k + 1) ≤ NAP.recMap x β w (z k) + ϱ) →
        ∀ k, k₀ ≤ k → k ≤ k₁ → |z k - NAP.recPoint x β w| ≤ C * ϱ := by
  have hx0 : 0 < x := by linarith
  have hfix := rec_fixed_point hx hβ hw hwβ
  set q := (ENNReal.ofReal x / β).toReal with hq
  set zs := NAP.recPoint x β w with hzs
  set f := 1 / (4 * x ^ 3) with hf
  have hf0 : 0 < f := by positivity
  have hx2 : 1 / x ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hx.le
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q < 1 := by
    have h : ENNReal.ofReal x / β < 1 := by
      rw [ENNReal.div_lt_iff (.inl (bot_lt_of_lt hβ).ne') (.inr ENNReal.ofReal_ne_top), one_mul]
      exact hβ
    rw [hq, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal h.ne_top ENNReal.one_ne_top).2 h
  -- the fixed point is in `[0, 1]`
  have hzs01 : 0 ≤ zs ∧ zs ≤ 1 := by
    have hw0 := hw.1
    have h2 : 1 ≤ x ^ 2 := one_le_pow₀ hx.le
    rw [hzs]
    unfold NAP.recPoint
    split_ifs with h
    · refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
      nlinarith
    · have hb : 0 ≤ β.toReal := ENNReal.toReal_nonneg
      refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
      have h3 : 1 ≤ (1 + w) * x ^ 2 := by nlinarith
      nlinarith
  set y := (1 + x) / 2 with hy
  have hy1 : 1 < y := by linarith
  set χ := max q (1 - (y - 1) * (f / 2)) with hχ
  have hχ1 : χ < 1 := max_lt hq1 (by nlinarith)
  have hχ0 : 0 ≤ χ := hq0.trans (le_max_left _ _)
  refine ⟨min (f / 2) ((x - 1) / (2 * x)), by
    have := sub_pos.2 hx
    positivity, 2 / (1 - χ), ?_, fun ϱ hϱ b hb ↦ ?_⟩
  · rw [le_div_iff₀ (sub_pos.2 hχ1)]
    linarith
  obtain ⟨hϱ0, hϱ1⟩ := hϱ
  have hϱf : ϱ ≤ f / 2 := hϱ1.trans (min_le_left _ _)
  have hϱy : y ≤ (1 - ϱ) * x := by
    have h := hϱ1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨m, hm⟩ := le_of_growth hy1 hb (half_pos hf0)
  obtain ⟨n, hn⟩ := le_of_contraction hχ0 hχ1 hϱ0
  refine ⟨m + n, fun k₁ hk₁ z hz hz0 hrec k hk hkk ↦ ?_⟩
  have hgrow : ∀ k < k₁, min (y * z k) (f / 2) ≤ z (k + 1) := fun k hk ↦ by
    refine le_trans (min_le_min ?_ ?_) (hrec k hk).1
    · exact mul_le_mul_of_nonneg_right hϱy (hz k hk.le).1.le
    · linarith [(hfix (z k)).2 (hz k hk.le).2]
  have hlow := hm k₁ z hz0 hgrow
  -- the contraction, from the rank `m`
  have hstep : ∀ k, m ≤ k → k < k₁ → |z (k + 1) - zs| ≤ χ * |z k - zs| + ϱ := fun k hmk hk ↦ by
    have hzk := hz k hk.le
    have h1 := hlow k hmk hk.le
    obtain ⟨h2, h3⟩ := hrec k hk
    have h4 := (hfix (z k)).1
    have h5 : |NAP.recMap x β w (z k) - zs| ≤ χ * |z k - zs| := by
      rw [h4, abs_mul, abs_neg, abs_of_nonneg hq0]
      gcongr
      exact le_max_left _ _
    obtain ⟨h6, h7⟩ := abs_le.1 h5
    refine abs_le.2 ⟨?_, by linarith⟩
    rcases min_le_iff.1 h2 with h | h
    · -- the first term of the minimum
      have h8 : |z k - zs| ≤ 1 := abs_le.2 ⟨by linarith [hzk.1], by linarith [hzk.2]⟩
      have h9 : y * z k ≤ z (k + 1) :=
        (mul_le_mul_of_nonneg_right hϱy hzk.1.le).trans h
      have h10 : (1 - (y - 1) * (f / 2)) * |z k - zs| ≤ χ * |z k - zs| := by
        gcongr
        exact le_max_right _ _
      have h11 : (y - 1) * (f / 2) * |z k - zs| ≤ (y - 1) * (f / 2) :=
        mul_le_of_le_one_right (by nlinarith) h8
      have h12 : (y - 1) * (f / 2) ≤ (y - 1) * z k :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith [neg_abs_le (z k - zs)]
    · linarith
  have hd := hn (k₁ - m) (fun i ↦ |z (m + i) - zs|) (by
      have h := hz m (by omega)
      rw [add_zero]
      exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
    (fun i hi ↦ hstep (m + i) (by omega) (by omega)) (k - m) (by omega) (by omega)
  simpa only [Nat.add_sub_cancel' (show m ≤ k by omega)] using hd

end Incognita.P015
