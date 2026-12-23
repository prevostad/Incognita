/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitRelations

/-! # P013: the rounding kernel and the hat functions of the grid

[INC-P013, Lemma `lem:hat`]. A point `x = (i + θ) / M` of `[0, 1]`, with `i < M` and `θ ∈ [0, 1]`,
is rounded to `(i + 1) / M` with probability `θ` and to `i / M` with probability `1 - θ`. So the
integral of `f` against the rounding of `δ_x` is the linear interpolation of `f` on the cell of `x`
(`integral_roundLaw_dirac_div`), and the masses of the grid points are the hat functions.

`roundPoint_le_iff` describes the rounding with a fixed uniform `w`: it is nondecreasing in `x`, and
the points rounded below a level are those below another level.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

variable {M : ℕ}

/-! ### The rounding with a fixed uniform -/

/-- Every point of `[0, 1]` is in a cell of the grid. -/
lemma exists_eq_add_div (hM : 1 ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ i < M, ∃ θ ∈ Set.Icc (0 : ℝ) 1, x = ((i : ℝ) + θ) / M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hMx : 0 ≤ (M : ℝ) * x := mul_nonneg hM'.le hx.1
  rcases hx.2.eq_or_lt with rfl | hx1
  · refine ⟨M - 1, by omega, 1, by simp, ?_⟩
    rw [Nat.cast_sub hM, Nat.cast_one, sub_add_cancel, div_self hM'.ne']
  · refine ⟨⌊(M : ℝ) * x⌋₊, (Nat.floor_lt hMx).2 (by nlinarith), (M : ℝ) * x - ⌊(M : ℝ) * x⌋₊,
      ⟨sub_nonneg.2 (Nat.floor_le hMx), by linarith [Nat.lt_floor_add_one ((M : ℝ) * x)]⟩, ?_⟩
    rw [add_sub_cancel, mul_div_cancel_left₀ _ hM'.ne']

/-- The rounding of a point of the cell `[i / M, (i + 1) / M]`, its ends included. -/
lemma roundPoint_add_div {i : ℕ} (hi : i < M) {θ w : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Ico (0 : ℝ) 1) :
    roundPoint M (((i : ℝ) + θ) / M) w = ((i + if w < θ then 1 else 0 : ℕ) : ℝ) / M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  unfold roundPoint
  rw [mul_div_cancel₀ _ hM'.ne']
  rcases hθ.2.eq_or_lt with rfl | hθ1
  · have hfl : ⌊(i : ℝ) + 1⌋₊ = i + 1 := by exact_mod_cast Nat.floor_natCast (R := ℝ) (i + 1)
    rw [hfl, ite_eq_left hw.2]
    rcases (show i + 1 ≤ M from hi).eq_or_lt with h | h
    · rw [min_eq_right (by omega), show M - 1 = i by omega]
      simp [hw.2]
    · rw [min_eq_left (by omega)]
      simp [not_lt.2 hw.1]
  · have hfl : ⌊(i : ℝ) + θ⌋₊ = i :=
      (Nat.floor_eq_iff (by linarith [hθ.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)])).2
        ⟨by linarith [hθ.1], by linarith⟩
    rw [hfl, min_eq_left (by omega), add_sub_cancel_left]
    push_cast
    rfl

/-- The points of `[0, 1]` rounded below `s` with the uniform `w` are those below
`(⌊M s⌋ + w) / M`. -/
lemma roundPoint_le_iff (hM : 1 ≤ M) {x w s : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Ico (0 : ℝ) 1) (hs : 0 ≤ s) :
    roundPoint M x w ≤ s ↔ x ≤ ((⌊(M : ℝ) * s⌋₊ : ℝ) + w) / M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨i, hi, θ, hθ, rfl⟩ := exists_eq_add_div hM hx
  rw [roundPoint_add_div hi hθ hw, div_le_iff₀' hM', ← Nat.le_floor_iff (by positivity),
    div_le_div_iff_of_pos_right hM']
  set n := ⌊(M : ℝ) * s⌋₊
  split_ifs with h
  · refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast h1
      linarith [hθ.2, hw.1]
    · have : (i : ℝ) < n := by linarith
      exact_mod_cast this
  · refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · have : (i : ℝ) ≤ n := by exact_mod_cast h1
      linarith
    · have : (i : ℝ) < (n + 1 : ℕ) := by push_cast; linarith [hθ.1, hw.2]
      have := Nat.cast_lt.1 this
      omega

/-- The rounding moves a point of `[0, 1]` by at most `1 / M`. -/
lemma abs_roundPoint_sub_le (hM : 1 ≤ M) {x w : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Ico (0 : ℝ) 1) : |roundPoint M x w - x| ≤ 1 / (M : ℝ) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨i, hi, θ, hθ, rfl⟩ := exists_eq_add_div hM hx
  rw [roundPoint_add_div hi hθ hw, ← sub_div, abs_div, abs_of_pos hM']
  gcongr
  split_ifs <;> push_cast <;> exact abs_le.2 ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩

/-! ### Integrals against a rounded law -/

/-- The uniform variable of the rounding is in `[0, 1)` almost surely. -/
lemma ae_mem_Ico_uniform :
    ∀ᵐ w ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), w ∈ Set.Ico (0 : ℝ) 1 := by
  rw [← restrict_Ico_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ico

/-- The integral against the rounding of a Dirac mass is an integral over the uniform variable. -/
lemma integral_roundLaw_dirac {f : ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    ∫ y, f y ∂(roundLaw M (Measure.dirac x)) =
      ∫ w, f (roundPoint M x w) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [roundLaw, integral_map (measurable_roundPoint M).aemeasurable hf.aestronglyMeasurable,
    Measure.dirac_prod, integral_map (f := fun p : ℝ × ℝ ↦ f (roundPoint M p.1 p.2)) (by fun_prop)
      (hf.comp (measurable_roundPoint M)).aestronglyMeasurable]

/-- [INC-P013, Lemma `lem:hat`], the interpolation: at `x = (i + θ) / M`, the integral of `f`
against the rounding of `δ_x` is `(1 - θ) f(i / M) + θ f((i + 1) / M)`. -/
lemma integral_roundLaw_dirac_div {f : ℝ → ℝ} (hf : Measurable f) {i : ℕ} (hi : i < M) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, f y ∂(roundLaw M (Measure.dirac (((i : ℝ) + θ) / M))) =
      (1 - θ) * f ((i : ℝ) / M) + θ * f (((i : ℝ) + 1) / M) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hreal : (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iio θ) = θ := by
    rw [measureReal_restrict_apply measurableSet_Iio,
      show Set.Iio θ ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 θ by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.le.trans hθ.2⟩⟩]
    simp [hθ.1]
  rw [integral_roundLaw_dirac hf]
  have hae : (fun w ↦ f (roundPoint M (((i : ℝ) + θ) / M) w))
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun w ↦ f ((i : ℝ) / M) +
        (Set.Iio θ).indicator (fun _ ↦ f (((i : ℝ) + 1) / M) - f ((i : ℝ) / M)) w := by
    filter_upwards [ae_mem_Ico_uniform] with w hw
    rw [roundPoint_add_div hi hθ hw]
    by_cases h : w < θ
    · simp [h]
    · simp [h]
  rw [integral_congr_ae hae, integral_add (integrable_const _)
    ((integrable_const _).indicator measurableSet_Iio),
    integral_indicator_const _ measurableSet_Iio, hreal, integral_const, probReal_univ,
    smul_eq_mul, smul_eq_mul]
  ring

/-- A function of the rounded point is integrable: it takes finitely many values. -/
lemma integrable_comp_roundPoint {f : ℝ → ℝ} (hf : Measurable f) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    Integrable (fun p : ℝ × ℝ ↦ f (roundPoint M p.1 p.2))
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine .of_bound (hf.comp (measurable_roundPoint M)).aestronglyMeasurable
    (∑ y ∈ unitGrid M, ‖f y‖) (ae_of_all _ fun p ↦ ?_)
  exact Finset.single_le_sum (f := fun y ↦ ‖f y‖) (fun _ _ ↦ norm_nonneg _)
    (roundPoint_mem_unitGrid M p.1 p.2)

/-- [INC-P013, Lemma `lem:hat`], the last claim: `∫ f d(P ρ_M) = ∫ ρ_M f dP`. -/
lemma integral_roundLaw {f : ℝ → ℝ} (hf : Measurable f) (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∫ y, f y ∂(roundLaw M P) = ∫ x, ∫ y, f y ∂(roundLaw M (Measure.dirac x)) ∂P := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  simp only [integral_roundLaw_dirac hf]
  rw [roundLaw, integral_map (measurable_roundPoint M).aemeasurable hf.aestronglyMeasurable,
    integral_prod _ (integrable_comp_roundPoint hf P)]

/-- [INC-P013, Lemma `lem:hat`] The rounding kernel is given by the hat functions of the grid, and
it maps `f` to its piecewise linear interpolation at the grid points. -/
theorem hat_functions {M : ℕ} (hM : 1 ≤ M) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i ≤ M, roundLaw M (Measure.dirac x) {(i : ℝ) / M} =
      ENNReal.ofReal (max (1 - |(M : ℝ) * x - i|) 0)) ∧
    ∀ f : ℝ → ℝ, Measurable f → (∃ C, ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ C) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ y, f y ∂(roundLaw M (Measure.dirac x)) =
        ∑ i ∈ Finset.range (M + 1), max (1 - |(M : ℝ) * x - i|) 0 * f ((i : ℝ) / M)) ∧
      (∀ i < M, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ∫ y, f y ∂(roundLaw M (Measure.dirac (((i : ℝ) + θ) / M))) =
          (1 - θ) * f ((i : ℝ) / M) + θ * f (((i : ℝ) + 1) / M)) ∧
      ∀ P ∈ unitIntervalLaws, ∫ y, f y ∂(roundLaw M (P : Measure ℝ)) =
        ∫ x, ∫ y, f y ∂(roundLaw M (Measure.dirac x)) ∂(P : Measure ℝ) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  -- the hat function of `k` at a point of the cell `i`
  have hhat : ∀ i k : ℕ, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      max (1 - |(M : ℝ) * (((i : ℝ) + θ) / M) - k|) 0 =
        (1 - θ) * (if k = i then 1 else 0) + θ * (if k = i + 1 then 1 else 0) := by
    intro i k θ hθ
    rw [mul_div_cancel₀ _ hM'.ne']
    rcases lt_trichotomy k i with h | rfl | h
    · have h' : (k : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [ite_eq_right h.ne, ite_eq_right (by omega), max_eq_right]
      · ring
      · linarith [le_abs_self ((i : ℝ) + θ - k), hθ.1]
    · rw [ite_eq_left rfl, ite_eq_right (by omega), add_sub_cancel_left, abs_of_nonneg hθ.1,
        max_eq_left (by linarith [hθ.2])]
      ring
    · rcases (show i + 1 ≤ k from h).eq_or_lt with rfl | h2
      · rw [ite_eq_right (by omega), ite_eq_left rfl]
        push_cast
        rw [add_sub_add_left_eq_sub, abs_of_nonpos (by linarith [hθ.2]),
          max_eq_left (by linarith [hθ.1])]
        ring
      · have h' : (i : ℝ) + 2 ≤ k := by exact_mod_cast h2
        rw [ite_eq_right (by omega), ite_eq_right (by omega), max_eq_right]
        · ring
        · linarith [neg_abs_le ((i : ℝ) + θ - k), hθ.2]
  refine ⟨fun x hx k _ ↦ ?_, fun f hf _ ↦ ⟨fun x hx ↦ ?_, fun i hi θ hθ ↦
    integral_roundLaw_dirac_div hf hi hθ, fun P _ ↦ integral_roundLaw hf _⟩⟩
  · obtain ⟨i, hi, θ, hθ, rfl⟩ := exists_eq_add_div hM hx
    have := isProbabilityMeasure_roundLaw M (Measure.dirac (((i : ℝ) + θ) / M))
    have h := integral_roundLaw_dirac_div (M := M)
      (measurable_one.indicator (measurableSet_singleton ((k : ℝ) / M))) hi hθ
    rw [integral_indicator_one (measurableSet_singleton _)] at h
    rw [← ofReal_measureReal, h, hhat i k θ hθ]
    have h1 : ((i : ℝ) / M = (k : ℝ) / M) ↔ k = i := by
      rw [div_left_inj₀ hM'.ne', Nat.cast_inj, eq_comm]
    have h2 : (((i : ℝ) + 1) / M = (k : ℝ) / M) ↔ k = i + 1 := by
      rw [div_left_inj₀ hM'.ne', eq_comm]
      exact_mod_cast Iff.rfl
    simp only [Set.indicator_apply, Set.mem_singleton_iff, h1, h2, Pi.one_apply]
  · obtain ⟨i, hi, θ, hθ, rfl⟩ := exists_eq_add_div hM hx
    rw [integral_roundLaw_dirac_div hf hi hθ]
    simp only [hhat i _ θ hθ, add_mul, mul_assoc, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_range]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    push_cast
    rfl

end Incognita.P013
