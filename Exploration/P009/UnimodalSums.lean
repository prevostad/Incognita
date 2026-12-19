/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # P009, `lem:2a-sums`(c): the corrected statement (draft for `SC1`)

The frozen statement `Incognita.Statements.P009.sum_unimodal_le_integral` reads its right-hand side
as `∫ t in Ioi 0, (φ t + 2 h sup φ)`: the integral notation extends to the right, so the constant
`2 h sup φ` falls under the integral (`papers/P009-regret-beyond-log/statement-corrections.md`,
`SC1`; refuted by `Incognita.P009.sum_unimodal_le_integral_false`). This file proves the paper's
statement, `h ∑_j φ(x_j) ≤ (∫_0^∞ φ) + 2 h sup φ`, with the frozen statement's hypotheses, as
`sum_unimodal_le_integral_corrected`: once the corrected statement is frozen, its proof moves to
`Incognita/P009/`.

With `J` the first index with `x_J ≥ x*` (if any), the terms `j ≤ J - 2` are bounded by the
integrals over `[x_j, x_{j+1}]` (`φ` non-decreasing there), the terms `j ≥ J + 1` by the integrals
over `[x_{j-1}, x_j]` (`φ` non-increasing there), and the two terms `j = J - 1, J` by `sup φ`.
-/

@[expose] public section

open MeasureTheory Real Set

namespace Incognita.P009.Exploration

section Unimodal

variable {φ : ℝ → ℝ} {h : ℝ} {x : ℕ → ℝ}

/-- One step of the series–integral comparison: if `0 < a`, `0 < h ≤ b - a` and `0 ≤ v ≤ φ` on
`[a, b]`, with `φ` integrable on `(0, ∞)`, then `h v ≤ ∫_a^b φ`. -/
lemma mul_le_intervalIntegral_of_le (hφi : IntegrableOn φ (Ioi 0)) (hh : 0 < h) {a b v : ℝ}
    (ha : 0 < a) (hab : h ≤ b - a) (hv : 0 ≤ v) (hle : ∀ t ∈ Icc a b, v ≤ φ t) :
    h * v ≤ ∫ t in a..b, φ t := by
  have hab' : a ≤ b := by linarith
  have hint : IntervalIntegrable φ volume a b := by
    refine intervalIntegrable_iff.mpr (hφi.mono_set fun t ht ↦ ?_)
    rw [uIoc_of_le hab'] at ht
    exact ha.trans ht.1
  calc h * v ≤ (b - a) * v := mul_le_mul_of_nonneg_right hab hv
    _ = ∫ _ in a..b, v := by simp
    _ ≤ ∫ t in a..b, φ t :=
        intervalIntegral.integral_mono_on hab' (by simp) hint hle

/-- A function integrable on `(0, ∞)` is interval integrable between two positive points. -/
lemma intervalIntegrable_of_integrableOn_Ioi (hφi : IntegrableOn φ (Ioi 0)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable φ volume a b := by
  refine intervalIntegrable_iff.mpr (hφi.mono_set fun t ht ↦ ?_)
  rw [uIoc, mem_Ioc] at ht
  exact (lt_min ha hb).trans ht.1

/-- [INC-P009, Lemma `lem:2a-sums`(c)], the increasing part: if `φ` is non-decreasing on
`(0, x*]` and `x_K ≤ x*`, then `h ∑_{j < K} φ(x_j) ≤ ∫_{x_0}^{x_K} φ` (each term against the
integral over `[x_j, x_{j+1}]`). -/
lemma mul_sum_range_le_integral_of_monotoneOn (hφ0 : ∀ t, 0 < t → 0 ≤ φ t)
    (hφi : IntegrableOn φ (Ioi 0)) {xs : ℝ} (hmono : MonotoneOn φ (Ioc 0 xs)) (hh : 0 < h)
    (hx0 : 0 < x 0) (hgap : ∀ j, x j + h ≤ x (j + 1)) :
    ∀ K, x K ≤ xs → h * ∑ j ∈ Finset.range K, φ (x j) ≤ ∫ t in x 0..x K, φ t := by
  have hxm : Monotone x := monotone_nat_of_le_succ fun j ↦ by linarith [hgap j]
  have hxp : ∀ j, 0 < x j := fun j ↦ hx0.trans_le (hxm (Nat.zero_le j))
  intro K
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro hK
    have hKK : x K ≤ x (K + 1) := hxm (Nat.le_succ K)
    have hstep : h * φ (x K) ≤ ∫ t in x K..x (K + 1), φ t :=
      mul_le_intervalIntegral_of_le hφi hh (hxp K) (by linarith [hgap K]) (hφ0 _ (hxp K))
        fun t ht ↦ hmono ⟨hxp K, hKK.trans hK⟩ ⟨(hxp K).trans_le ht.1, ht.2.trans hK⟩ ht.1
    rw [Finset.sum_range_succ, mul_add, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Ioi hφi (hxp 0) (hxp K))
      (intervalIntegrable_of_integrableOn_Ioi hφi (hxp K) (hxp (K + 1)))]
    exact add_le_add (ih (hKK.trans hK)) hstep

/-- [INC-P009, Lemma `lem:2a-sums`(c)], the decreasing part: if `φ` is non-increasing on
`[x*, ∞) ∩ (0, ∞)` and `x* ≤ x_J`, then `h ∑_{i < m} φ(x_{J+1+i}) ≤ ∫_{x_J}^{x_{J+m}} φ` (each term
against the integral over `[x_{j-1}, x_j]`). -/
lemma mul_sum_range_le_integral_of_antitoneOn (hφ0 : ∀ t, 0 < t → 0 ≤ φ t)
    (hφi : IntegrableOn φ (Ioi 0)) {xs : ℝ} (hanti : AntitoneOn φ (Ici xs ∩ Ioi 0)) (hh : 0 < h)
    (hx0 : 0 < x 0) (hgap : ∀ j, x j + h ≤ x (j + 1)) {J : ℕ} (hJ : xs ≤ x J) :
    ∀ m, h * ∑ i ∈ Finset.range m, φ (x (J + 1 + i)) ≤ ∫ t in x J..x (J + m), φ t := by
  have hxm : Monotone x := monotone_nat_of_le_succ fun j ↦ by linarith [hgap j]
  have hxp : ∀ j, 0 < x j := fun j ↦ hx0.trans_le (hxm (Nat.zero_le j))
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have he : J + 1 + m = J + m + 1 := by omega
    have hJm : xs ≤ x (J + m) := hJ.trans (hxm (Nat.le_add_right J m))
    have hstep : h * φ (x (J + 1 + m)) ≤ ∫ t in x (J + m)..x (J + m + 1), φ t := by
      rw [he]
      refine mul_le_intervalIntegral_of_le hφi hh (hxp _) (by linarith [hgap (J + m)])
        (hφ0 _ (hxp _)) fun t ht ↦ ?_
      have ht0 : 0 < t := (hxp _).trans_le ht.1
      exact hanti ⟨hJm.trans ht.1, ht0⟩
        ⟨hJm.trans (hxm (Nat.le_succ _)), hxp _⟩ ht.2
    rw [Finset.sum_range_succ, mul_add, ← add_assoc J m 1,
      ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Ioi hφi (hxp J) (hxp (J + m)))
      (intervalIntegrable_of_integrableOn_Ioi hφi (hxp (J + m)) (hxp (J + m + 1)))]
    exact add_le_add ih hstep

/-- [INC-P009, Lemma `lem:2a-sums`(c)] Let `φ ≥ 0` be integrable on `(0, ∞)`, non-decreasing on
`(0, x*]` and non-increasing on `[x*, ∞)`, and let `0 < x₁ < x₂ < ⋯` with `x_{j+1} - x_j ≥ h > 0`.
Then `h ∑_j φ(x_j) ≤ ∫_0^∞ φ + 2 h sup φ`, and the series converges.

With `J` the first index with `x_J ≥ x*` (if any), the terms `j ≤ J - 2` are bounded by the
integrals over `[x_j, x_{j+1}]` (`mul_sum_range_le_integral_of_monotoneOn`), the terms
`j ≥ J + 1` by the integrals over `[x_{j-1}, x_j]` (`mul_sum_range_le_integral_of_antitoneOn`), and
the two terms `j = J - 1, J` by `sup φ`; the intervals do not overlap, and lie in `(0, ∞)`. -/
theorem sum_unimodal_le_integral_corrected {φ : ℝ → ℝ}
    (hφ0 : ∀ x, 0 < x → 0 ≤ φ x) (hφi : MeasureTheory.IntegrableOn φ (Set.Ioi 0))
    (hbdd : BddAbove (φ '' Set.Ioi 0)) {xs : ℝ} (hmono : MonotoneOn φ (Set.Ioc 0 xs))
    (hanti : AntitoneOn φ (Set.Ici xs ∩ Set.Ioi 0)) {h : ℝ} (hh : 0 < h) {x : ℕ → ℝ}
    (hx0 : 0 < x 0) (hgap : ∀ j, x j + h ≤ x (j + 1)) :
    Summable (fun j ↦ φ (x j)) ∧
      h * ∑' j, φ (x j) ≤ (∫ t in Set.Ioi 0, φ t) + 2 * h * ⨆ t : Set.Ioi (0 : ℝ), φ t := by
  have hxm : Monotone x := monotone_nat_of_le_succ fun j ↦ by linarith [hgap j]
  have hxp : ∀ j, 0 < x j := fun j ↦ hx0.trans_le (hxm (Nat.zero_le j))
  have hnn : ∀ j, 0 ≤ φ (x j) := fun j ↦ hφ0 _ (hxp j)
  set M := ⨆ t : Set.Ioi (0 : ℝ), φ t with hM_def
  have hM : ∀ t, 0 < t → φ t ≤ M := fun t ht ↦
    le_ciSup (f := fun t : Set.Ioi (0 : ℝ) ↦ φ t)
      (hbdd.mono (by rintro _ ⟨t, rfl⟩; exact ⟨t, t.property, rfl⟩)) ⟨t, ht⟩
  set B := (∫ t in Set.Ioi 0, φ t) + 2 * h * M with hB
  clear_value M B
  have hint : ∀ a b, 0 < a → a ≤ b → ∫ t in a..b, φ t ≤ ∫ t in Set.Ioi 0, φ t := by
    intro a b ha hab
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set hφi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hφ0 t ht)
      (Filter.Eventually.of_forall fun t (ht : t ∈ Ioc a b) ↦ (ha.trans ht.1 : t ∈ Ioi 0))
  have hint0 : ∀ a b, 0 < a → a ≤ b → 0 ≤ ∫ t in a..b, φ t := fun a b ha hab ↦
    intervalIntegral.integral_nonneg hab fun t ht ↦ hφ0 t (ha.trans_le ht.1)
  have hpart : ∀ N, h * ∑ j ∈ Finset.range N, φ (x j) ≤ B := by
    intro N
    have hhM : 0 ≤ h * M := mul_nonneg hh.le ((hnn 0).trans (hM _ (hxp 0)))
    by_cases hex : ∃ j, xs ≤ x j
    · classical
      set J := Nat.find hex with hJ_def
      have hJ : xs ≤ x J := Nat.find_spec hex
      -- the first `J + 1` terms
      have hfirst : h * ∑ j ∈ Finset.range (J + 1), φ (x j) ≤
          (∫ t in x 0..x J, φ t) + 2 * (h * M) := by
        by_cases hJ0 : J = 0
        · rw [hJ0, zero_add, Finset.sum_range_one, intervalIntegral.integral_same]
          have := mul_le_mul_of_nonneg_left (hM _ (hxp 0)) hh.le
          linarith
        · obtain ⟨K, hK⟩ := Nat.exists_eq_add_one_of_ne_zero hJ0
          have hKx : x K ≤ xs := by
            have : ¬ xs ≤ x K := Nat.find_min hex (by omega)
            linarith
          have hA := mul_sum_range_le_integral_of_monotoneOn hφ0 hφi hmono hh hx0 hgap K hKx
          have hKJ : x K ≤ x J := hxm (by omega)
          have hsplit : ∑ j ∈ Finset.range (J + 1), φ (x j) =
              ∑ j ∈ Finset.range K, φ (x j) + φ (x K) + φ (x J) := by
            rw [hK, Finset.sum_range_succ, Finset.sum_range_succ]
          have hsum := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_of_integrableOn_Ioi hφi (hxp 0) (hxp K))
            (intervalIntegrable_of_integrableOn_Ioi hφi (hxp K) (hxp J))
          rw [hsplit, mul_add, mul_add]
          have h1 := mul_le_mul_of_nonneg_left (hM _ (hxp K)) hh.le
          have h2 := mul_le_mul_of_nonneg_left (hM _ (hxp J)) hh.le
          have h3 := hint0 _ _ (hxp K) hKJ
          linarith
      have hB' := mul_sum_range_le_integral_of_antitoneOn hφ0 hφi hanti hh hx0 hgap hJ N
      have hsub : h * ∑ j ∈ Finset.range N, φ (x j) ≤
          h * ∑ j ∈ Finset.range (J + 1 + N), φ (x j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega)) fun j _ _ ↦ hnn j) hh.le
      rw [Finset.sum_range_add, mul_add] at hsub
      have hJN : x J ≤ x (J + N) := hxm (by omega)
      have hsum := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_integrableOn_Ioi hφi (hxp 0) (hxp J))
        (intervalIntegrable_of_integrableOn_Ioi hφi (hxp J) (hxp (J + N)))
      have htot := hint _ _ (hxp 0) (hxm (Nat.zero_le (J + N)))
      linarith
    · push Not at hex
      have hA := mul_sum_range_le_integral_of_monotoneOn hφ0 hφi hmono hh hx0 hgap N (hex N).le
      have := hint _ _ (hxp 0) (hxm (Nat.zero_le N))
      linarith
  have hpart' : ∀ N, ∑ j ∈ Finset.range N, φ (x j) ≤ B / h := fun N ↦ by
    rw [le_div_iff₀' hh]; exact hpart N
  refine ⟨summable_of_sum_range_le hnn hpart', ?_⟩
  have := Real.tsum_le_of_sum_range_le hnn hpart'
  rw [le_div_iff₀' hh] at this
  rw [hB] at this
  linarith

end Unimodal

end Incognita.P009.Exploration
