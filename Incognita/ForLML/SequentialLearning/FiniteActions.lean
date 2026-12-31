/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LeanMachineLearning.SequentialLearning.FiniteActions
public import LMLExplore.SequentialLearning.FiniteActions

/-! # Expected numbers of pulls from the probabilities of errors

`Incognita.integral_pullCount_le_add_tsum`: the expected number of pulls of an action `a` is at most
a threshold `V`, plus a constant, plus the sum of the probabilities of the events that contain a
pull of `a` when its count is above `V`. It is LML's `Learning.pullCount_le_add` in expectation.

`LMLExplore.card_filter_action_eq_and_pullCount_lt_le`: at most `k` rounds play an arm that was
pulled fewer than `k` times before (in LMLExplore's `main`, not in the pinned version).
-/

@[expose] public section

open MeasureTheory Finset Learning

open scoped ENNReal

namespace Incognita

/-- **An expected count from the probabilities of errors.** If, at the rounds `n₀ ≤ n < T` where
`a` is pulled with a count larger than `V`, the event `B n` holds, and if these events have
probability at most `u n`, then `E[N_a(T)] ≤ V + 1 + n₀ + ∑ u n`. -/
lemma integral_pullCount_le_add_tsum {α Ω : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → α} (hA : ∀ n, Measurable (A n)) {a : α} {B : ℕ → Set Ω}
    (hB : ∀ n, MeasurableSet (B n)) {u : ℕ → ℝ≥0∞} (hu : ∑' n, u n ≠ ∞) {n₀ T V : ℕ}
    (hPB : ∀ n, n₀ ≤ n → P (B n) ≤ u n)
    (h : ∀ᵐ ω ∂P, ∀ n, n₀ ≤ n → n < T → A n ω = a → V < pullCount A a n ω → ω ∈ B n) :
    ∫ ω, (pullCount A a T ω : ℝ) ∂P ≤ V + 1 + n₀ + (∑' n, u n).toReal := by
  classical
  have hpt : ∀ᵐ ω ∂P, (pullCount A a T ω : ℝ≥0∞) ≤
      ((V + 1 + n₀ : ℕ) : ℝ≥0∞) + ∑ n ∈ range T with n₀ ≤ n, (B n).indicator 1 ω := by
    filter_upwards [h] with ω hω
    have h1 := pullCount_le_add (A := A) a T V ω
    have h2 : ∑ n ∈ range T, {n | A n ω = a ∧ V < pullCount A a n ω}.indicator 1 n ≤
        n₀ + ∑ n ∈ range T with n₀ ≤ n, (if ω ∈ B n then 1 else 0) := by
      rw [← sum_filter_not_add_sum_filter (range T) (fun n ↦ n₀ ≤ n)]
      refine add_le_add ?_ (sum_le_sum fun n hn ↦ ?_)
      · calc ∑ n ∈ range T with ¬ n₀ ≤ n, {n | A n ω = a ∧ V < pullCount A a n ω}.indicator 1 n
          _ ≤ ∑ n ∈ range T with ¬ n₀ ≤ n, 1 :=
            sum_le_sum fun n _ ↦ Set.indicator_le_self' (fun _ _ ↦ Nat.zero_le _) n
          _ ≤ n₀ := by
            rw [← card_eq_sum_ones]
            exact (card_le_card fun n hn ↦ mem_range.2 (not_le.1 (mem_filter.1 hn).2)).trans_eq
              (card_range n₀)
      · obtain ⟨hnT, hn0⟩ := mem_filter.1 hn
        by_cases hn' : A n ω = a ∧ V < pullCount A a n ω
        · simp [hω n hn0 (mem_range.1 hnT) hn'.1 hn'.2, hn']
        · simp [hn']
    have h3 : pullCount A a T ω ≤
        (V + 1 + n₀) + ∑ n ∈ range T with n₀ ≤ n, (if ω ∈ B n then 1 else 0) := by omega
    calc (pullCount A a T ω : ℝ≥0∞)
      _ ≤ (((V + 1 + n₀) + ∑ n ∈ range T with n₀ ≤ n, (if ω ∈ B n then 1 else 0) : ℕ) : ℝ≥0∞) :=
        Nat.cast_le.2 h3
      _ = _ := by simp [Set.indicator_apply]
  have hlin : ∫⁻ ω, (pullCount A a T ω : ℝ≥0∞) ∂P ≤ ((V + 1 + n₀ : ℕ) : ℝ≥0∞) + ∑' n, u n := by
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ fun n _ ↦ measurable_one.indicator (hB n)]
    gcongr
    refine le_trans (sum_le_sum fun n hn ↦ ?_) (sum_le_tsum {n ∈ range T | n₀ ≤ n})
    rw [lintegral_indicator_one (hB n)]
    exact hPB n (mem_filter.1 hn).2
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
    (measurable_from_top.comp (measurable_pullCount hA a T)).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, hu⟩) hlin).trans ?_
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) hu, ENNReal.toReal_natCast]
  push_cast
  exact le_rfl

end Incognita

namespace LMLExplore

variable {α Ω : Type*} [DecidableEq α] {A : ℕ → Ω → α}

-- upstream: LMLExplore card_filter_action_eq_and_pullCount_lt_le
-- (in its `main`, not in the pinned version)
/-- At most `k` rounds play an arm `a` that was pulled fewer than `k` times before. -/
lemma card_filter_action_eq_and_pullCount_lt_le (a : α) (k n : ℕ) (ω : Ω) :
    #{t ∈ range n | A t ω = a ∧ pullCount A a t ω < k} ≤ k := by
  refine (card_le_card_of_injOn (t := range k) (fun t ↦ pullCount A a t ω)
    (fun t ht ↦ ?_) fun t ht t' ht' h ↦ ?_).trans_eq (card_range k)
  · simpa using (mem_filter.1 ht).2.2
  · have h1 := (mem_filter.1 ht).2.1
    have h2 := (mem_filter.1 ht').2.1
    exact injective_pullCount_action A ω (by simpa only [h1, h2, Prod.mk.injEq, and_true] using h)

end LMLExplore
