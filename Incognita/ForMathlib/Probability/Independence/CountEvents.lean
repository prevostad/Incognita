/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Independence.Basic

/-! # Many independent events at once

If the events `E i` are independent and each has probability at most `p`, the probability that at
least `r` of the events `E i`, `i ∈ s`, occur is at most `(#s choose r) p ^ r`: a union bound over
the subsets of `s` with `r` elements. In particular a majority of `n` independent votes, each wrong
with probability at most `4⁻⁴`, is wrong with probability at most `4⁻ⁿ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal

namespace Incognita

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : ι → Set Ω} {p : ℝ≥0∞}

open Classical in
/-- **At least `r` events among independent events** of probability at most `p`: the probability is
at most `(#s choose r) p ^ r`. -/
lemma measure_le_card_filter_mem_le (h : iIndepSet E P) (hp : ∀ i, P (E i) ≤ p) (s : Finset ι)
    (r : ℕ) : P {ω | r ≤ #{i ∈ s | ω ∈ E i}} ≤ (#s).choose r * p ^ r := by
  have hsub : {ω | r ≤ #{i ∈ s | ω ∈ E i}} ⊆ ⋃ t ∈ s.powersetCard r, ⋂ i ∈ t, E i := by
    intro ω hω
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (Set.mem_ofPred_eq ▸ hω)
    refine Set.mem_iUnion₂.2 ⟨t, mem_powersetCard.2 ⟨hts.trans (filter_subset _ _), ht⟩, ?_⟩
    exact Set.mem_iInter₂.2 fun i hi ↦ (mem_filter.1 (hts hi)).2
  calc P {ω | r ≤ #{i ∈ s | ω ∈ E i}}
    _ ≤ ∑ t ∈ s.powersetCard r, P (⋂ i ∈ t, E i) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ t ∈ s.powersetCard r, p ^ r := by
        refine sum_le_sum fun t ht ↦ ?_
        rw [h.meas_biInter t, ← (mem_powersetCard.1 ht).2]
        exact prod_le_pow_card _ _ _ fun i _ ↦ hp i
    _ = (#s).choose r * p ^ r := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

open Classical in
/-- **A majority of independent votes.** If the events `E i` ("the vote `i` is wrong") are
independent, of probability at most `4⁻⁴`, then at least half of `n` votes are wrong with
probability at most `4⁻ⁿ`. -/
lemma measure_card_le_two_mul_card_filter_mem_le (h : iIndepSet E P)
    (hp : ∀ i, P (E i) ≤ (4⁻¹ : ℝ≥0∞) ^ 4) (s : Finset ι) :
    P {ω | #s ≤ 2 * #{i ∈ s | ω ∈ E i}} ≤ (4⁻¹ : ℝ≥0∞) ^ #s := by
  set n := #s
  have h1 : {ω | n ≤ 2 * #{i ∈ s | ω ∈ E i}} = {ω | (n + 1) / 2 ≤ #{i ∈ s | ω ∈ E i}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    omega
  have h4 : (4⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
  have h2 : (2 : ℝ≥0∞) ^ n * (4⁻¹ : ℝ≥0∞) ^ n ≤ 1 := by
    rw [← mul_pow]
    refine pow_le_one₀ zero_le ?_
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by norm_num)
  have h3 : n.choose ((n + 1) / 2) ≤ 2 ^ n := by
    rw [← Nat.sum_range_choose]
    exact single_le_sum (f := fun m ↦ n.choose m) (fun _ _ ↦ Nat.zero_le _)
      (mem_range.2 (by omega))
  rw [h1]
  calc P {ω | (n + 1) / 2 ≤ #{i ∈ s | ω ∈ E i}}
    _ ≤ n.choose ((n + 1) / 2) * ((4⁻¹ : ℝ≥0∞) ^ 4) ^ ((n + 1) / 2) :=
        measure_le_card_filter_mem_le h hp s _
    _ ≤ 2 ^ n * (4⁻¹ : ℝ≥0∞) ^ (n + n) := by
        rw [← pow_mul]
        exact mul_le_mul' (by exact_mod_cast h3) (pow_le_pow_of_le_one zero_le h4 (by omega))
    _ ≤ (4⁻¹ : ℝ≥0∞) ^ n := by
        rw [pow_add, ← mul_assoc]
        exact mul_le_of_le_one_left zero_le h2

end Incognita
