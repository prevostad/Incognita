/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.LaplaceLower
public import LMLExplore.Bandits.Instances
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
import LMLExplore.Data.EReal.BigOperators

/-! # P018, `prop:fixed`, Step 1: the evidence of Bernoulli observations

With the two cells of level `1`, a Bernoulli observation is determined by its cell. The numerators
of the evidence do not depend on the law, so the evidences against two laws differ by a
log-likelihood ratio, which is linear in the frequencies of the cells. It is close to its mean, the
divergence, when the frequencies are close to their expectations.

## Main statements

* `laplaceEvidence_eq_sub_sum`, `laplaceEvidence_add_le`: the evidences against two laws.
* `exists_bernoulli_evidence`: the case of two Bernoulli laws of a finite class.
* `sub_le_laplaceEvidence_of_ratio`, `add_le_laplaceEvidence_of_ratio`: the two bounds that
  [INC-P018, prop:fixed] uses. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning LMLExplore
  Incognita.TransferBandits

open LMLExplore.Bandits (bernoulliBandit bernoulliBandit_apply)

open scoped ENNReal unitInterval

namespace Incognita.P018

/-- When the law charges every cell, the evidence is a term that does not depend on the law, minus
the log-likelihood of the cells. -/
lemma laplaceEvidence_eq_sub_sum {h : ℕ} (n : ℕ) (y : ℕ → ℝ) {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP : ∀ c, 0 < (cellLaw P h).real {c}) :
    laplaceEvidence h n y P = ((∑ i ∈ Finset.range n,
      Real.log (laplacePredictor (fun u (z : ℕ → ℝ) ↦ dyadicCell h (z u)) i y
        (dyadicCell h (y i))) -
      n * ∑ c, cellFreq h y n c * Real.log ((cellLaw P h).real {c}) : ℝ) : EReal) := by
  have h1 : n * ∑ c, cellFreq h y n c * Real.log ((cellLaw P h).real {c}) =
      ∑ i ∈ Finset.range n, Real.log ((cellLaw P h).real {dyadicCell h (y i)}) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [Finset.mul_sum, ← Finset.sum_fiberwise (Finset.range n) fun i ↦ dyadicCell h (y i)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦ Real.log ((cellLaw P h).real {c})) fun i hi ↦ by
      rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul, cellFreq, pullCount]
    field_simp
  rw [h1, ← Finset.sum_sub_distrib, laplaceEvidence, EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : cellLaw P h {dyadicCell h (y i)} ≠ 0 := fun h0 ↦
    (hP (dyadicCell h (y i))).ne' (by rw [measureReal_def, h0, ENNReal.toReal_zero])
  rw [ENNReal.log_pos_real h0 (measure_ne_top _ _), ← EReal.coe_sub, measureReal_def]

/-- **The evidences against two laws** that charge every cell: their difference is at least
`n (KL(P^{(h)}, Q^{(h)}) - C d)`, where `d` is the distance between the frequencies and `P^{(h)}`
and `C` bounds the log-likelihood ratio of one cell. -/
lemma laplaceEvidence_add_le {h : ℕ} (n : ℕ) (y : ℕ → ℝ) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : ∀ c, 0 < (cellLaw P h).real {c})
    (hQ : ∀ c, 0 < (cellLaw Q h).real {c}) {C : ℝ}
    (hC : ∀ c, |Real.log ((cellLaw P h).real {c}) - Real.log ((cellLaw Q h).real {c})| ≤ C) :
    laplaceEvidence h n y P + ((n * (∑ c, (cellLaw P h).real {c} *
      (Real.log ((cellLaw P h).real {c}) - Real.log ((cellLaw Q h).real {c})) -
        cellDist P h y n * C) : ℝ) : EReal) ≤ laplaceEvidence h n y Q := by
  rw [laplaceEvidence_eq_sub_sum n y hP, laplaceEvidence_eq_sub_sum n y hQ, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have h1 : ∑ c, (cellLaw P h).real {c} *
      (Real.log ((cellLaw P h).real {c}) - Real.log ((cellLaw Q h).real {c})) -
        cellDist P h y n * C ≤ ∑ c, cellFreq h y n c *
          (Real.log ((cellLaw P h).real {c}) - Real.log ((cellLaw Q h).real {c})) := by
    rw [cellDist, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have h2 := (neg_abs_le _).trans_eq (sub_mul (cellFreq h y n c) ((cellLaw P h).real {c})
      (Real.log ((cellLaw P h).real {c}) - Real.log ((cellLaw Q h).real {c})))
    rw [abs_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left (hC c)
      (abs_nonneg (cellFreq h y n c - (cellLaw P h).real {c}))
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
  simp only [mul_sub, Finset.sum_sub_distrib] at h2 ⊢
  linarith

/-- The law of the cell of level `1` of a Bernoulli observation. -/
lemma measureReal_cellLaw_bernoulliMeasure (p : I) :
    (cellLaw Ber((1 : ℝ), 0, p) 1).real {(0 : Fin 2)} = 1 - p ∧
      (cellLaw Ber((1 : ℝ), 0, p) 1).real {(1 : Fin 2)} = p := by
  have h0 : dyadicCell 1 0 = (0 : Fin 2) := Fin.ext (dyadicCell_zero 1)
  have h1 : dyadicCell 1 1 = (1 : Fin 2) := Fin.ext (by simp [dyadicCell])
  rw [cellLaw, map_bernoulliMeasure' _ _ (measurable_dyadicCell 1), h0, h1]
  constructor
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp)
      (by simp)]
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp)
      (by simp)]

/-- [INC-P018, proof of Proposition `prop:fixed`, Step 1] **The evidence of Bernoulli observations**
in a finite class with means in `(0, 1)`: the evidence against the law under `θ` is finite, and that
against the law under `ϑ` exceeds it by at least `n (κ(θ, ϑ) - C d)`, where `d` is the distance
between the frequencies of the cells and their law under `θ`. -/
lemma exists_bernoulli_evidence {Θ β : Type*} [Finite Θ] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {p : Θ → β → I} (hp : ∀ θ k, (p θ k : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (θ : Θ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ϑ : Θ) (k : β) (n : ℕ) (y : ℕ → ℝ),
      laplaceEvidence 1 n y (bernoulliBandit (p θ) k) ≠ ⊤ ∧
      laplaceEvidence 1 n y (bernoulliBandit (p θ) k) +
        ((n * ((klDiv (bernoulliBandit (p θ) k) (bernoulliBandit (p ϑ) k)).toReal -
          cellDist (bernoulliBandit (p θ) k) 1 y n * C) : ℝ) : EReal) ≤
            laplaceEvidence 1 n y (bernoulliBandit (p ϑ) k) := by
  have hpos (ϑ : Θ) (k : β) (c : Fin (2 ^ 1)) :
      0 < (cellLaw (bernoulliBandit (p ϑ) k) 1).real {c} := by
    rw [bernoulliBandit_apply]
    obtain ⟨h0, h1⟩ := measureReal_cellLaw_bernoulliMeasure (p ϑ k)
    change Fin 2 at c
    fin_cases c
    · exact h0.symm ▸ sub_pos.2 (hp ϑ k).2
    · exact h1.symm ▸ (hp ϑ k).1
  obtain ⟨C, hC⟩ := (Set.finite_range fun x : Θ × β × Fin (2 ^ 1) ↦
    |Real.log ((cellLaw (bernoulliBandit (p θ) x.2.1) 1).real {x.2.2}) -
      Real.log ((cellLaw (bernoulliBandit (p x.1) x.2.1) 1).real {x.2.2})|).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun ϑ k n y ↦ ⟨?_, ?_⟩⟩
  · rw [laplaceEvidence_eq_sub_sum n y (hpos θ k)]
    exact EReal.coe_ne_top _
  have h1 := laplaceEvidence_add_le n y (hpos θ k) (hpos ϑ k) (C := max C 0) fun c ↦
    (hC ⟨(ϑ, k, c), rfl⟩).trans (le_max_left _ _)
  refine le_trans (le_of_eq ?_) h1
  congr 5
  have hθ := Set.Ioo_subset_Icc_self (hp θ k)
  have hϑ := Set.Ioo_subset_Icc_self (hp ϑ k)
  have h2 := (hp θ k).1
  have h3 := (hp θ k).2
  have h4 := (hp ϑ k).1
  have h5 := (hp ϑ k).2
  simp only [bernoulliBandit_apply]
  obtain ⟨a0, a1⟩ := measureReal_cellLaw_bernoulliMeasure (p θ k)
  obtain ⟨b0, b1⟩ := measureReal_cellLaw_bernoulliMeasure (p ϑ k)
  rw [klDiv_bernoulliMeasure one_ne_zero, toReal_klBer hθ hϑ (klBer_ne_top (hp ϑ k)),
    klBerReal_apply]
  refine Eq.trans ?_ (Fin.sum_univ_two (f := fun c : Fin 2 ↦
    (cellLaw Ber((1 : ℝ), 0, p θ k) 1).real {c} *
      (Real.log ((cellLaw Ber((1 : ℝ), 0, p θ k) 1).real {c}) -
        Real.log ((cellLaw Ber((1 : ℝ), 0, p ϑ k) 1).real {c})))).symm
  rw [a0, a1, b0, b1, Real.log_div h2.ne' h4.ne', Real.log_div (by linarith) (by linarith)]
  ring

section Ratio

variable {P Q : Measure ℝ} [IsProbabilityMeasure P] {y : ℕ → ℝ} {n n₁ m : ℕ} {C r : ℝ}

/-- [INC-P018, (eq:fixed-evidence)] The evidence of `n ≤ m` observations is at least their
information, up to `C r m + 2 log (m + 1) + 2 C n₁`, if their frequencies are at distance at most
`r` from their law as soon as `n ≥ n₁`. -/
lemma sub_le_laplaceEvidence_of_ratio (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hPQ : laplaceEvidence 1 n y P + ((n * ((klDiv P Q).toReal - cellDist P 1 y n * C) : ℝ) :
      EReal) ≤ laplaceEvidence 1 n y Q) (hnm : n ≤ m) (hy : n₁ ≤ n → cellDist P 1 y n ≤ r) :
    ((n * (klDiv P Q).toReal - (C * r * m + 2 * Real.log (m + 1) + 2 * C * n₁) : ℝ) : EReal) ≤
      laplaceEvidence 1 n y Q := by
  refine le_trans ?_ ((add_le_add_left (neg_le_laplaceEvidence hnm y P) _).trans hPQ)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, pow_one]
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have h0 : 0 ≤ C * n₁ := by positivity
  have hd : 0 ≤ cellDist P 1 y n := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : n * (cellDist P 1 y n * C) ≤ C * r * m + 2 * C * n₁ := by
    rcases le_or_gt n₁ n with h | h
    · calc n * (cellDist P 1 y n * C) ≤ m * (r * C) := by gcongr; exact hy h
        _ ≤ _ := by linarith
    · have h2 : (n : ℝ) ≤ n₁ := by exact_mod_cast h.le
      have h3 : 0 ≤ C * r * m := by positivity
      calc n * (cellDist P 1 y n * C) ≤ n₁ * (2 * C) := by
            gcongr; exact cellDist_le_two P 1 y n
        _ ≤ _ := by linarith
  linarith

/-- [INC-P018, proof of Proposition `prop:fixed`, Step 2] The log-likelihood ratio of `P` to `Q` is
at least half of the information of the observations, if `n ≥ n₁`, and at least `-2 C n₁`
otherwise. -/
lemma add_le_laplaceEvidence_of_ratio [IsProbabilityMeasure Q] (hC : 0 ≤ C)
    (hPQ : laplaceEvidence 1 n y P + ((n * ((klDiv P Q).toReal - cellDist P 1 y n * C) : ℝ) :
      EReal) ≤ laplaceEvidence 1 n y Q) (hκ : klDiv P Q ≠ 0 → r * C ≤ (klDiv P Q).toReal / 2)
    (hy : n₁ ≤ n → cellDist P 1 y n ≤ r) :
    laplaceEvidence 1 n y P + ((if n₁ ≤ n then n * ((klDiv P Q).toReal / 2) else -(2 * C * n₁) :
      ℝ) : EReal) ≤ laplaceEvidence 1 n y Q := by
  by_cases h0 : klDiv P Q = 0
  · obtain rfl := klDiv_eq_zero_iff.1 h0
    refine (add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _).trans_eq (add_zero _)
    split_ifs
    · simp
    · have : 0 ≤ C * n₁ := by positivity
      linarith
  refine le_trans (add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _) hPQ
  split_ifs with h
  · have h1 := (mul_le_mul_of_nonneg_right (hy h) hC).trans (hκ h0)
    gcongr
    linarith
  · have h2 : (n : ℝ) ≤ n₁ := by exact_mod_cast (not_le.1 h).le
    have hd : 0 ≤ cellDist P 1 y n := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h3 : n * (cellDist P 1 y n * C) ≤ n₁ * (2 * C) := by
      gcongr; exact cellDist_le_two P 1 y n
    have h4 : 0 ≤ n * (klDiv P Q).toReal := by positivity
    linarith

end Ratio

end Incognita.P018
