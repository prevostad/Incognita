/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LaplaceEvidence
import Incognita.ForLML.InformationTheory.LaplaceMixture
import LMLExplore.Algebra.Order.Antidiag.FinsuppEquiv

/-! # P018, `lem:laplace`(a): the Laplace evidence against the best fit

The likelihood of Laplace's rule of succession on `m` letters is within the factor
`binom(m + n - 1, n) ≤ (n + 1)^{m - 1}` of the largest likelihood of an i.i.d. law
(`LMLExplore.prod_le_choose_mul_prod_laplacePredictor`).

## Main statements

* `le_laplaceEvidence`: [INC-P018, lem:laplace (a)] for observations anywhere in `ℝ`, since the
  evidence only reads their cells.
* `laplace_lower`: [INC-P018, lem:laplace (a)]. -/

@[expose] public section

open MeasureTheory InformationTheory Learning LMLExplore Finset Incognita.TransferBandits

open TauCeti.Probability (empiricalFiniteMeasure)

open scoped ENNReal Nat

namespace Incognita.P018

/-- [INC-P018, Lemma `lem:laplace`(a)], for observations anywhere in `ℝ`. -/
lemma le_laplaceEvidence {h n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ((n * klDiv (empiricalFiniteMeasure fun u : Fin n ↦ dyadicCell h (y u) :
        Measure (Fin (2 ^ h))) (cellLaw P h) : ℝ≥0∞) : EReal) -
      ((2 ^ h * Real.log (n + 1) : ℝ) : EReal) ≤ laplaceEvidence h n y P := by
  by_cases hP : ∀ i < n, cellLaw P h {dyadicCell h (y i)} ≠ 0
  swap
  · push Not at hP
    obtain ⟨i, hi, h0⟩ := hP
    rw [laplaceEvidence_eq_top hi h0]
    exact le_top
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set ξ : ℕ → (ℕ → ℝ) → Fin (2 ^ h) := fun u z ↦ dyadicCell h (z u) with hξ
  set x : Fin n → Fin (2 ^ h) := fun u ↦ dyadicCell h (y u) with hx
  set p : Measure (Fin (2 ^ h)) := (empiricalFiniteMeasure x : Measure (Fin (2 ^ h)))
  have hac : p ≪ cellLaw P h := empiricalFiniteMeasure_absolutelyContinuous fun k ↦ hP k k.isLt
  have hfin : klDiv p (cellLaw P h) ≠ ∞ := klDiv_ne_top hac Integrable.of_finite
  have hQ : 0 < ∏ t ∈ range n, (cellLaw P h).real {ξ t y} := prod_pos fun t ht ↦
    ENNReal.toReal_pos (hP t (mem_range.1 ht)) (measure_ne_top _ _)
  have hL : 0 < ∏ t ∈ range n, laplacePredictor ξ t y (ξ t y) := prod_pos fun t _ ↦ by
    rw [laplacePredictor_def]; positivity
  -- the largest likelihood is `exp (n KL) ∏ P(C(y_t))`
  have h1 := prod_measureReal_pow_typeCount_eq_mul_exp (ν := cellLaw P h) (x := x)
    fun k ↦ hP k k.isLt
  have h2 := toReal_klDiv_eq_sum_mul_log_div hac
  rw [probReal_univ, probReal_univ, add_sub_cancel_right] at h2
  rw [← h2, ← prod_comp_eq_prod_pow_typeCount (fun a ↦ (cellLaw P h).real {a}) x,
    ← prod_comp_eq_prod_pow_typeCount (fun a ↦ p.real {a}) x,
    Fin.prod_univ_eq_prod_range (fun k ↦ (cellLaw P h).real {ξ k y}),
    Fin.prod_univ_eq_prod_range (fun k ↦ p.real {ξ k y}), Real.exp_neg] at h1
  have h3 := prod_le_choose_mul_prod_laplacePredictor (ξ := ξ) (u := fun a ↦ p.real {a})
    (fun a ↦ measureReal_nonneg) (by simp) n y
  have h3' : ((Fintype.card (Fin (2 ^ h)) + n - 1).choose n : ℝ) ≤ (n + 1) ^ (2 ^ h) := by
    have := card_piAntidiag_nat_le_pow (univ : Finset (Fin (2 ^ h))) n
    rw [card_piAntidiag_nat_eq_choose, card_univ] at this
    refine (Nat.cast_le.2 this).trans ?_
    push_cast
    exact pow_le_pow_right₀ (by simp) (by simp)
  rw [laplaceEvidence_eq_log_predictorLikelihoodRatio hP, predictorLikelihoodRatio_def,
    prod_div_distrib, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), EReal.coe_ennreal_ofReal,
    max_eq_left (by positivity), ← EReal.coe_sub, EReal.coe_le_coe_iff, sub_le_iff_le_add]
  have h4 : Real.exp (n * (klDiv p (cellLaw P h)).toReal) ≤ (n + 1) ^ (2 ^ h) *
      ((∏ t ∈ range n, laplacePredictor ξ t y (ξ t y)) /
        ∏ t ∈ range n, (cellLaw P h).real {ξ t y}) := by
    rw [mul_div_assoc', le_div_iff₀ hQ, h1, mul_comm, mul_assoc, inv_mul_cancel₀
      (Real.exp_pos _).ne', mul_one]
    exact h3.trans (mul_le_mul_of_nonneg_right h3' hL.le)
  have h5 := Real.log_le_log (Real.exp_pos _) h4
  rw [Real.log_exp, Real.log_mul (by positivity) (div_pos hL hQ).ne', Real.log_pow] at h5
  push_cast at h5
  linarith

/-- [INC-P018, Lemma `lem:laplace`(a)] Let `h ≥ 1` and `M = 2^h`. For all `y_1, …, y_n ∈ [0, 1]`,
`n ≥ 1`, with cell frequencies `p̂`, and every law `P` on `[0, 1]`,
`ℓ^h_n(P) ≥ n KL(p̂, P^{(h)}) - M log (n + 1)`. That `h ≥ 1` and that the observations and the law
are in `[0, 1]` is not used. -/
@[nolint unusedArguments]
theorem laplace_lower {h n : ℕ} (_hh : 1 ≤ h) (hn : 1 ≤ n) {y : ℕ → ℝ}
    (_hy : ∀ i < n, y i ∈ Set.Icc (0 : ℝ) 1) {P : Measure ℝ} [IsProbabilityMeasure P]
    (_hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ((n * klDiv (TauCeti.Probability.empiricalFiniteMeasure fun u : Fin n ↦ dyadicCell h (y u) :
        Measure (Fin (2 ^ h))) (cellLaw P h) : ℝ≥0∞) : EReal) -
      ((2 ^ h * Real.log (n + 1) : ℝ) : EReal) ≤ laplaceEvidence h n y P :=
  le_laplaceEvidence hn y P

/-- [INC-P018, proof of Lemma `lem:source`, Step 1] The evidence of at most `m` observations is at
least `-2^h log (m + 1)`. -/
lemma neg_le_laplaceEvidence {h n m : ℕ} (hnm : n ≤ m) (y : ℕ → ℝ) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ((-(2 ^ h * Real.log (m + 1)) : ℝ) : EReal) ≤ laplaceEvidence h n y P := by
  have hlog : (0 : ℝ) ≤ Real.log (m + 1) := Real.log_nonneg (by simp)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [laplaceEvidence_zero]
    exact_mod_cast neg_nonpos.2 (by positivity)
  refine le_trans ?_ (le_laplaceEvidence hn y P)
  rw [EReal.coe_neg, sub_eq_add_neg, ← zero_add (-((2 ^ h * Real.log (m + 1) : ℝ) : EReal))]
  refine add_le_add (EReal.coe_ennreal_nonneg _) (EReal.neg_le_neg_iff.2 ?_)
  rw [EReal.coe_le_coe_iff]
  gcongr

end Incognita.P018
