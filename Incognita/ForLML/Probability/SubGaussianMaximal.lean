/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.Probability.Martingale.SubGaussian

/-! # Two-sided maximal inequality for independent sub-Gaussian sums

Complement to LMLExplore's `LMLExplore.Probability.Martingale.SubGaussian`, whose
`LMLExplore.measure_exists_le_sum_le_of_iIndepFun` is the one-sided maximal inequality for
independent sub-Gaussian variables: its two-sided form, applied to `X` and `-X`.

## Main statements

* `Incognita.measure_exists_le_abs_sum_le_of_iIndepFun`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

open scoped ENNReal NNReal

namespace Incognita

section Maximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The two-sided **maximal inequality for independent sub-Gaussian sums**:
`P(∃ n ≤ N, ε ≤ |∑ k < n, X k|) ≤ 2 exp (-ε ^ 2 / (2 N c))`. -/
lemma measure_exists_le_abs_sum_le_of_iIndepFun {X : ℕ → Ω → ℝ} {c : ℝ≥0}
    (h_indep : iIndepFun X P) (hX : ∀ n, HasSubgaussianMGF (X n) c P) {ε : ℝ} (hε : 0 ≤ ε)
    (N : ℕ) :
    P {ω | ∃ n ≤ N, ε ≤ |∑ k ∈ range n, X k ω|} ≤
      ENNReal.ofReal (2 * exp (-ε ^ 2 / (2 * N * c))) := by
  have h1 := LMLExplore.measure_exists_le_sum_le_of_iIndepFun h_indep hX hε N
  have h2 := LMLExplore.measure_exists_le_sum_le_of_iIndepFun (X := fun n ω ↦ -X n ω)
    (h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg) (fun n ↦ (hX n).neg) hε N
  calc P {ω | ∃ n ≤ N, ε ≤ |∑ k ∈ range n, X k ω|}
      ≤ P ({ω | ∃ n ≤ N, ε ≤ ∑ k ∈ range n, X k ω} ∪
          {ω | ∃ n ≤ N, ε ≤ ∑ k ∈ range n, -X k ω}) := by
        refine measure_mono fun ω ⟨n, hn, h⟩ ↦ ?_
        rcases le_abs'.1 h with h | h
        · exact Or.inr ⟨n, hn, by rw [sum_neg_distrib]; linarith⟩
        · exact Or.inl ⟨n, hn, h⟩
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (exp (-ε ^ 2 / (2 * N * c))) +
          ENNReal.ofReal (exp (-ε ^ 2 / (2 * N * c))) := add_le_add h1 h2
    _ = _ := by rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]; ring_nf

end Maximal

end Incognita
