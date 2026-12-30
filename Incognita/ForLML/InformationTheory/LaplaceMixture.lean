/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.InformationTheory.LaplaceMixture

/-! # The loss of Laplace's rule of succession

A lemma of LMLExplore's newest version that the pinned one lacks.

## Main statements

* `LMLExplore.prod_le_choose_mul_prod_laplacePredictor`: for `u ≥ 0` of sum at most `1` on `m`
  letters, `∏_{t < n} u(ξ t) ≤ binom(m + n - 1, n) ∏_{t < n} q_t(ξ t)`, where `q` is the rule of
  succession. -/

public section

open Finset Learning

open scoped Nat

namespace LMLExplore

variable {α Ω : Type*} [Fintype α] [DecidableEq α] {ξ : ℕ → Ω → α}

-- upstream: LMLExplore prod_le_choose_mul_prod_laplacePredictor
/-- **The loss of Laplace's rule of succession.** Let `u ≥ 0` have sum at most `1` on the alphabet
`α` of `m` letters. The likelihood `∏_{t < n} u(ξ t)` of a word is at most `binom(m + n - 1, n)`
times its likelihood under the rule of succession. -/
theorem prod_le_choose_mul_prod_laplacePredictor {u : α → ℝ} (hu : ∀ a, 0 ≤ u a)
    (hsum : ∑ a, u a ≤ 1) (n : ℕ) (ω : Ω) :
    ∏ t ∈ range n, u (ξ t ω) ≤ ((Fintype.card α + n - 1).choose n : ℝ) *
      ∏ t ∈ range n, laplacePredictor ξ t ω (ξ t ω) := by
  have : Nonempty α := ⟨ξ 0 ω⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := α))
  have h1 := prod_apply_le_prod_typeCount_div_pow hu hsum fun t : Fin n ↦ ξ t ω
  rw [Fin.prod_univ_eq_prod_range (fun t ↦ u (ξ t ω))] at h1
  simp_rw [typeCount_eq_pullCount] at h1
  have h2 := Nat.prod_div_pow_le_prod_factorial_div (R := ℝ) univ fun a ↦ pullCount ξ a n ω
  rw [sum_pullCount] at h2
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  have hasc : ((Fintype.card α).ascFactorial n : ℝ) =
      n ! * ((Fintype.card α + n - 1).choose n : ℝ) := by
    rw [hk, Nat.ascFactorial_eq_factorial_mul_choose, show k + 1 + n - 1 = k + n by omega]
    push_cast
    rfl
  have hc : ((Fintype.card α + n - 1).choose n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  refine (h1.trans h2).trans_eq ?_
  rw [prod_range_laplacePredictor, hasc]
  field_simp

end LMLExplore
