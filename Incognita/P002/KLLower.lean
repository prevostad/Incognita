/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli

/-! # P002: a lower bound on the binary divergence

Proof of [INC-P002, lem:kl-lower] (`kl_lower`): `kl(p, p̃) ≥ p log (1/p̃) - log 2`, from the
decomposition `kl(p, p̃) = -h(p) - p log p̃ - (1 - p) log (1 - p̃)` (Statlib's
`klBerReal_eq_neg_binEntropy_sub`) for `p̃ ∈ (0, 1)`, with `h(p) ≤ log 2` and
`(1 - p) log (1 - p̃) ≤ 0`; the endpoints `p̃ ∈ {0, 1}` are checked directly.
-/

@[expose] public section

open Real

open scoped ENNReal

namespace Incognita.P002

/-- [INC-P002, Lemma `lem:kl-lower`] `kl(p, p̃) ≥ p log (1/p̃) - log 2` for `p, p̃ ∈ [0,1]`, with
the right-hand side `∞` when `p̃ = 0 < p`. -/
theorem kl_lower {p p' : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) :
    (if p' = 0 ∧ 0 < p then ∞ else ENNReal.ofReal (p * Real.log (1 / p') - Real.log 2)) ≤
      LMLExplore.klBer p p' := by
  split_ifs with h
  · rw [(LMLExplore.klBer_eq_top_iff hp hp').2 (Or.inl ⟨h.1, h.2.ne'⟩)]
  by_cases htop : LMLExplore.klBer p p' = ∞
  · rw [htop]; exact le_top
  rw [LMLExplore.klBer_eq_ofReal_klBerReal hp hp' htop]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases hp'.1.eq_or_lt with h0 | h0
  · -- `p̃ = 0`, so `p = 0`
    have hp0 : p = 0 := le_antisymm (not_lt.1 fun hp0 ↦ h ⟨h0.symm, hp0⟩) hp.1
    subst hp0; rw [← h0, InformationTheory.klBerReal_self]
    simp only [zero_mul, zero_sub, neg_nonpos]
    exact hlog2.le
  rcases hp'.2.eq_or_lt with h1 | h1
  · -- `p̃ = 1`, so `p = 1` (the divergence is finite)
    have hp1 : p = 1 := by
      by_contra hp1
      exact htop ((LMLExplore.klBer_eq_top_iff hp hp').2 (Or.inr ⟨h1, hp1⟩))
    subst hp1; rw [h1, InformationTheory.klBerReal_self]
    simp only [div_one, Real.log_one, mul_zero, zero_sub, neg_nonpos]
    exact hlog2.le
  rw [InformationTheory.klBerReal_eq_neg_binEntropy_sub h0.ne' h1.ne, one_div, Real.log_inv]
  have hb := Real.binEntropy_le_log_two (p := p)
  have hl : Real.log (1 - p') ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hp.2) hl]

end Incognita.P002
