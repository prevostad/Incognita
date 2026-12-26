/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:recursion`: the perturbed recursion reaches its fixed point

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:recursion`] Let `x`, `β`, `ω`, `F` and `z⋆` be as in Definition
`def:recursion`. There are `ϱ₀ > 0` and `C ≥ 1`, which depend only on `x`, `β` and `ω`, such that
for every `ϱ ∈ (0, ϱ₀]` and every `z_ > 0` there is an integer `k₀` with the following property. Let
`k₁ ≥ k₀` and let `(z_k)_{0 ≤ k ≤ k₁}` in `(0, 1/x²]` satisfy `z_0 ≥ z_` and
`min((1 - ϱ) x z_k, F(z_k) - ϱ) ≤ z_{k+1} ≤ F(z_k) + ϱ` for `0 ≤ k < k₁`. Then `|z_k - z⋆| ≤ C ϱ`
for every `k` with `k₀ ≤ k ≤ k₁`.

* `F` and `z⋆` are written as in `Incognita.Statements.P015.rec_fixed_point`; the paper's
  underlined `z` is `b`.
* The finite sequence is the restriction to `{0, …, k₁}` of `z : ℕ → ℝ`; nothing is assumed on the
  other values. -/
theorem Incognita.Statements.P015.rec_converges {x : ℝ} (hx : 1 < x) {β : ENNReal}
    (hβ : ENNReal.ofReal x < β) {w : ℝ} (hw : w ∈ Set.Icc 0 1)
    (hwβ : ENNReal.ofReal ((1 + w) * x) ≤ β) :
    ∃ ϱ₀ : ℝ, 0 < ϱ₀ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ ϱ ∈ Set.Ioc 0 ϱ₀, ∀ b : ℝ, 0 < b →
      ∃ k₀ : ℕ, ∀ k₁, k₀ ≤ k₁ → ∀ z : ℕ → ℝ, (∀ k ≤ k₁, z k ∈ Set.Ioc 0 (1 / x ^ 2)) → b ≤ z 0 →
        (∀ k < k₁, min ((1 - ϱ) * x * z k) (NAP.recMap x β w (z k) - ϱ) ≤ z (k + 1) ∧
          z (k + 1) ≤ NAP.recMap x β w (z k) + ϱ) →
        ∀ k, k₀ ≤ k → k ≤ k₁ → |z k - NAP.recPoint x β w| ≤ C * ϱ := by
  sorry
