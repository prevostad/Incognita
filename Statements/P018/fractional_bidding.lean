/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

/-! # P018, `lem:bidding`: fractional online bidding -/

@[expose] public section

open Finset

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:bidding`] Let `d ≥ 1`, `γ > 1`, `π_a = γ^a` for `a ∈ [d]` and
`ι = min_{n ≥ 1} γ^n / n`. Let `β > 0`, and let `(q_k(a))_{k,a ∈ [d]}` be nonnegative numbers with
(B1) `q_k(a)` is nondecreasing in `a`, for every `k`;
(B2) `∑_{k ≥ a} q_k(a) ≥ 1` for every `a`;
(B3) `∑_k π_k q_k(a) ≤ β π_a` for every `a`. Then `β ≥ d ι / ((γ - 1) d + 1)`.

Form: the goods and the stages are indexed from `0` by `Fin d`, so `π_a` is `γ ^ (a + 1)`. The
minimum is written as an infimum over the positive integers; it is attained since `γ^n / n → ∞`.
-/
theorem fractional_bidding {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 1 < γ) {β : ℝ} (hβ : 0 < β)
    {q : Fin d → Fin d → ℝ} (hq : ∀ k a, 0 ≤ q k a) (hB1 : ∀ k, Monotone (q k))
    (hB2 : ∀ a, 1 ≤ ∑ k ∈ Ici a, q k a)
    (hB3 : ∀ a : Fin d, ∑ k : Fin d, γ ^ ((k : ℕ) + 1) * q k a ≤ β * γ ^ ((a : ℕ) + 1)) :
    d * (⨅ n : ℕ+, γ ^ (n : ℕ) / (n : ℝ)) / ((γ - 1) * d + 1) ≤ β := by
  sorry

end Incognita.Statements.P018
