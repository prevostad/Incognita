/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # P004, `lem:goodpart`: the dual statistic when the good part is large

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Lemma `lem:goodpart`] Let `c > 0`, `s ≥ 1`, `z_1, …, z_s ≤ c`, and let
`B ⊆ {1, …, s}` be nonempty with `z_l < 0` for `l ∈ B`; let `k = |B|`, and assume that
`∑_{l ∉ B} z_l ≥ h` for some `h > 0`. Then
`max_{λ ∈ [0, 1/c]} ∏_{l=1}^s (1 - λ z_l) ≤ ∏_{l ∈ B} max {1, k |z_l| / h}`.

Differences of form with the paper:
* The points are `z : Fin s → ℝ` (the paper's `z_l` is `z (l - 1)`), `B` is a `Finset (Fin s)`,
  and `∑_{l ∉ B}` is the sum over its complement `Bᶜ`.
* The bound on the maximum is written for every `λ ∈ [0, 1/c]` (equivalent, and it does not need
  the maximum to be named). -/
theorem Incognita.Statements.P004.goodpart_prod_le {c : ℝ} (hc : 0 < c) {s : ℕ} (hs : 1 ≤ s)
    {z : Fin s → ℝ} (hz : ∀ l, z l ≤ c) {B : Finset (Fin s)} (hB : B.Nonempty)
    (hBneg : ∀ l ∈ B, z l < 0) {h : ℝ} (hh : 0 < h) (hgood : h ≤ ∑ l ∈ Bᶜ, z l) :
    ∀ lam ∈ Set.Icc 0 (1 / c),
      ∏ l, (1 - lam * z l) ≤ ∏ l ∈ B, max 1 (B.card * |z l| / h) := by
  sorry
