/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # P009, `lem:decomposition`, the margins and the hypothesis (`eq:3-D`) for `UCB-A`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:decomposition`, "Moreover"] In the notation of the lemma, with the
boundary `G(t, n) = √(2 ℓ(t, n))`: (1) on `{Z < c_s}`, `g'_s > 0`, and `g_s ≥ g'_s` if
`G(s, s) ≤ G(T, s)`; (2) for `UCB-A` with a non-decreasing level `ℓ(t) > 0` (the boundary
`G(t, n) = b_t = √(2 ℓ(t))`), (`eq:3-D`) holds and `G(s, s) = b_s ≤ b_T = G(T, s)`.

Differences of form with the paper (those of `Incognita.Statements.P009.decomposition`):
* The facts are deterministic: (1) is stated for every real `Δ` and value `z` of `Z`, every level
  `ℓ : ℕ → ℕ → ℝ`, every `T` and `1 ≤ s ≤ T - 1`, with `c_s = √s Δ - G(T, s)`,
  `g_s = Δ - (z + G(s, s)) / √s` and `g'_s = Δ - (z + G(T, s)) / √s` written out.
* In (2) the level of `UCB-A` is `ℓ : ℕ → ℝ`, positive and non-decreasing on the rounds `t ≥ 1`
  (the paper's `ℓ : ℕ_{≥1} → (0, ∞)`), its boundary `G(t, n) = √(2 ℓ(t))`; (`eq:3-D`) is written out
  as in `decomposition` (for `n, s, t ≥ 1`), for every `T ≥ 2`, and `G(s, s) ≤ G(T, s)` is stated
  for `1 ≤ s ≤ T - 1`, the counts of the lemma. -/
theorem Incognita.Statements.P009.decomposition_margins :
    (∀ (ℓ : ℕ → ℕ → ℝ) (Δ z : ℝ) (T s : ℕ), 1 ≤ s → s ≤ T - 1 →
      z < √(s : ℝ) * Δ - √(2 * ℓ T s) →
        0 < Δ - (z + √(2 * ℓ T s)) / √(s : ℝ) ∧
        (√(2 * ℓ s s) ≤ √(2 * ℓ T s) →
          Δ - (z + √(2 * ℓ T s)) / √(s : ℝ) ≤ Δ - (z + √(2 * ℓ s s)) / √(s : ℝ))) ∧
    ∀ ℓ : ℕ → ℝ, (∀ t, 1 ≤ t → 0 < ℓ t) → (∀ t t', 1 ≤ t → t ≤ t' → ℓ t ≤ ℓ t') →
      ∀ T : ℕ, 2 ≤ T →
        (∀ n s t : ℕ, 1 ≤ n → n ≤ s → s ≤ t →
          √(2 * ℓ t) * √((n : ℝ) / s) - √(2 * ℓ t) ≤
            √(2 * ℓ s) * √((n : ℝ) / s) - √(2 * ℓ s)) ∧
        (∀ n s t : ℕ, 1 ≤ s → s < n → n ≤ t → t ≤ T - 1 →
          √(2 * ℓ t) * √((n : ℝ) / s) - √(2 * ℓ t) ≤
            √(2 * ℓ T) * √((n : ℝ) / s) - √(2 * ℓ T)) ∧
        ∀ s : ℕ, 1 ≤ s → s ≤ T - 1 → √(2 * ℓ s) ≤ √(2 * ℓ T) := by
  sorry
