/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # P009, `lem:decomposition`, "Moreover": the margins, and (`eq:3-D`) for `UCB-A`

[INC-P009, Lemma `lem:decomposition`, last paragraph]. With a boundary `G(t, n) = √(2 ℓ(t, n))`,
`c_s = √s Δ - G(T, s)`, `g_s = Δ - (Z + G(s, s)) / √s` and `g'_s = Δ - (Z + G(T, s)) / √s`:

1. on `{Z < c_s}`, `g'_s > 0`, and `g_s ≥ g'_s` when `G(s, s) ≤ G(T, s)`;
2. for `UCB-A`, whose boundary `G(t, n) = b_t = √(2 ℓ(t))` does not depend on the count, with a
   non-decreasing level `ℓ(t) > 0`, the hypothesis (`eq:3-D`) of the lemma holds and
   `G(s, s) ≤ G(T, s)`.

The facts are deterministic. With `D_t(n, s) = b_t (√(n / s) - 1)`, (`eq:3-D`) follows from the sign
of `√(n / s) - 1` (non-positive for `n ≤ s`, positive for `n > s`) and the monotonicity of `b_t`.
-/

@[expose] public section

open Real

namespace Incognita.P009

/-- [INC-P009, Lemma `lem:decomposition`, "Moreover"] In the notation of the lemma, with the
boundary `G(t, n) = √(2 ℓ(t, n))`: (1) on `{Z < c_s}`, `g'_s > 0`, and `g_s ≥ g'_s` if
`G(s, s) ≤ G(T, s)`; (2) for `UCB-A` with a non-decreasing level `ℓ(t) > 0` (the boundary
`G(t, n) = b_t = √(2 ℓ(t))`), (`eq:3-D`) holds and `G(s, s) = b_s ≤ b_T = G(T, s)`.

(1) divides `z + G(T, s) < √s Δ` by `√s > 0`; (2) writes `D_t(n, s) = b_t (√(n / s) - 1)`, with
`√(n / s) ≤ 1` when `n ≤ s` and `√(n / s) > 1` when `s < n` (the positivity of the level is not
used). -/
theorem decomposition_margins :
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
  refine ⟨fun ℓ Δ z T s hs _ hz ↦ ?_, fun ℓ _ hmono T _ ↦ ?_⟩
  · have hsq : 0 < √(s : ℝ) := sqrt_pos.2 (by exact_mod_cast hs)
    refine ⟨?_, fun hG ↦ ?_⟩
    · rw [sub_pos, div_lt_iff₀ hsq]
      linarith
    · gcongr
  · -- `b_t` is non-decreasing on the rounds `t ≥ 1`
    have hb : ∀ t t', 1 ≤ t → t ≤ t' → √(2 * ℓ t) ≤ √(2 * ℓ t') := fun t t' ht htt' ↦
      sqrt_le_sqrt (by linarith [hmono t t' ht htt'])
    refine ⟨fun n s t hn hns hst ↦ ?_, fun n s t hs hsn hnt htT ↦ ?_,
      fun s hs hsT ↦ hb s T hs (by omega)⟩
    · have hs0 : (0 : ℝ) < s := by exact_mod_cast hn.trans hns
      have hr : √((n : ℝ) / s) ≤ 1 := sqrt_le_one.2 <| (div_le_one hs0).2 (by exact_mod_cast hns)
      nlinarith [hb s t (hn.trans hns) hst]
    · have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
      have hr : 1 ≤ √((n : ℝ) / s) :=
        one_le_sqrt.2 <| (one_le_div hs0).2 (by exact_mod_cast hsn.le)
      nlinarith [hb t T (hs.trans (hsn.le.trans hnt)) (by omega)]

end Incognita.P009
