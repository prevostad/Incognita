/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmScheme

/-! # P001, `lem:K2-step`(b): what a certificate is

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-step`(b)] Let `λ, d > 0`, `n ≥ 2`, and a grid of step `h > 0` and
half-width `u_max` with `N = 2u_max/h ∈ ℕ` and nodes `u_j = -u_max + jh`. Let vectors
`ĉ^{(ab)} ∈ ℝ^{N+1}`, `a, b ≥ 1`, `a + b ≤ n + 1`, satisfy `ĉ^{(ab)} = 0` if `a + b = n + 1` and
`ĉ^{(ab)} ≤ 𝒮_{ab}(ĉ^{(a+1,b)}, ĉ^{(a,b+1)})` componentwise if `a + b ≤ n`. Then
`∑_j ĉ^{(ab)}_j χ_j ≤ Ψ_{ab}` on `ℝ` for every `(a, b)`, and
`L_ε(d, λ) ≥ ∑_j ĉ^{(11)}_j Γ_{√I_{11}}(u_j)`.

Differences of form with the paper:

* The setting of Definitions `def:K2-W` and `def:K2-step` is written as hypotheses, with
  `u_max > 0` (a half-width; equivalently `N ≥ 1`, see `twoArm_step_monotone`).
* The family `ĉ` is a function `c : ℕ → ℕ → Fin (N + 1) → ℝ`, of which only the values at
  `a, b ≥ 1`, `a + b ≤ n + 1` enter the hypotheses and the conclusion.
* `χ_j(x) = χ(x - u_j)` is `TwoArm.hat h (x - TwoArm.node umax h j)`; `Γ_{√I}` is
  `TwoArm.hatKernel h I` (the smoothing is parametrized by the variance `I = s²`); `Ψ_{ab}` is
  `TwoArm.revealRec`, `L_ε(d, λ)` is `TwoArm.revealValue d lam n` (`ε = 1/n`), `𝒮_{ab}` is
  `TwoArm.stepMap`. -/
theorem Incognita.Statements.P001.twoArm_certificate
    (d lam : ℝ) (hd : 0 < d) (hlam : 0 < lam) (n : ℕ) (hn : 2 ≤ n)
    (umax h : ℝ) (hh : 0 < h) (humax : 0 < umax) (N : ℕ) (hN : (N : ℝ) = 2 * umax / h)
    (c : ℕ → ℕ → Fin (N + 1) → ℝ)
    (hlast : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b = n + 1 → c a b = 0)
    (hstep : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ n →
      c a b ≤ Incognita.StochasticBandits.TwoArm.stepMap d lam n umax h N a b
        (c (a + 1) b) (c a (b + 1))) :
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ n + 1 → ∀ x : ℝ,
      ∑ j, c a b j * Incognita.StochasticBandits.TwoArm.hat h
          (x - Incognita.StochasticBandits.TwoArm.node umax h j) ≤
        Incognita.StochasticBandits.TwoArm.revealRec d lam n a b x) ∧
    ∑ j, c 1 1 j * Incognita.StochasticBandits.TwoArm.hatKernel h
        (Incognita.StochasticBandits.TwoArm.latticeClock lam n 1 1).toNNReal
        (Incognita.StochasticBandits.TwoArm.node umax h j) ≤
      Incognita.StochasticBandits.TwoArm.revealValue d lam n := by
  sorry
