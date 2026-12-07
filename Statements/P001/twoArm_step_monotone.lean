/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmScheme

/-! # P001, `lem:K2-step`(a): monotonicity of the step map of the minorant scheme

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-step`(a)] Let `λ, d > 0`, `n ≥ 2`, a grid of step `h > 0` and
half-width `u_max` with `N = 2u_max/h ∈ ℕ`, and `(a, b)` with `a + b ≤ n`; let `𝒮_{ab}` be the step
map of Definition `def:K2-step`. If `c' ≤ c̃'` and `c'' ≤ c̃''` componentwise, then
`𝒮_{ab}(c', c'') ≤ 𝒮_{ab}(c̃', c̃'')`. If `D ≥ 0`, then
`𝒮_{ab}(c' - D𝟙, c'' - D𝟙) ≥ 𝒮_{ab}(c', c'') - D𝟙`.

Differences of form with the paper:

* The setting of Definitions `def:K2-W` and `def:K2-step` (`λ, d > 0`, `n ≥ 2`, `a, b ≥ 1`,
  `a + b ≤ n`, `h > 0`, `N = 2u_max/h` a natural number) is written as hypotheses, with
  `u_max > 0` (a half-width; equivalently `N ≥ 1`, so that every node lies in a grid cell and the
  maximum over the cells containing it, in `e^{ab}_i`, is over a nonempty set).
* `𝒮_{ab}` is `TwoArm.stepMap d lam n umax h N a b`; vectors of `ℝ^{N+1}` are
  `Fin (N + 1) → ℝ`, ordered componentwise; `c̃', c̃''` are written `e', e''`, and `D𝟙` is the
  constant vector `fun _ ↦ D`. -/
theorem Incognita.Statements.P001.twoArm_step_monotone
    (d lam : ℝ) (hd : 0 < d) (hlam : 0 < lam) (n : ℕ) (hn : 2 ≤ n)
    (umax h : ℝ) (hh : 0 < h) (humax : 0 < umax) (N : ℕ) (hN : (N : ℝ) = 2 * umax / h)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n) :
    (∀ c' c'' e' e'' : Fin (N + 1) → ℝ, c' ≤ e' → c'' ≤ e'' →
      Incognita.StochasticBandits.TwoArm.stepMap d lam n umax h N a b c' c'' ≤
        Incognita.StochasticBandits.TwoArm.stepMap d lam n umax h N a b e' e'') ∧
    ∀ (c' c'' : Fin (N + 1) → ℝ) (D : ℝ), 0 ≤ D →
      Incognita.StochasticBandits.TwoArm.stepMap d lam n umax h N a b c' c'' - (fun _ ↦ D) ≤
        Incognita.StochasticBandits.TwoArm.stepMap d lam n umax h N a b
          (c' - fun _ ↦ D) (c'' - fun _ ↦ D) := by
  sorry
