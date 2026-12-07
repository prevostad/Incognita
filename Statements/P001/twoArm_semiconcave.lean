/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmScheme

/-! # P001, `lem:K2-semi`: semiconcavity of the block-revealing recursion

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open Filter Topology

/-- [INC-P001, Lemma `lem:K2-semi`] Let `λ, d > 0`, `n ≥ 2`, and let `Ψ_{ab}` be the
block-revealing recursion of Definition `def:K2-W`. For every `(a, b)`, `Ψ_{ab}` is continuous and,
at every `u ∈ ℝ`,
`limsup_{η → 0} (Ψ_{ab}(u + η) + Ψ_{ab}(u - η) - 2Ψ_{ab}(u)) / η² ≤ 4d² Ψ_{ab}(u)`.
Consequently, if `x_0 < x_1` and `x_1 - x_0 = h`, then for every `x ∈ [x_0, x_1]`,
`Ψ_{ab}(x) ≥ (chord of Ψ_{ab} between x_0 and x_1)(x) - (d² h² / 2) sup_{[x_0, x_1]} Ψ_{ab}`.

Differences of form with the paper:

* The setting of Definition `def:K2-W` (`λ, d > 0`, `n ≥ 2`, `a, b ≥ 1`, `a + b ≤ n + 1`) is
  written as hypotheses; `Ψ_{ab}` is `TwoArm.revealRec d lam n a b`.
* The `limsup` (in `ℝ`, where it may be `-∞`) is in eventual form: for every `c > 4d² Ψ_{ab}(u)`,
  the second difference quotient is at most `c` for all `η ≠ 0` close enough to `0`
  (`𝓝[≠] 0`).
* The chord is `Ψ(x_0) + (x - x_0)/(x_1 - x_0) (Ψ(x_1) - Ψ(x_0))`; `h` is written `x_1 - x_0`; the
  supremum is `sSup` of the image of `[x_0, x_1]` (a compact set, on which `Ψ_{ab}` is continuous by
  the first claim, so the supremum is a maximum and not a junk value). -/
theorem Incognita.Statements.P001.twoArm_semiconcave
    (d lam : ℝ) (hd : 0 < d) (hlam : 0 < lam) (n : ℕ) (hn : 2 ≤ n)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n + 1) :
    Continuous (Incognita.StochasticBandits.TwoArm.revealRec d lam n a b) ∧
    (∀ u c : ℝ, 4 * d ^ 2 * Incognita.StochasticBandits.TwoArm.revealRec d lam n a b u < c →
      ∀ᶠ η in 𝓝[≠] (0 : ℝ),
        (Incognita.StochasticBandits.TwoArm.revealRec d lam n a b (u + η) +
            Incognita.StochasticBandits.TwoArm.revealRec d lam n a b (u - η) -
            2 * Incognita.StochasticBandits.TwoArm.revealRec d lam n a b u) / η ^ 2 ≤ c) ∧
    ∀ x₀ x₁ : ℝ, x₀ < x₁ → ∀ x ∈ Set.Icc x₀ x₁,
      Incognita.StochasticBandits.TwoArm.revealRec d lam n a b x₀ +
          (x - x₀) / (x₁ - x₀) * (Incognita.StochasticBandits.TwoArm.revealRec d lam n a b x₁ -
            Incognita.StochasticBandits.TwoArm.revealRec d lam n a b x₀) -
          d ^ 2 * (x₁ - x₀) ^ 2 / 2 *
            sSup (Incognita.StochasticBandits.TwoArm.revealRec d lam n a b '' Set.Icc x₀ x₁) ≤
        Incognita.StochasticBandits.TwoArm.revealRec d lam n a b x := by
  sorry
