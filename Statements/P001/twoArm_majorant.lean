/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmScheme

/-! # P001, `lem:K2-upper`: an explicit majorant of the block-revealing recursion

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:K2-upper`] Let `λ, d > 0`, `n ≥ 2` and `ε = 1/n`, and let `Ψ_{ab}` be the
block-revealing recursion of Definition `def:K2-W`. For all `(a, b)` with `a + b ≤ n + 1` and all
`u ∈ ℝ`, `Ψ_{ab}(u) ≤ T^rem_{ab} min_l g_l(u, I_{ab}) = T^rem_{ab} d e^{-2d|u| - 2d² I_{ab}}`.

Differences of form with the paper:

* The setting of Definition `def:K2-W` (`λ, d > 0`, `n ≥ 2` an integer, `a, b ≥ 1`) is written
  as hypotheses; `ε = 1/n` is not a separate variable.
* `Ψ_{ab}` is `TwoArm.revealRec d lam n a b`, `I_{ab}` is `TwoArm.latticeClock lam n a b`,
  `T^rem_{ab} = (n + 1 - a - b) ε` is `TwoArm.timeLeft n a b`, `g_1, g_2` are `TwoArm.costRate1`,
  `TwoArm.costRate2`.
* The chain `≤ … = …` is two conjuncts: the inequality and the equality. -/
theorem Incognita.Statements.P001.twoArm_majorant
    (d lam : ℝ) (hd : 0 < d) (hlam : 0 < lam) (n : ℕ) (hn : 2 ≤ n)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n + 1) (u : ℝ) :
    Incognita.StochasticBandits.TwoArm.revealRec d lam n a b u ≤
        Incognita.StochasticBandits.TwoArm.timeLeft n a b *
          min (Incognita.StochasticBandits.TwoArm.costRate1 d u
              (Incognita.StochasticBandits.TwoArm.latticeClock lam n a b))
            (Incognita.StochasticBandits.TwoArm.costRate2 d u
              (Incognita.StochasticBandits.TwoArm.latticeClock lam n a b)) ∧
      Incognita.StochasticBandits.TwoArm.timeLeft n a b *
          min (Incognita.StochasticBandits.TwoArm.costRate1 d u
              (Incognita.StochasticBandits.TwoArm.latticeClock lam n a b))
            (Incognita.StochasticBandits.TwoArm.costRate2 d u
              (Incognita.StochasticBandits.TwoArm.latticeClock lam n a b)) =
        Incognita.StochasticBandits.TwoArm.timeLeft n a b * d *
          Real.exp (-2 * d * |u| - 2 * d ^ 2 *
            Incognita.StochasticBandits.TwoArm.latticeClock lam n a b) := by
  sorry
