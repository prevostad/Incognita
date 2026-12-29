/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.FollowTheGame
public import Incognita.StochasticBandits.Minimax

/-! # P017, `lem:virtual`(ii): the deviations of a virtual reward -/

@[expose] public section

/-- [INC-P017, Lemma `lem:virtual`(ii)] There is a constant `c > 0`, which depends only on the
parameters `a, b, σ̄, σ_p` and `δ ∈ (0, 1)`, such that, for the virtual reward `Z` of a block of
size `B ≥ 1` of an arm whose law `ν`, of mean `μ`, satisfies Assumption `ass:blocks`,
`ℙ(|Z - Bμ| > B^{1/2 + 1/16}) ≤ 2 exp(-c B^{1/8})`.

Differences of form with the paper: those of the frozen statement `virtual_domination`
(Lemma `lem:virtual`(i)).

* The conditions of Assumption `ass:blocks` on the laws of the class are
  `ν ∈ subGaussClass a b σbar σp`, with `0 < σ̄` (the convention of Definition `def:regular`). The
  integer `m` of the assumption does not appear in the lemma, and `c` does not depend on it, nor on
  `K` (the lemma is about one arm).
* The law of `Z` is `LimitGame.virtualLaw ν σbar δ B` (Definition `def:virtual`).
  That `ν` is a probability measure is a part of `subGaussClass`.
* The inequality is in `[0, ∞]`. -/
theorem Incognita.Statements.P017.virtual_tail
    {a b σbar σp δ : ℝ} (hσ : 0 < σbar) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ ν ∈ Incognita.StochasticBandits.subGaussClass a b σbar σp,
      ∀ B : ℕ, 1 ≤ B →
        Incognita.StochasticBandits.LimitGame.virtualLaw ν σbar δ B
            {z | (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < |z - B * ∫ x, x ∂ν|} ≤
          ENNReal.ofReal (2 * Real.exp (-c * (B : ℝ) ^ (1 / 8 : ℝ))) := by
  sorry
