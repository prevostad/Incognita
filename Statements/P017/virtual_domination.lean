/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.FollowTheGame
public import Incognita.StochasticBandits.Minimax

/-! # P017, `lem:virtual`(i): a virtual reward is dominated by a Gaussian law -/

@[expose] public section

/-- [INC-P017, Lemma `lem:virtual`(i)] There is a constant `C > 0`, which depends only on the
parameters `a, b, σ̄, σ_p` and `δ ∈ (0, 1)`, such that, for the virtual reward `Z` of a block of
size `B ≥ 1` of an arm whose law `ν`, of mean `μ`, satisfies Assumption `ass:blocks`, and for every
Borel set `A ⊆ {z : |z - Bμ| ≤ 3 B^{1/2 + 1/16}}`,
`ℙ(Z ∈ A) ≤ (1 + C B^{-1/8}) 𝒩(Bμ, B(σ̄² + δ))(A)`.

Differences of form with the paper:

* The conditions of Assumption `ass:blocks` on the laws of the class are
  `ν ∈ subGaussClass a b σbar σp`; the class of the paper is any subset of it. `0 < σ̄` is the
  convention of Definition `def:regular`. No relation between `a` and `b`, or between `σ̄` and
  `σ_p`, is assumed, as in the paper. The integer `m` of the assumption does not appear in the
  lemma, and the paper says that `C` does not depend on it.
* The paper lets `C` depend on `K` too. The lemma is about one arm, so there is no `K` here.
* The law of `Z` is `LimitGame.virtualLaw ν σbar δ B` (Definition `def:virtual`): the image, by the
  virtual reward, of independent rewards of law `ν` and an independent standard Gaussian noise.
  That `ν` is a probability measure is a part of `subGaussClass`.
* The variance `B(σ̄² + δ)` is a nonnegative real, by `Real.toNNReal`. The inequality is in
  `[0, ∞]`. -/
theorem Incognita.Statements.P017.virtual_domination
    {a b σbar σp δ : ℝ} (hσ : 0 < σbar) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν ∈ Incognita.StochasticBandits.subGaussClass a b σbar σp,
      ∀ B : ℕ, 1 ≤ B →
      ∀ A : Set ℝ, MeasurableSet A →
        A ⊆ {z | |z - B * ∫ x, x ∂ν| ≤ 3 * (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)} →
        Incognita.StochasticBandits.LimitGame.virtualLaw ν σbar δ B A ≤
          ENNReal.ofReal (1 + C * (B : ℝ) ^ (-(1 / 8) : ℝ)) *
            ProbabilityTheory.gaussianReal (B * ∫ x, x ∂ν)
              (B * (σbar ^ 2 + δ)).toNNReal A := by
  sorry
