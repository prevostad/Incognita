/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, after `prop:dual` and `lem:finite`: the weights of the optimal alternatives

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`), which resolves the
statement correction SC4; its docstring gives the statement in words and every difference of form
with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:dual`, the paragraph "Structure of the optimal alternatives" that
follows it; Lemma `lem:finite`, the weights in the text that follows it] Let `κ > 1`,
`R = ∑_{i=1}^k p_i δ_{y_i}` with distinct `y_i` and `p_i > 0`, `Φ(λ) := ∑_i p_i log h_λ(y_i)`, and
let `λ⋆` be any maximiser of `Φ` over `Λ`. Then `h_{λ⋆}(y_i) > 0` for every `i`, and every law
`Q ∈ 𝒢` that attains `𝒦_𝒢(R)` has the density `1/h_{λ⋆}` with respect to `R` on the support of `R`,
that is `Q({y_i}) = p_i / h_{λ⋆}(y_i)` for every `i`, and its mass outside this support is on the
zeros of `h_{λ⋆}`.

Differences of form with the paper:
* `R`, `Φ` and `λ⋆` are given as in the frozen statement `finite_duality` of Lemma `lem:finite`: an
  injective `y : Fin k → ℝ`, weights `p i > 0` of sum `1`, `R = ∑ i, ofReal (p i) • δ_{y i}`, and
  `Φ` a binder with its definition as hypothesis `hΦ`, with values in `EReal` (the logarithm of a
  nonpositive number is `⊥`). A maximiser is `λ⋆ ∈ Λ` with `IsMaxOn Φ Λ λ⋆`; "the optimal dual
  function" is `h_{λ⋆}` for any such `λ⋆`.
* "An optimal alternative" is every `Q ∈ 𝒢` with `KL(R, Q) = 𝒦_𝒢(R)`, for Mathlib's `klDiv`; such a
  `Q` exists by `finite_duality`, which also says that `h_{λ⋆}` has at most two zeros.
* The density is written on the atoms, the support of `R` being `{y_1, …, y_k}` with
  `R({y_i}) = p_i`; the masses are in `ℝ≥0∞`, and the quotient is a real quotient by a positive
  number (first conjunct).
* "An atom outside this support is a zero of `h`" is: `Q` gives no mass to the complement of
  `{y_1, …, y_k} ∪ {u | h_{λ⋆}(u) = 0}`. This also says that `Q` has no diffuse part. -/
theorem Incognita.Statements.P005.optimal_law_weights {κ : ℝ} (hκ : 1 < κ) {k : ℕ}
    (y : Fin k → ℝ) (hy : Function.Injective y) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) (R : MeasureTheory.Measure ℝ)
    (hR : R = ∑ i, ENNReal.ofReal (p i) • MeasureTheory.Measure.dirac (y i))
    (Φ : ℝ × ℝ → EReal)
    (hΦ : ∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
      (if 0 < Incognita.StochasticBandits.kurtDualIntegrand κ lam (y i) then
        ((Real.log (Incognita.StochasticBandits.kurtDualIntegrand κ lam (y i)) : ℝ) : EReal)
      else ⊥))
    {lamStar : ℝ × ℝ} (hlam : lamStar ∈ Incognita.StochasticBandits.kurtDualSet κ)
    (hmax : IsMaxOn Φ (Incognita.StochasticBandits.kurtDualSet κ) lamStar) :
    (∀ i, 0 < Incognita.StochasticBandits.kurtDualIntegrand κ lamStar (y i)) ∧
      ∀ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
        InformationTheory.klDiv R Q = Incognita.StochasticBandits.normalisedKinf κ R →
          (∀ i, Q {y i} = ENNReal.ofReal
            (p i / Incognita.StochasticBandits.kurtDualIntegrand κ lamStar (y i))) ∧
          Q (Set.range y ∪
            {u : ℝ | Incognita.StochasticBandits.kurtDualIntegrand κ lamStar u = 0})ᶜ = 0 := by
  sorry
