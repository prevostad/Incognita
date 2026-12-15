/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:finite`: duality for finitely supported laws

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:finite`] Let `κ > 1`, `R = ∑_{i=1}^k p_i δ_{y_i}` with distinct `y_i` and
`p_i > 0`, and `Φ(λ) := ∑_i p_i log h_λ(y_i)`. Then `Φ` attains its maximum on `Λ`, and
`𝒦_𝒢(R) = max_{λ ∈ Λ} Φ(λ)`. Moreover the infimum defining `𝒦_𝒢(R)` is attained by a law of the
form `∑_i w_i δ_{y_i} + ∑_{u ∈ A} β_u δ_u`, where `A` is the set of zeros of `h_{λ⋆}` for any
maximiser `λ⋆` of `Φ`, and has at most two points.

Differences of form with the paper:
* The points are an injective `y : Fin k → ℝ`, the weights `p : Fin k → ℝ` with `p i > 0` and
  `∑ p i = 1` (`R` is a law), and `R = ∑ i, ofReal (p i) • δ_{y i}`.
* `Φ` is a binder with its definition as hypothesis `hΦ`, with values in `EReal`:
  `Φ(λ) = ∑ i, p i * log h_λ(y i)`, the logarithm of a nonpositive number being `⊥` (the paper's
  `log 0 = -∞`; on `Λ`, `h_λ ≥ 0`).
* `Λ` is `kurtDualSet κ`, `h_λ` is `kurtDualIntegrand κ λ`, `𝒢` is `normalisedKurtosisLaws κ`,
  `𝒦_𝒢` is `normalisedKinf κ` (seen in `EReal`), `KL` is Mathlib's `klDiv`. "`Φ` attains its maximum
  on `Λ` and `𝒦_𝒢(R)` is it" is `IsGreatest (Φ '' Λ) 𝒦_𝒢(R)`; a maximiser is `λ⋆ ∈ Λ` with
  `IsMaxOn Φ Λ λ⋆`.
* "For any maximiser": for every maximiser `λ⋆`, the set `A = {u | h_{λ⋆}(u) = 0}` has at most two
  points (`encard ≤ 2`), and some `Q ∈ 𝒢` with `KL(R, Q) = 𝒦_𝒢(R)` gives no mass outside
  `{y_i} ∪ A` (a law of the displayed form, with `w_i, β_u ≥ 0`). -/
theorem Incognita.Statements.P005.finite_duality {κ : ℝ} (hκ : 1 < κ) {k : ℕ} (y : Fin k → ℝ)
    (hy : Function.Injective y) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (R : MeasureTheory.Measure ℝ)
    (hR : R = ∑ i, ENNReal.ofReal (p i) • MeasureTheory.Measure.dirac (y i))
    (Φ : ℝ × ℝ → EReal)
    (hΦ : ∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
      (if 0 < Incognita.StochasticBandits.kurtDualIntegrand κ lam (y i) then
        ((Real.log (Incognita.StochasticBandits.kurtDualIntegrand κ lam (y i)) : ℝ) : EReal)
      else ⊥)) :
    IsGreatest (Φ '' Incognita.StochasticBandits.kurtDualSet κ)
        ((Incognita.StochasticBandits.normalisedKinf κ R : ENNReal) : EReal) ∧
      ∀ lamStar ∈ Incognita.StochasticBandits.kurtDualSet κ,
        IsMaxOn Φ (Incognita.StochasticBandits.kurtDualSet κ) lamStar →
          {u : ℝ | Incognita.StochasticBandits.kurtDualIntegrand κ lamStar u = 0}.encard ≤ 2 ∧
          ∃ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
            InformationTheory.klDiv R Q = Incognita.StochasticBandits.normalisedKinf κ R ∧
            Q (Set.range y ∪
              {u : ℝ | Incognita.StochasticBandits.kurtDualIntegrand κ lamStar u = 0})ᶜ = 0 := by
  sorry
