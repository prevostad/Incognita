/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:mixbound`: mixture over the dual set

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Lemma `lem:mixbound`] Let `κ > 1`, `π` the uniform law on `Λ` (Lebesgue measure
restricted to `Λ`, normalised), `n ≥ 1`, `y_1, …, y_n ∈ ℝ` and `M(λ) := ∏_{i ≤ n} h_λ(y_i)`. Then
`∫_Λ M dπ ≥ max_{λ ∈ Λ} M(λ) / (e (n + 1)²)`.

Differences of form with the paper:
* `Λ` is `kurtDualSet κ ⊆ ℝ × ℝ`, `h_λ` is `kurtDualIntegrand κ λ`; the points are
  `y : Fin n → ℝ`; `M` is a binder with its definition as hypothesis `hM`.
* `π` is `(volume Λ)⁻¹ • volume.restrict Λ`, with the Lebesgue measure `volume` of `ℝ × ℝ`
  (decision 4 of `blueprint.md`); `∫_Λ M dπ` is the Bochner integral of `M` against `π`.
* "`max_{λ ∈ Λ} M(λ)`" is: some `λ⋆ ∈ Λ` maximises `M` on `Λ` (`IsMaxOn`), and the bound holds
  for `M(λ⋆)`; `e` is `Real.exp 1`. -/
theorem Incognita.Statements.P005.mixture_dual_set {κ : ℝ} (hκ : 1 < κ) {n : ℕ} (hn : 1 ≤ n)
    (y : Fin n → ℝ) (M : ℝ × ℝ → ℝ)
    (hM : ∀ lam, M lam = ∏ i, Incognita.StochasticBandits.kurtDualIntegrand κ lam (y i)) :
    ∃ lamStar ∈ Incognita.StochasticBandits.kurtDualSet κ,
      IsMaxOn M (Incognita.StochasticBandits.kurtDualSet κ) lamStar ∧
        M lamStar / (Real.exp 1 * ((n : ℝ) + 1) ^ 2) ≤
          ∫ lam, M lam ∂((MeasureTheory.volume (Incognita.StochasticBandits.kurtDualSet κ))⁻¹ •
            MeasureTheory.volume.restrict (Incognita.StochasticBandits.kurtDualSet κ)) := by
  sorry
