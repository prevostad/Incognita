/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `prop:dual`(v): the dual formula (`eq:dual`) for `𝒦`

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Proposition `prop:dual`(v), (`eq:dual`)] Let `κ > 1`. For every law `P` and every
`μ ∈ ℝ` (with `X ∼ P`),
`𝒦(P, μ) = inf_{c > μ, s > 0} sup_{λ ∈ int Λ} E_P log (1 + λ₁ (X - c)/s + λ₂ φ_κ((X - c)/s))`.

Differences of form with the paper:
* A law is a probability measure `P` on `ℝ`; `𝒦(P, μ)` is LMLExplore's `dInf (kurtosisLaws κ) P μ`
  (in `ℝ≥0∞`), seen in `EReal`; `Λ` is `kurtDualSet κ ⊆ ℝ × ℝ` and `int Λ` its interior.
* The expectation is the dual objective `kurtDualObjective κ R λ = E_R log h_λ(Y)` (decision 5 of
  `blueprint.md`, in `EReal`, `log 0 = -∞`) at the law `R = τ_{c,s} P = P.map (fun x ↦ (x - c)/s)`
  of `Y = (X - c)/s`: by the change of variables, `E_R log h_λ(Y)` is the paper's
  `E_P log h_λ((X - c)/s)`, `h_λ(y) = 1 + λ₁ y + λ₂ φ_κ(y)`.
* The infima and suprema are iterated `⨅` and `⨆` in `EReal`. -/
theorem Incognita.Statements.P005.kinf_dual {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P] (μ : ℝ) :
    ((LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ : ENNReal) :
        EReal) =
      ⨅ c ∈ Set.Ioi μ, ⨅ s ∈ Set.Ioi (0 : ℝ),
        ⨆ lam ∈ interior (Incognita.StochasticBandits.kurtDualSet κ),
          Incognita.StochasticBandits.kurtDualObjective κ (P.map fun x ↦ (x - c) / s) lam := by
  sorry
