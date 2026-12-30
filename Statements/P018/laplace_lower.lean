/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LaplaceEvidence

/-! # P018, `lem:laplace`(a): the Laplace evidence against the best fit -/

@[expose] public section

open MeasureTheory InformationTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:laplace`(a)] Let `h ≥ 1` and `M = 2^h`. For all `y_1, …, y_n ∈ [0, 1]`,
`n ≥ 1`, with cell frequencies `p̂`, and every law `P` on `[0, 1]`,
`ℓ^h_n(P) ≥ n KL(p̂, P^{(h)}) - M log (n + 1)`.

Form: the observations are `y 0, …, y (n - 1)`. The law `p̂` is TauCeti's empirical law of the
cells observed, whose masses are the frequencies `cellFreq h y n`
(`measureReal_empiricalFiniteMeasure_dyadicCell`). The inequality is in `[-∞, ∞]`: both the
divergence and the evidence may be `∞`. -/
theorem laplace_lower {h n : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) {y : ℕ → ℝ}
    (hy : ∀ i < n, y i ∈ Set.Icc (0 : ℝ) 1) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ((n * klDiv (TauCeti.Probability.empiricalFiniteMeasure fun u : Fin n ↦ dyadicCell h (y u) :
        Measure (Fin (2 ^ h))) (cellLaw P h) : ℝ≥0∞) : EReal) -
      ((2 ^ h * Real.log (n + 1) : ℝ) : EReal) ≤ laplaceEvidence h n y P := by
  sorry

end Incognita.Statements.P018
