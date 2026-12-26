/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `thm:lower`: (iii), the value of the supremum in the Gaussian case

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Theorem `thm:lower`(iii)] In the Gaussian case, for `x > 1`, `β > 0`, `μ ∈ [0, 1]^α`
with `μ⋆ < 1` and a sub-optimal arm `a`, the supremum of Theorem `thm:lower`(ii) equals
`(2 / Δ_a²) x² (x + β) / (1 + β)`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* The supremum is written as in `Incognita.Statements.P015.lower_limsup`, for `ρ = gaussianReal 0 1`
  and `J = [0, 1]`. It involves neither the grid nor the learner, so their hypotheses are absent.
  `Δ_a` is `(⨆ c, μ c) - μ a`. -/
theorem Incognita.Statements.P015.lower_sup_gaussian {α : Type*} [Fintype α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x) {β : ℝ} (hβ : 0 < β)
    {μ : α → ℝ} (hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) (hM : ⨆ c, μ c < 1)
    {a : α} (ha : μ a < ⨆ c, μ c) :
    (⨆ p : Set.Icc (μ a) (⨆ c, μ c) × Set.Ico (μ a) (⨆ c, μ c),
      x ^ 3 / (tiltCost (gaussianReal 0 1) β (⨆ c, μ c) (μ a) p.2 +
        (x - 1) * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) p.1 p.2)) =
      2 / ((⨆ c, μ c) - μ a) ^ 2 * x ^ 2 * ((x + β) / (1 + β)) := by
  sorry
