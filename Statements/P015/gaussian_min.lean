/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit

/-! # P015, `lem:gaussmin`: the cheapest path in the Gaussian case

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:gaussmin`] In the Gaussian case, let `β > 0`, `0 < n' < n` and let `a` be
a sub-optimal arm. The minimum of `n' Φ₁(ξ) + (n - n') Φ₂(r, ξ)` over `r ∈ [μ_a, μ⋆]` and
`ξ ∈ [μ_a, μ⋆)` is attained, and equals `(Δ_a² / 2) (1 + β) n n' / (n + β n')`. At the minimiser,
`Φ₁(ξ) > Φ₂(r, ξ) > 0`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* `n` and `n'` are real numbers. The pair `(r, ξ)` is `p : ℝ × ℝ`.
* "The minimiser" says that there is only one: the statement gives a minimiser with the value and
  the two inequalities, and says that every minimiser is equal to it. -/
theorem Incognita.Statements.P015.gaussian_min {α : Type*} [Fintype α]
    (hK : 2 ≤ Fintype.card α) {β : ℝ} (hβ : 0 < β) {n n' : ℝ} (hn' : 0 < n') (hn : n' < n)
    {μ : α → ℝ} (hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) {a : α} (ha : μ a < ⨆ c, μ c) :
    ∃ p ∈ Set.Icc (μ a) (⨆ c, μ c) ×ˢ Set.Ico (μ a) (⨆ c, μ c),
      IsMinOn (fun p : ℝ × ℝ ↦ n' * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) (μ a) p.2 +
          (n - n') * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) p.1 p.2)
        (Set.Icc (μ a) (⨆ c, μ c) ×ˢ Set.Ico (μ a) (⨆ c, μ c)) p ∧
      n' * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) (μ a) p.2 +
          (n - n') * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) p.1 p.2 =
        ((⨆ c, μ c) - μ a) ^ 2 / 2 * ((1 + β) * n * n' / (n + β * n')) ∧
      tiltCost (gaussianReal 0 1) β (⨆ c, μ c) p.1 p.2 <
        tiltCost (gaussianReal 0 1) β (⨆ c, μ c) (μ a) p.2 ∧
      0 < tiltCost (gaussianReal 0 1) β (⨆ c, μ c) p.1 p.2 ∧
      ∀ q ∈ Set.Icc (μ a) (⨆ c, μ c) ×ˢ Set.Ico (μ a) (⨆ c, μ c),
        IsMinOn (fun p : ℝ × ℝ ↦ n' * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) (μ a) p.2 +
            (n - n') * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) p.1 p.2)
          (Set.Icc (μ a) (⨆ c, μ c) ×ˢ Set.Ico (μ a) (⨆ c, μ c)) q → q = p := by
  sorry
