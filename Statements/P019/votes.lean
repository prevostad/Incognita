/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic

/-! # P019, `lem:votes`: votes of independent verdicts

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped Finset

/-- [INC-P019, Lemma `lem:votes`] For every `κ₀ ≥ 1` there is `b₀ < ∞` with the following property.
Let `b ≥ b₀`, `η = b^{-1/2}`, and let `j ≥ 1` and `m ≥ (1 + 2 η) j / b` be integers. Let `4 m`
independent verdicts be wrong with the same probability `q ≤ 4 κ₀ b e^{-b}`. Then
(i) with probability at most `e^{-(1 + η/4) j}`, at least `(1 - η) m` of the first `m` verdicts are
wrong;
(ii) with probability at most `e^{-3j/2}`, at least `2 m` of the `4 m` verdicts are wrong;
(iii) with probability at most `e^{-m/(2b)}`, more than `η m` of the first `m` verdicts are wrong.

The verdicts are numbered from `0`, and `W i ω = true` means that the verdict `i` is wrong; only
`W i` for `i < 4 m` plays a role. The probabilities are real numbers (`Measure.real`). -/
theorem Incognita.Statements.P019.votes {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀) :
    ∃ b₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∀ η : ℝ, η = b ^ (-(1 / 2 : ℝ)) → ∀ j m : ℕ, 1 ≤ j →
      (1 + 2 * η) * (j / b) ≤ m →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : ℕ → Ω → Bool) (q : ℝ), (∀ i < 4 * m, Measurable (W i)) →
        iIndepFun (fun i : Fin (4 * m) ↦ W i) P → (∀ i < 4 * m, P.real {ω | W i ω = true} = q) →
        q ≤ 4 * κ₀ * b * Real.exp (-b) →
          P.real {ω | (1 - η) * m ≤ #{i ∈ Finset.range m | W i ω = true}} ≤
            Real.exp (-((1 + η / 4) * j)) ∧
          P.real {ω | 2 * m ≤ #{i ∈ Finset.range (4 * m) | W i ω = true}} ≤
            Real.exp (-(3 * j / 2)) ∧
          P.real {ω | η * m < #{i ∈ Finset.range m | W i ω = true}} ≤
            Real.exp (-(m / (2 * b))) := by
  sorry
