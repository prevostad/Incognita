/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # P009, `lem:ma3-normal`(i): the level at the exit count

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:ma3-normal`(i)] Let `(β_s)_{s ≥ 1}` be positive and non-increasing,
`Δ > 0`, `α(s) = Δ √s - β_s`, `k(z) = #{s ≥ 1 : α(s) < z}` for `z ∈ ℝ`, and `Z ∼ 𝒩(0, 1)`. Then
`(Δ²/2) ∑_{s ≥ 1} Φ̄(α(s)) ≤ 1/2 + (1/2) E[β²_{max {k(Z), 1}}]`, and, for every `z₀ ≥ 0`,
`(Δ²/2) ∑_{s ≥ 1} Φ̄(α(s)) ≤ 1/2 + (1/2) β²_{max {k(-z₀), 1}} + (1/2) β₁² Φ̄(z₀)`.

Differences of form with the paper (`blueprint.md`, decisions 20 and 21):
* `β : ℕ → ℝ` is positive and non-increasing on the indices `s ≥ 1` (its value at `0` is never
  used: the index `max {k, 1}` is at least `1`).
* `k(z)` is the cardinal `Set.ncard` of the set `{s ≥ 1 : α(s) < z}`, which is finite (`α` tends
  to `+∞`, as the paper notes; `ncard` would be `0` on an infinite set).
* `Φ̄(x)` is `cdf (gaussianReal 0 1) (-x)`; `E[f(Z)]` is the integral against `gaussianReal 0 1`.
* The sum over `s ≥ 1` is the `tsum` over `s + 1`, `s ∈ ℕ`, and the summability of the series is
  stated (a `tsum` of a series that is not summable is `0`). The two bounds and the summability
  are the three conjuncts of one statement. -/
theorem Incognita.Statements.P009.normal_cost_level (β : ℕ → ℝ) (hβ : ∀ s, 1 ≤ s → 0 < β s)
    (hβmono : ∀ s s', 1 ≤ s → s ≤ s' → β s' ≤ β s) {Δ : ℝ} (hΔ : 0 < Δ) :
    let Φbar : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x)
    let α : ℕ → ℝ := fun s ↦ Δ * √(s : ℝ) - β s
    let k : ℝ → ℕ := fun z ↦ {s : ℕ | 1 ≤ s ∧ α s < z}.ncard
    Summable (fun s : ℕ ↦ Φbar (α (s + 1))) ∧
      Δ ^ 2 / 2 * ∑' s : ℕ, Φbar (α (s + 1)) ≤
        1 / 2 + 1 / 2 * ∫ z, β (max (k z) 1) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 ∧
      ∀ z₀ : ℝ, 0 ≤ z₀ →
        Δ ^ 2 / 2 * ∑' s : ℕ, Φbar (α (s + 1)) ≤
          1 / 2 + 1 / 2 * β (max (k (-z₀)) 1) ^ 2 + 1 / 2 * β 1 ^ 2 * Φbar z₀ := by
  sorry
