/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, after `thm:fluct`: the two regimes of the bound

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`), for the entry
SC6 of its `statement-corrections.md`; its docstring gives the statement in words and every
difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:fluct`, the paragraph "Two regimes" after it] Let `Θ ⊆ 𝒫` satisfy
Assumption `ass:class`, `θ ∈ Θ`, and let `λ ∈ Λ(θ)` differ from `θ` on one arm `b` only, with
`KL(θ_b, λ_b) < ∞`. The bound of the theorem is
`x² Δ_b(θ) / (KL(θ_b, λ_b) + 2 (x - 1) Ch_{1/2}(θ_b, λ_b))`.
* (a) When `2 Ch_{1/2}(θ_b, λ_b) = KL(θ_b, λ_b)`, it equals `x Δ_b(θ) / KL(θ_b, λ_b)`, for every
  `x > 1`.
* (b) When `x` is large, it is about `x Δ_b(θ) / (2 Ch_{1/2}(θ_b, λ_b))`: the quotient of the two
  tends to `1` as `x → ∞`.

Differences of form with the paper: "about" in (b) is the asymptotic equivalence as `x → ∞` in `ℝ`.
The hypotheses and the bound are written as in
`Incognita.Statements.P012.regret_limsup_bhattacharyya`, in `ℝ≥0∞`. The quantity
`x Δ_b(θ) / (2 Ch_{1/2}(θ_b, λ_b))` is positive and finite for `x > 0`, since `b ≠ a⋆(θ)` and
`0 < 2 Ch_{1/2}(θ_b, λ_b) ≤ KL(θ_b, λ_b)`
(`Incognita.Statements.P012.two_mul_chernoffCoeff_half_le_klDiv` and
`Incognita.Statements.P012.chernoffCoeff_half_pos`), so the quotient has no degenerate value. That
the class `Θ_p` is in the case (a) is `Incognita.Statements.P012.twoInstance_bhattacharyya`. -/
theorem Incognita.Statements.P012.bhattacharyya_bound_regimes {α : Type*}
    [Fintype α] [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ)
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Incognita.BatchedBandits.confusing Θ θ) {b : α}
    (hlb : l b ≠ θ b) (hlc : ∀ c, c ≠ b → l c = θ c)
    (hkl : InformationTheory.klDiv (θ b) (l b) ≠ ⊤) :
    (2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b) =
        InformationTheory.klDiv (θ b) (l b) →
      ∀ x : ℝ, 1 < x →
        ENNReal.ofReal (x ^ 2 * Bandits.gap θ b) /
            (InformationTheory.klDiv (θ b) (l b) + ENNReal.ofReal (2 * (x - 1)) *
              Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b)) =
          ENNReal.ofReal (x * Bandits.gap θ b) / InformationTheory.klDiv (θ b) (l b)) ∧
    Filter.Tendsto (fun x : ℝ ↦
        ENNReal.ofReal (x ^ 2 * Bandits.gap θ b) /
            (InformationTheory.klDiv (θ b) (l b) + ENNReal.ofReal (2 * (x - 1)) *
              Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b)) /
          (ENNReal.ofReal (x * Bandits.gap θ b) /
            (2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b))))
      Filter.atTop (nhds 1) := by
  sorry
