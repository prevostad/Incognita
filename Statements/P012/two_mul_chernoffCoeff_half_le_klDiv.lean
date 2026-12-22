/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `thm:fluct`: the Bhattacharyya distance against the divergence

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Theorem `thm:fluct`, the arm `b`, the comparison of the two divergences and the case
of equality] Let `Θ ⊆ 𝒫` satisfy Assumption `ass:class`, `x ∈ (1, ∞)`, `θ ∈ Θ`, and let `λ ∈ Λ(θ)`
differ from `θ` on one arm `b` only, with `KL(θ_b, λ_b) < ∞`. Then `b ≠ a⋆(θ)` and
`0 ≤ 2 Ch_{1/2}(θ_b, λ_b) ≤ KL(θ_b, λ_b)`. Moreover `2 Ch_{1/2}(θ_b, λ_b) = KL(θ_b, λ_b)` if and
only if `λ_b` coincides, on the set where the density of `θ_b` with respect to `θ_b + λ_b` is
positive, with a multiple of `θ_b`. In particular `2 Ch_{1/2}(θ_b, λ_b) < KL(θ_b, λ_b)` when `θ_b`
and `λ_b` are mutually absolutely continuous, and then the bound
`x² Δ_b(θ) / (KL(θ_b, λ_b) + 2 (x - 1) Ch_{1/2}(θ_b, λ_b))` is strictly larger than
`x Δ_b(θ) / KL(θ_b, λ_b)`.

Differences of form with the paper: those of the class, listed in the docstring of
`Incognita.Statements.P012.boundary_le_structured`; `λ` is as in
`Incognita.Statements.P012.regret_limsup_bhattacharyya`, which is the bound itself. `0 ≤` holds by
type in `ℝ≥0∞`. The density is Mathlib's `rnDeriv`; the multiple of `θ_b` is `c • θ_b` with
`c ∈ [0, ∞)`, equal to the restriction of `λ_b` to the set (`θ_b` is carried by it) -/
theorem Incognita.Statements.P012.two_mul_chernoffCoeff_half_le_klDiv {α : Type*}
    [Fintype α] [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {x : ℝ} (hx : 1 < x) {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ)
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Incognita.BatchedBandits.confusing Θ θ) {b : α}
    (hlb : l b ≠ θ b) (hlc : ∀ c, c ≠ b → l c = θ c)
    (hkl : InformationTheory.klDiv (θ b) (l b) ≠ ⊤) :
    b ≠ Bandits.bestArm θ ∧
    2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b) ≤
      InformationTheory.klDiv (θ b) (l b) ∧
    (2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b) =
        InformationTheory.klDiv (θ b) (l b) ↔
      ∃ c : NNReal, (l b).restrict {y | 0 < (θ b).rnDeriv (θ b + l b) y} = c • θ b) ∧
    (MeasureTheory.Measure.AbsolutelyContinuous (θ b) (l b) →
      MeasureTheory.Measure.AbsolutelyContinuous (l b) (θ b) →
      2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b) <
        InformationTheory.klDiv (θ b) (l b) ∧
      ENNReal.ofReal (x * Bandits.gap θ b) / InformationTheory.klDiv (θ b) (l b) <
        ENNReal.ofReal (x ^ 2 * Bandits.gap θ b) /
          (InformationTheory.klDiv (θ b) (l b) + ENNReal.ofReal (2 * (x - 1)) *
            Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b))) := by
  sorry
