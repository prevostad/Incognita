/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:glr-index`(ii): the restricted likelihood ratio and the divergence

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:glr-index`(ii)] Let `𝒜 = [a₁, a₂]` be compact, `λ ∈ 𝒜`,
`f_x(t; λ) = (t - λ) x - ψ(t) + ψ(λ)` and `R(x; λ) = max_{t ∈ [a₁, λ]} f_x(t; λ)`. Then
`R(x; λ) ≥ f_x(t; λ)` for every `t ∈ [a₁, λ]`; `x ↦ R(x; λ)` is non-increasing;
`R(ψ'(t); λ) = I(t, λ)` for `t ∈ [a₁, λ]`; and `R(x; λ) = f_x(a₁; λ)` if `x ≤ ψ'(a₁)`.

Differences of form with the paper (conventions of `blueprint.md`, decision 1):
* `𝔪` is σ-finite, non-zero and not supported on a single point; `ψ = cgf id 𝔪`, `ψ'` is
  `deriv (cgf id 𝔪)`, `Θ = interior (integrableExpSet id 𝔪)`; "`𝒜` is compact" is `a₁ < a₂` and
  `[a₁, a₂] ⊆ Θ`; `I(t, λ) = KL(P_t, P_λ)` is Mathlib's `klDiv` of `𝔪.expFamily id t` and
  `𝔪.expFamily id λ`, finite on `Θ`, taken in `ℝ` by `ENNReal.toReal`.
* The maximum `R` is an indexed supremum over the subtype `[a₁, λ]`. The paper's level `ℓ` and
  count `n` play no role in this part. -/
theorem Incognita.Statements.P009.glr_index_compare (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {l : ℝ} (hl : l ∈ Set.Icc a₁ a₂) :
    let f : ℝ → ℝ → ℝ := fun x t ↦
      (t - l) * x - ProbabilityTheory.cgf id 𝔪 t + ProbabilityTheory.cgf id 𝔪 l
    let R : ℝ → ℝ := fun x ↦ ⨆ t : Set.Icc a₁ l, f x t
    (∀ x : ℝ, ∀ t ∈ Set.Icc a₁ l, f x t ≤ R x) ∧ Antitone R ∧
      (∀ t ∈ Set.Icc a₁ l, R (deriv (ProbabilityTheory.cgf id 𝔪) t) =
        (InformationTheory.klDiv (𝔪.expFamily id t) (𝔪.expFamily id l)).toReal) ∧
      ∀ x : ℝ, x ≤ deriv (ProbabilityTheory.cgf id 𝔪) a₁ → R x = f x a₁ := by
  sorry
