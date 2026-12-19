/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:glr-index`(i): the restricted index and its failure events

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:glr-index`(i); Lemma `lem:mills`, last sentence] Let `𝒜 = [a₁, a₂]` be
compact and `R(x; λ) = max_{t ∈ [a₁, λ]} [(t - λ) x - ψ(t) + ψ(λ)]`. For every `x ∈ ℝ`,
`R(x; ·)` is continuous and non-decreasing on `𝒜` and `R(x; a₁) = 0`. Hence, for `n ≥ 1`, the
index `U = max {λ ∈ 𝒜 : n R(x; λ) ≤ ℓ}` is well defined for `ℓ > 0` (the maximum is attained),
`ℓ ↦ U` is non-decreasing, `U < a₁` never holds (the event of `lem:mills` for `w = a₁` is empty),
and for `w ∈ (a₁, a₂]`, `U < w ↔ n R(x; w) > ℓ` (`eq:2a-event`).

Differences of form with the paper (conventions of `blueprint.md`, decisions 1 and 8):
* `𝔪` is σ-finite, non-zero and not supported on a single point; `ψ = cgf id 𝔪`,
  `Θ = interior (integrableExpSet id 𝔪)`; "`𝒜` is compact" is `a₁ < a₂` and `[a₁, a₂] ⊆ Θ`.
* The index of `n` samples of mean `x` is `glrIndex 𝔪 a₁ a₂ ℓ n x` (`eq:index-glr`), a supremum
  `sSup`; "well defined" is that it lies in `𝒜` and satisfies `n R(x; U) ≤ ℓ`. The paper's events
  are those of `x = x̄_n`: the statement holds for every real `x`, hence on every sample. -/
theorem Incognita.Statements.P009.glr_index_event (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪)) (x : ℝ) :
    let R : ℝ → ℝ := fun l ↦ ⨆ t : Set.Icc a₁ l,
      ((t - l) * x - ProbabilityTheory.cgf id 𝔪 t + ProbabilityTheory.cgf id 𝔪 l)
    ContinuousOn R (Set.Icc a₁ a₂) ∧ MonotoneOn R (Set.Icc a₁ a₂) ∧ R a₁ = 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        MonotoneOn (fun ℓ ↦ Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n x) (Set.Ioi 0) ∧
        ∀ ℓ : ℝ, 0 < ℓ →
          (Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n x ∈ Set.Icc a₁ a₂ ∧
            n * R (Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n x) ≤ ℓ) ∧
          ¬ Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n x < a₁ ∧
          ∀ w ∈ Set.Ioc a₁ a₂,
            Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n x < w ↔ ℓ < n * R w := by
  sorry
