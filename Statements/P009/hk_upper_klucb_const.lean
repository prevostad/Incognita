/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:hk-upper`(i), "Hence": the constant `C₂` of `KL-UCB_𝒜`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:hk-upper`(i), the constant `C₂`] Let `𝒜 = [a₁, a₂]` be a compact
parameter set and `κ ∈ ℝ`. There is `C₂ = C₂(ψ, 𝒜, κ)` such that, for every `K ≥ 2`, every
`T ≥ 3` with `ℓ = log T - (3/2) log log T - κ > 0`, every `θ ∈ 𝒜^K` and every sub-optimal arm `a`,
`KL-UCB_𝒜` satisfies `𝒦_inf (E_θ N_a(T) - 1) ≤ log T - (3/2) log log T + C₂`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4, 8, 10, 11, 27),
those of `Incognita.Statements.P009.hk_upper_klucb`:
* `C₂` is an existential after `𝔪`, `𝒜` and `κ` and before the type of arms `α`
  (`[Fintype α] [Nontrivial α]`, decidable and measurable singletons): it depends only on `ψ`, `𝒜`
  and `κ` (decision 10).
* `KL-UCB_𝒜` at the horizon `T`, with any tie rule, is any learner `alg` with
  `IsIndexPolicy alg (klIndex 𝔪 a₁ a₂ ℓ)`, `ℓ = constantLevel (3/2) κ T`.
* `E_θ N_a(T)`, "`a` sub-optimal", `𝒦_inf` and the Markov instance as in `hk_upper_klucb`; the
  bound is the paper's product form, in `ℝ`.
* The membership of the family of `KL-UCB_𝒜` in `𝒰_{-3/2}`, the end of the same sentence, is
  `Incognita.Statements.P009.hk_klucb_uniformClass`. -/
theorem Incognita.Statements.P009.hk_upper_klucb_const (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪)) (κ : ℝ) :
    ∃ C₂ : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ T : ℕ, 3 ≤ T →
      0 < Incognita.StochasticBandits.constantLevel (3 / 2) κ T →
      ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.klIndex 𝔪 a₁ a₂
            (fun _ _ ↦ Incognita.StochasticBandits.constantLevel (3 / 2) κ T)) →
      ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc a₁ a₂) →
      ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
      ∀ a, θ a < ⨆ k, θ k →
        (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal *
            (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) - 1) ≤
          Real.log T - 3 / 2 * Real.log (Real.log T) + C₂ := by
  sorry
