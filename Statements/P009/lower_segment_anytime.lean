/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses

/-! # P009, `thm:lower`(ii): the lower bound on a segment, anytime learners, second order

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:lower`(ii)] In the setting of `thm:lower` (`𝒜` a parameter set,
`𝒜₀ = [ϑ₀ - 4w₀, ϑ₀ + w₀] ⊆ 𝒜`, `w₀ > 0`, `v₋` and `v₊` the minimum and the maximum of `ψ''` on
`𝒜₀`, `r = v₊ / v₋`, `K ≥ 2`): for every `c < -1/2` and `C ∈ ℝ` there is `L₂`, depending only on
`c`, `C`, `K`, `v₋`, `r` and `w₀`, such that, for every `T` with `log T ≥ L₂`, no anytime learner
satisfies (`eq:star-any`): `𝒦_a (E_θ[N_a(t)] - 1) ≤ log t + c log log t + C` for every
`t ∈ [√T, T]`, every `θ ∈ 𝒜₀^K` and every `a` with `θ_a < θ⋆`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4 and 35): those of
`lower_segment` for the arms, the counts, `𝒦_a`, `v₋`, `v₊` (written `vm`, `vp`) and the order of
the quantifiers, which gives the dependence of `L₂`. An anytime learner is one LML
`Algorithm Unit α ℝ`; the rounds `t` are the natural numbers with `√T ≤ t ≤ T`. -/
theorem Incognita.Statements.P009.lower_segment_anytime {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (c C : ℝ) (hc : c < -1 / 2)
    (vm vp w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ L₂ : ℝ, ∀ (𝔪 : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪],
      (∀ x : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ x) →
      ∀ A : Set ℝ, Incognita.StochasticBandits.IsParameterSet 𝔪 A →
      ∀ ϑ₀ : ℝ, Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A →
      sInf (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
        Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm →
      sSup (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
        Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp →
      ∀ T : ℕ, L₂ ≤ Real.log T → ∀ alg : Learning.Algorithm Unit α ℝ,
        ¬ ∀ t : ℕ, √(T : ℝ) ≤ t → t ≤ T →
          ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) →
          ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
          ∀ a, θ a < (⨆ k, θ k) →
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal *
                (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                  ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                    (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) - 1) ≤
              Real.log t + c * Real.log (Real.log t) + C := by
  sorry
