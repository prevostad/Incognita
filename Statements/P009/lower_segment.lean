/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses

/-! # P009, `thm:lower`(i): the lower bound on a segment, known horizon

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:lower`(i), the bound] Let `𝒜` be a parameter set of the family and
`𝒜₀ = [ϑ₀ - 4w₀, ϑ₀ + w₀] ⊆ 𝒜` with `w₀ > 0`; let `v₋` and `v₊` be the minimum and the maximum of
`ψ''` on `𝒜₀`, `r = v₊ / v₋`, `ι₀ = v₊ w₀² / 2`, `c'_E(r) = 0.0526 e^{-10.98 - 4.2r} / (r (1 +
2r)^{1.1})`, `c₁ = c'_E(r) v₋ w₀² e^{-ι₀} / (64 √2 e⁴)` and `C_LB = log (8 / c₁)`. For `K ≥ 2` there
is `L_E`, depending only on `K`, `v₋`, `r` and `w₀`, such that, for every `T` with `log T ≥ L_E` and
every learner used with the horizon `T`,
`sup_{θ ∈ 𝒜₀^K} max_{a : θ_a < θ⋆} 𝒦_a (E_θ[N_a(T)] - 1) ≥ log T - (3/2) log log T - log log log T -
C_LB`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4, 12 and 35):
* The arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable singletons), a
  learner is an LML `Algorithm Unit α ℝ`, and `E_θ[N_a(T)]` is the integral of
  `pullCount IT.action a T` under its trajectory measure; `𝒦_a` is `(expFamilyKinf 𝔪 θ a).toReal`.
* The dependence of `L_E` is the order of the quantifiers: `α`, `v₋`, `v₊` and `w₀` come first, then
  `L_E`, then the family `𝔪`, the set `𝒜` and `ϑ₀` (given `v₋`, it is the same to give `r` or `v₊`).
  `v₋` and `v₊` are written `vm` and `vp`; they are the `sInf` and the `sSup` of the image of the
  segment by `iteratedDeriv 2 (cgf id 𝔪)`, a continuous function on `Θ`.
* "The supremum of the maxima is at least `x`" is written: for every `ε > 0` there are
  `θ ∈ 𝒜₀^K` and a sub-optimal `a` with a value at least `x - ε`.
* The instance is a Markov kernel because `𝒜₀ ⊆ Θ`; this is an instance argument. -/
theorem Incognita.Statements.P009.lower_segment {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (vm vp w₀ : ℝ)
    (hw₀ : 0 < w₀) :
    let r := vp / vm
    let ι₀ := vp * w₀ ^ 2 / 2
    let cE' := 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ))
    let c₁ := cE' * vm * w₀ ^ 2 * Real.exp (-ι₀) / (64 * √2 * Real.exp 4)
    ∃ LE : ℝ, ∀ (𝔪 : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪],
      (∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) →
      ∀ A : Set ℝ, Incognita.StochasticBandits.IsParameterSet 𝔪 A →
      ∀ ϑ₀ : ℝ, Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A →
      sInf (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
        Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm →
      sSup (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
        Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp →
      ∀ T : ℕ, LE ≤ Real.log T → ∀ alg : Learning.Algorithm Unit α ℝ, ∀ ε : ℝ, 0 < ε →
        ∃ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) ∧ ∃ a, θ a < (⨆ k, θ k) ∧
          ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
          Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) -
              Real.log (8 / c₁) - ε ≤
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal *
              (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                  (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) - 1) := by
  sorry
