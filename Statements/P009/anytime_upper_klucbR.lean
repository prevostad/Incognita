/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:anytime-upper`(ii): `KL-UCB-R_𝒜` on a compact parameter set, every parameter

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:anytime-upper`(ii)] Let `K ≥ 2`, `ϑ ∈ (0, 1]`, `𝒜 = [a₁, a₂]` a
compact parameter set, `κ ∈ ℝ` and `ℓ_min > 0`. There is `C_R < ∞`, depending only on
`(ψ, 𝒜, ϑ, κ, ℓ_min)`, such that `KL-UCB-R_𝒜` (`β = 1/2`, the level `ℓ` of (`eq:level`) raised by
(`eq:raise`)) satisfies, for every `θ ∈ 𝒜^K`, every sub-optimal arm `a` and every round `t ≥ 3`,
`𝒦_inf (E_θ N_a(t) - 1) ≤ log t - (1/2) log log t + C_R`; and the learner is in `𝒰_{-1/2}^any`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4, 8, 10):
* `𝔪` is σ-finite, non-zero and not supported on a single point (`∀ c, ¬ id =ᵐ[𝔪] fun _ ↦ c`); the
  law of parameter `θ` is `𝔪.expFamily id θ`, `ψ = cgf id 𝔪`,
  `Θ = interior (integrableExpSet id 𝔪)`; "`𝒜` is a compact parameter set" is `a₁ < a₂` and
  `[a₁, a₂] ⊆ Θ`. `C_R` comes after `𝔪`, `𝒜`, `ϑ`, `κ`, `ℓ_min` and before the type of arms `α`
  (`[Fintype α] [Nontrivial α]`, decidable and measurable singletons).
* `KL-UCB-R_𝒜` with any tie rule is any learner `alg` with
  `IsIndexPolicy alg (klIndex 𝔪 a₁ a₂ (raisedLevel (1/2) κ ℓ_min ϑ))` (Algorithm `alg:klucbr`, level
  `λ(t, n)` taken at LML's round `n = t` with the count `N_k(t)`).
* `E_θ N_a(t)` is the integral of LML's `pullCount IT.action a t` under the run on
  `expFamilyBandit 𝔪 θ`, the instance being Markov (`∀ [IsMarkovKernel …]`, true for `θ ∈ 𝒜^K`);
  "`a` sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf 𝔪 θ a).toReal`. "In
  `𝒰_{-1/2}^any`" is `alg ∈ uniformClassAnytime 𝔪 (Icc a₁ a₂) (-1/2)`. -/
theorem Incognita.Statements.P009.anytime_upper_klucbR (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) (κ : ℝ) {ℓmin : ℝ} (hℓmin : 0 < ℓmin) :
    ∃ CR : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.klIndex 𝔪 a₁ a₂
            (Incognita.StochasticBandits.raisedLevel (1 / 2) κ ℓmin ϑ)) →
      (∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc a₁ a₂) →
        ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
        ∀ a, θ a < ⨆ k, θ k → ∀ t : ℕ, 3 ≤ t →
          (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal *
              (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                  (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) - 1) ≤
            Real.log t - 1 / 2 * Real.log (Real.log t) + CR) ∧
      alg ∈ Incognita.StochasticBandits.uniformClassAnytime 𝔪 (Set.Icc a₁ a₂) (-1 / 2) := by
  sorry
