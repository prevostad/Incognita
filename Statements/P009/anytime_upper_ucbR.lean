/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:anytime-upper`(i): `UCB-R` on the Gaussian family, every parameter

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:anytime-upper`(i)] Let `K ≥ 2`, `ϑ ∈ (0, 1]`, `κ ≥ 0` and
`ℓ_min ∈ [ϑ, 2]`, for the Gaussian family with the parameter set `ℝ`. There is `C_R < ∞`,
depending only on `(ϑ, κ, ℓ_min)`, such that `UCB-R` (`β = 1/2`, the level `ℓ` of (`eq:level`)
raised by (`eq:raise`)) satisfies, for every `θ ∈ ℝ^K`, every sub-optimal arm `a` and every round
`t ≥ 3`, `𝒦_inf (E_θ N_a(t) - 1) ≤ log t - (1/2) log log t + C_R`; and the learner is in
`𝒰_{-1/2}^any`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 2–4, 8, 10):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1`; its instance `θ` is
  `expFamilyBandit (gaussianReal 0 1) θ`. `C_R` comes before the type of arms `α`
  (`[Fintype α] [Nontrivial α]`, decidable and measurable singletons), as "depending only on
  `(ϑ, κ, ℓ_min)`" says.
* `UCB-R` with any tie rule is any learner `alg` with
  `IsIndexPolicy alg (gaussianIndex (raisedLevel (1/2) κ ℓ_min ϑ))` (Algorithm `alg:ucbr`, level
  `λ(t, n)` taken at LML's round `n = t` with the count `N_k(t)`).
* `E_θ N_a(t)` is the integral of LML's `pullCount IT.action a t` under the run; "`a`
  sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf (gaussianReal 0 1) θ a).toReal`.
  "In `𝒰_{-1/2}^any`" is `alg ∈ uniformClassAnytime (gaussianReal 0 1) univ (-1/2)`. -/
theorem Incognita.Statements.P009.anytime_upper_ucbR {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1)
    {κ : ℝ} (hκ : 0 ≤ κ) {ℓmin : ℝ} (hℓmin : ℓmin ∈ Set.Icc ϑ 2) :
    ∃ CR : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex
            (Incognita.StochasticBandits.raisedLevel (1 / 2) κ ℓmin ϑ)) →
      (∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k → ∀ t : ℕ, 3 ≤ t →
        (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
            a).toReal *
            (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                  θ))) - 1) ≤
          Real.log t - 1 / 2 * Real.log (Real.log t) + CR) ∧
      alg ∈ Incognita.StochasticBandits.uniformClassAnytime (ProbabilityTheory.gaussianReal 0 1)
        Set.univ (-1 / 2) := by
  sorry
