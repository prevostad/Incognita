/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses

/-! # P009, `thm:lower`(iii): anytime learners, third order, two close arms (Gaussian family)

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:lower`(iii)] For the Gaussian family (`ψ(θ) = θ² / 2`) and `K ≥ 2`,
there is `T₃(K)` such that, for every `T ≥ T₃(K)` and every anytime learner,
`max_{√T ≤ t ≤ T} sup_{θ ∈ ℝ^K, |θ₁ - θ₂| ≤ 1} max_{a : θ_a < θ⋆} [𝒦_a (E_θ[N_a(t)] - 1) - log t +
(1/2) log log t] ≥ - log log log T - 32`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4, 12 and 35):
* The arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable singletons); the
  paper's arms `1` and `2` are any two distinct arms `i₁`, `i₂`, chosen after the threshold, which
  depends on `α` only. The other conventions are those of `lower_bound_anytime_third`
  (`thm:main`(iv)), which this statement refines: the instance has `|θ i₁ - θ i₂| ≤ 1`.
* "The maximum of the suprema is at least `x`" is written: for every `ε > 0` there are a natural
  number `t` with `√T ≤ t ≤ T`, an instance `θ` and a sub-optimal `a` with a value at least
  `x - ε`. -/
theorem Incognita.Statements.P009.lower_segment_anytime_third {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∃ T₃ : ℕ, ∀ i₁ i₂ : α, i₁ ≠ i₂ → ∀ T : ℕ, T₃ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ,
      ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, √(T : ℝ) ≤ t ∧ t ≤ T ∧
        ∃ θ : α → ℝ, |θ i₁ - θ i₂| ≤ 1 ∧ ∃ a, θ a < (⨆ k, θ k) ∧
          -Real.log (Real.log (Real.log T)) - 32 - ε ≤
            (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
                a).toReal *
              (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                  (Incognita.StochasticBandits.expFamilyBandit
                    (ProbabilityTheory.gaussianReal 0 1) θ))) - 1) -
              Real.log t + 1 / 2 * Real.log (Real.log t) := by
  sorry
