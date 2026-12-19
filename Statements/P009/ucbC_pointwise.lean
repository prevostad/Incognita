/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `prop:fixed`(i): `UCB-C` has any coefficient `-β` at a fixed instance

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Proposition `prop:fixed`(i)] Let `β ≥ 0`, `κ ∈ ℝ`, `K ≥ 2` and `(π_T)` be `UCB-C`
(the Gaussian index policy at the constant level `log T - β log log T - κ`). For every Gaussian
instance `θ ∈ ℝ^K` and every sub-optimal arm `a`, as `T → ∞`,
`E_θ[N_a(T)] ≤ (log T - β log log T + 1/2 - κ + o(1)) / 𝒦_inf + 1`, where the `o(1)` depends on
`θ`. Hence `(π_T)` satisfies the pointwise bound (`eq:pointwise`) with `c = -β` at every instance.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–8):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1` (`𝒩(0, 1)`, `ψ(θ) = θ² / 2`); its instance
  `θ` is `expFamilyBandit (gaussianReal 0 1) θ`, the laws `𝒩(θ_k, 1)`.
* The `K ≥ 2` arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable
  singletons).
* `UCB-C` with any tie rule is any family `π : ℕ → Algorithm Unit α ℝ` with
  `IsIndexPolicy (π T) (gaussianIndex fun _ _ ↦ constantLevel β κ T)` at every horizon `T ≥ 3`
  (Algorithm `alg:ucbc`; the paper's learners are indexed by `T ≥ 3`, Definition `def:values`).
* "As `T → ∞`, `… + o(1)`" is: there is `ε : ℕ → ℝ` with `ε T → 0` such that the bound with
  `ε T` in place of `o(1)` holds for every large `T` (`∀ᶠ T in atTop`); `ε` is chosen after `θ`
  and `a`, as the paper's `o(1)` depends on `θ`.
* `E_θ[N_a(T)]` is the integral of LML's `pullCount IT.action a T` under
  `trajMeasure (π T) (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))`; "`a`
  sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf (gaussianReal 0 1) θ a).toReal`
  (`= Δ_a² / 2`). The pointwise bound is `SatisfiesPointwiseBound (gaussianReal 0 1) (-β) π θ a`. -/
theorem Incognita.Statements.P009.ucbC_pointwise :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ β : ℝ, 0 ≤ β → ∀ κ : ℝ,
      ∀ π : ℕ → Learning.Algorithm Unit α ℝ,
        (∀ T : ℕ, 3 ≤ T → Incognita.StochasticBandits.IsIndexPolicy (π T)
          (Incognita.StochasticBandits.gaussianIndex
            fun _ _ ↦ Incognita.StochasticBandits.constantLevel β κ T)) →
      ∀ θ : α → ℝ, ∀ a, θ a < (⨆ k, θ k) →
        (∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ᶠ T : ℕ in Filter.atTop,
          ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
              ∂(Learning.trajMeasure (π T) (Learning.Environment.bandit
                (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                  θ))) ≤
            (Real.log T - β * Real.log (Real.log T) + 1 / 2 - κ + ε T) /
              (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
                a).toReal + 1) ∧
        Incognita.StochasticBandits.SatisfiesPointwiseBound (ProbabilityTheory.gaussianReal 0 1)
          (-β) π θ a := by
  sorry
