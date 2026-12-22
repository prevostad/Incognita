/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:hk-upper`(ii): `UCB-2L` above an absolute threshold

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:hk-upper`(ii)] For the Gaussian family and `𝒜 = ℝ`, there are an
absolute threshold `T₂` and a sequence `ε_T → 0`, independent of `K` and `θ`, such that for every
`K ≥ 2`, every `T ≥ max {T₂, K}`, every `θ ∈ ℝ^K` and every sub-optimal arm `a`, `UCB-2L` satisfies
`𝒦_inf (E_θ N_a(T) - 1) ≤ ℓ_h + 1/2 + ε_T`, and
`ℓ_h + 1/2 + ε_T = log T - (3/2) log log T - log log log T - log (4 √π) + 1/2 + o(1)`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4, 8–12, 27):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1`; its instance `θ` is
  `expFamilyBandit (gaussianReal 0 1) θ`, the laws `𝒩(θ_k, 1)`.
* `T₂ : ℕ` and `ε : ℕ → ℝ` come before the type of arms `α` (`[Fintype α] [Nontrivial α]`,
  decidable and measurable singletons, `K = Fintype.card α`) and before `θ`.
* `ℓ_h` is `ucb2lHighLevel T` (decision 9), and `UCB-2L` at the horizon `T`, with any tie rule, is
  any learner `alg` with `IsIndexPolicy alg (gaussianIndex fun _ N ↦ ucb2lLevel T N)`.
* The `o(1)` of the last equality is `ε_T` plus the difference of `ℓ_h` and
  `log T - (3/2) log log T - log log log T - log (4 √π)`; as `ε_T → 0`, the equality says that this
  difference tends to `0`, written `Tendsto … atTop (𝓝 0)`.
* `E_θ N_a(T)` is the integral of LML's `pullCount IT.action a T` (rounds `0, …, T - 1`) under the
  run; "`a` sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is
  `(expFamilyKinf (gaussianReal 0 1) θ a).toReal` (`= Δ_a² / 2`); the bound is the paper's product
  form, in `ℝ` (decision 27). -/
theorem Incognita.Statements.P009.hk_upper_ucb2l :
    ∃ T₂ : ℕ, ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun T : ℕ ↦ Incognita.StochasticBandits.ucb2lHighLevel T -
          (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) -
            Real.log (4 * √Real.pi))) Filter.atTop (nhds 0) ∧
      ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∀ T : ℕ, max T₂ (Fintype.card α) ≤ T →
        ∀ alg : Learning.Algorithm Unit α ℝ,
          Incognita.StochasticBandits.IsIndexPolicy alg
            (Incognita.StochasticBandits.gaussianIndex
              (fun _ N ↦ Incognita.StochasticBandits.ucb2lLevel T N)) →
        ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
          (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
              a).toReal *
              (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                  (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                    θ))) - 1) ≤
            Incognita.StochasticBandits.ucb2lHighLevel T + 1 / 2 + ε T := by
  sorry
