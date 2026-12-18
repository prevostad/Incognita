/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:ma3`(ii): the second and third orders of `MA-3`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:ma3`(ii)] For the Gaussian family, every `K ≥ 2` and the parameters
`k_M > 0`, `c_M ≥ 0`, `γ ≥ 0`, `Y₀ ≥ 0`, `ϑ ∈ [0, 1]` and `y` with `e^y < 2 √π`, there are a
threshold `T₀` and a sequence `ε_T → 0`, depending only on `K` and the parameters, such that for
every `T ≥ T₀`, `MA-3` satisfies, for every instance `θ ∈ ℝ^K` and every sub-optimal arm `a`,
`E_θ[N_a(T)] ≤ (log T - (3/2) log log T - log log log T - y + 5.2 + 31 k_M K e^{-c_M} + ε_T)
/ 𝒦_inf + 1`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4 and 8):
* The Gaussian family is that of `𝔪 = gaussianReal 0 1` (`𝒩(0, 1)`); its instance `θ` is
  `expFamilyBandit (gaussianReal 0 1) θ`, the laws `𝒩(θ_k, 1)`.
* The `K ≥ 2` arms are a type `α` (`[Fintype α] [Nontrivial α]`, decidable and measurable
  singletons), `K = Fintype.card α`; `T₀` and `ε` come after `α` and the parameters.
* `MA-3` at the horizon `T` with any tie rule is any learner `alg` with
  `IsIndexPolicy alg (gaussianIndex fun _ N ↦ ma3Level k_M c_M γ Y₀ y ϑ K T N)` (Algorithm
  `alg:ma3`).
* `E_θ[N_a(T)]` is the integral of LML's `pullCount IT.action a T` (rounds `0, …, T - 1`, the
  paper's `1, …, T`) under `trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))`; "`a`
  sub-optimal" is `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf 𝔪 θ a).toReal` (`= Δ_a² / 2`). -/
theorem Incognita.Statements.P009.ma3_upper_third {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {kM cM γ Y₀ y ϑ : ℝ}
    (hkM : 0 < kM) (hcM : 0 ≤ cM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1)
    (hy : Real.exp y < 2 * √Real.pi) :
    ∃ T₀ : ℕ, ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ T : ℕ, T₀ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex
            (fun _ N ↦ Incognita.StochasticBandits.ma3Level kM cM γ Y₀ y ϑ (Fintype.card α) T N)) →
        ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
          ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                  θ))) ≤
            (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) - y +
                5.2 + 31 * kM * Fintype.card α * Real.exp (-cM) + ε T) /
              (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
                a).toReal + 1 := by
  sorry
