/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:main`(i), upper bound: `KL-UCB_𝒜` on a compact parameter set

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:main`(i), upper bound, compact `𝒜`] Let `𝒜 = [a₁, a₂]` be a compact
parameter set of the family of `𝔪`. There is a constant `C₂`, depending only on `ψ` and `𝒜`, such
that for every `K ≥ 2` there is a threshold above which, at every horizon `T`, `KL-UCB_𝒜` at the
level `log T - (3/2) log log T` satisfies, for every instance `θ ∈ 𝒜^K` and every sub-optimal arm
`a`, `E_θ[N_a(T)] ≤ (log T - (3/2) log log T + C₂) / 𝒦_inf + 1`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4 and 8):
* `𝔪` is σ-finite, non-zero and not supported on a single point (`∀ c, ¬ id =ᵐ[𝔪] fun _ ↦ c`); the
  law of parameter `θ` is `𝔪.expFamily id θ`, `ψ = cgf id 𝔪`,
  `Θ = interior (integrableExpSet id 𝔪)`; "`𝒜` is a compact parameter set" is `a₁ < a₂` and
  `[a₁, a₂] ⊆ Θ`.
* The `K ≥ 2` arms are a type `α` (`[Fintype α] [Nontrivial α]`, decidable and measurable
  singletons); `C₂` comes before `α`, the threshold `T₀` after it.
* `KL-UCB_𝒜` with any tie rule is any learner `alg` with `IsIndexPolicy alg (klIndex 𝔪 a₁ a₂ ℓ)`,
  `ℓ = constantLevel (3/2) 0 T = log T - (3/2) log log T` (Algorithm `alg:klucb`, `κ = 0`).
* `E_θ[N_a(T)]` is the integral of LML's `pullCount IT.action a T` (rounds `0, …, T - 1`, the
  paper's `1, …, T`) under `trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))`, the
  instance being Markov (`∀ [IsMarkovKernel …]`, true for `θ ∈ 𝒜^K`); "`a` sub-optimal" is
  `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf 𝔪 θ a).toReal`. -/
theorem Incognita.Statements.P009.klucb_upper (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪)) :
    ∃ C₂ : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.klIndex 𝔪 a₁ a₂
            (fun _ _ ↦ Incognita.StochasticBandits.constantLevel (3 / 2) 0 T)) →
      ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc a₁ a₂) →
      ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
      ∀ a, θ a < ⨆ k, θ k →
        ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) ≤
          (Real.log T - 3 / 2 * Real.log (Real.log T) + C₂) /
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal + 1 := by
  sorry
