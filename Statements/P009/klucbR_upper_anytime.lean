/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:main`(iii), upper bound: `KL-UCB-R_𝒜` on a compact parameter set

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:main`(iii), upper bound, compact `𝒜`] Let `𝒜 = [a₁, a₂]` be a compact
parameter set of the family of `𝔪`. There is a constant `C₃`, depending only on `ψ` and `𝒜`, such
that for every `K ≥ 2` the anytime learner `KL-UCB-R_𝒜` with the default parameters
(`β = 1/2`, `ϑ = 1`, `κ = 0`, `ℓ_min = 1`) satisfies, for every instance `θ ∈ 𝒜^K`, every
sub-optimal arm `a` and every round `t ≥ 3`,
`E_θ[N_a(t)] ≤ (log t - (1/2) log log t + C₃) / 𝒦_inf + 1`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4 and 8):
* `𝔪` is σ-finite, non-zero and not supported on a single point (`∀ c, ¬ id =ᵐ[𝔪] fun _ ↦ c`); the
  law of parameter `θ` is `𝔪.expFamily id θ`, `ψ = cgf id 𝔪`,
  `Θ = interior (integrableExpSet id 𝔪)`; "`𝒜` is a compact parameter set" is `a₁ < a₂` and
  `[a₁, a₂] ⊆ Θ`.
* The `K ≥ 2` arms are a type `α` (`[Fintype α] [Nontrivial α]`, decidable and measurable
  singletons); `C₃` comes before `α`.
* `KL-UCB-R_𝒜` with any tie rule is any learner `alg` with
  `IsIndexPolicy alg (klIndex 𝔪 a₁ a₂ (raisedLevel (1/2) 0 1 1))` (Algorithm `alg:klucbr`, level
  `λ(t, n)` of (`eq:raise`), taken at LML's round `n = t` with the count `N_k(t)`).
* `E_θ[N_a(t)]` is the integral of LML's `pullCount IT.action a t` (rounds `0, …, t - 1`, the
  paper's `1, …, t`) under `trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))`, the
  instance being Markov (`∀ [IsMarkovKernel …]`, true for `θ ∈ 𝒜^K`); "`a` sub-optimal" is
  `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf 𝔪 θ a).toReal`. -/
theorem Incognita.Statements.P009.klucbR_upper_anytime (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪)) :
    ∃ C₃ : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.klIndex 𝔪 a₁ a₂
            (Incognita.StochasticBandits.raisedLevel (1 / 2) 0 1 1)) →
      ∀ t : ℕ, 3 ≤ t → ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc a₁ a₂) →
      ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
      ∀ a, θ a < ⨆ k, θ k →
        ∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) ≤
          (Real.log t - 1 / 2 * Real.log (Real.log t) + C₃) /
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal + 1 := by
  sorry
