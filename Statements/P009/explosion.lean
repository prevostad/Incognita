/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # P009, `lem:explosion`: the explosion of the second stage

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:explosion`] Setting of `thm:lower`: `𝒜` is a parameter set, `𝒜₀ =
[ϑ₀ - 4w₀, ϑ₀ + w₀] ⊆ 𝒜`, `w₀ > 0`, `v₋` and `v₊` are the minimum and the maximum of `ψ''` on `𝒜₀`,
`r = v₊ / v₋`. Let `X_T = [w₀/(2e² log T), w₀/(2e log T)]`, `δ' = w₀ / (4e² (log T)²)`,
`n₁ = 4e⁴ (log T)² / (v₋ w₀²)`, `n₂ = 16e⁴ (log T)⁴ / (v₋ w₀²)`, `n̄₃ = ⌊n₂⌋ + 1`,
`c_X = v₋ w₀² c_E(r) / (64 √2 e⁴)`, and let `ℓ_r` be the smallest `y₀ ≥ 4r` such that
`2 √y ≤ e^{y/(8r)}` for every `y ≥ y₀`. The instance `ν_x` has the parameters `ϑ₀` for the arm `1`,
`ϑ₀ - x` for the arm `2` and `ϑ₀ - 4w₀` for the others (the ghosts); `ν'` has `ϑ₀`, `ϑ₀ + δ'` and
`ϑ₀ - 4w₀`. Let `T ≥ 3` with `log T / 2 ≥ ℓ_r`, `n₁ ≥ 1` and `n₂ + 1 ≤ T / 2`; let a learner with
`K ≥ 2` arms be used with the horizon `T`; let `λ̃ ≤ log T - 1` and, for every `x ∈ X_T`, an event
`E_x`, such that, on `ν_x`, (X1) `I(ϑ₀ - x, ϑ₀) E[N_2(T) 1_{E_x^c}] ≤ λ̃` and
(X2) `I(ϑ₀ - x, ϑ₀) n̄₃ P(E_x) ≤ 1`. Then
`I(ϑ₀, ϑ₀ + δ') E_{ν'}[N_1(T)] ≥ (c_X / ϖ(n₂)) (log T)^{-7/2} min {T e^{-λ̃-1}, √T} -
I(ϑ₀, ϑ₀ + δ') E_{ν'}[∑_{j ≥ 3} N_j(T)]`, with `ϖ(n) = 16e⁴ (⌊log₂ n⌋ + 1)⁴`,
`c_E(r) = κ₀ e^{-5r} / √r` and `κ₀ = 3 e^{-3.5} / (4 · 2.4 · √(2π))`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4, 23, 35 and 36):
* The arms are a type `α` (`[Fintype α] [Nontrivial α]`, decidable and measurable singletons); the
  arms `1` and `2` are two distinct arms `i₁`, `i₂`; `inst y` has the parameter `y` at `i₂`, so that
  `ν_x = inst (ϑ₀ - x)` and `ν' = inst (ϑ₀ + δ')`. They are Markov kernels because `𝒜₀ ⊆ Θ`, an
  instance argument. `v₋`, `v₊`, `λ̃` are written `vm`, `vp`, `lam`.
* The events `E_x` are measurable sets of trajectories of the run (`E x`, read for `x ∈ X_T`): the
  events of the paper's proofs depend on the counts only.
* Expectations and probabilities are those of the run `trajMeasure alg (Environment.bandit …)`;
  `E[N_2(T) 1_{E_x^c}]` is the integral over the complement of `E x`; `I(θ, λ)` is the real
  `klDiv` of the laws (`toReal`). `ℓ_r` is the `sInf` of the set of the admissible `y₀`. -/
theorem Incognita.Statements.P009.explosion (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A) {ϑ₀ w₀ vm vp : ℝ}
    (hw₀ : 0 < w₀) (hseg : Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A)
    (hvm : sInf (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
      Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm)
    (hvp : sSup (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) ''
      Set.Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp)
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {i₁ i₂ : α} (hi : i₁ ≠ i₂) {T : ℕ} (hT : 3 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ) {lam : ℝ} (hlam : lam ≤ Real.log T - 1)
    (E : ℝ → Set (ℕ → Learning.Round Unit α ℝ)) :
    let r := vp / vm
    let XT := Set.Icc (w₀ / (2 * Real.exp 2 * Real.log T)) (w₀ / (2 * Real.exp 1 * Real.log T))
    let δ' := w₀ / (4 * Real.exp 2 * Real.log T ^ 2)
    let n₁ : ℝ := 4 * Real.exp 4 * Real.log T ^ 2 / (vm * w₀ ^ 2)
    let n₂ : ℝ := 16 * Real.exp 4 * Real.log T ^ 4 / (vm * w₀ ^ 2)
    let n₃ : ℝ := ⌊n₂⌋₊ + 1
    let κ₀ := 3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi))
    let cE := κ₀ * Real.exp (-(5 * r)) / √r
    let cX := vm * w₀ ^ 2 * cE / (64 * √2 * Real.exp 4)
    let ϖ : ℝ → ℝ := fun n ↦ 16 * Real.exp 4 * ((⌊Real.logb 2 n⌋₊ : ℝ) + 1) ^ 4
    let lr := sInf {y₀ : ℝ | 4 * r ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * r))}
    let I : ℝ → ℝ → ℝ := fun s t ↦
      (InformationTheory.klDiv (𝔪.expFamily id s) (𝔪.expFamily id t)).toReal
    let inst : ℝ → α → ℝ := fun y k ↦ if k = i₁ then ϑ₀ else if k = i₂ then y else ϑ₀ - 4 * w₀
    let ν : ℝ → ProbabilityTheory.Kernel α ℝ :=
      fun y ↦ Incognita.StochasticBandits.expFamilyBandit 𝔪 (inst y)
    let N : α → (ℕ → Learning.Round Unit α ℝ) → ℝ :=
      fun k ω ↦ Learning.pullCount Learning.IT.action k T ω
    lr ≤ Real.log T / 2 → 1 ≤ n₁ → n₂ + 1 ≤ T / 2 →
      (∀ x ∈ XT, MeasurableSet (E x)) →
      (∀ x ∈ XT, ∀ [ProbabilityTheory.IsMarkovKernel (ν (ϑ₀ - x))],
        I (ϑ₀ - x) ϑ₀ * ∫ ω in (E x)ᶜ, N i₂ ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν (ϑ₀ - x)))) ≤ lam) →
      (∀ x ∈ XT, ∀ [ProbabilityTheory.IsMarkovKernel (ν (ϑ₀ - x))],
        I (ϑ₀ - x) ϑ₀ * n₃ *
          (Learning.trajMeasure alg (Learning.Environment.bandit (ν (ϑ₀ - x)))).real (E x) ≤ 1) →
      ∀ [ProbabilityTheory.IsMarkovKernel (ν (ϑ₀ + δ'))],
        cX / ϖ n₂ * Real.log T ^ (-7 / 2 : ℝ) * min (T * Real.exp (-lam - 1)) √(T : ℝ) -
            I ϑ₀ (ϑ₀ + δ') * ∫ ω, ∑ j with j ≠ i₁ ∧ j ≠ i₂, N j ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν (ϑ₀ + δ')))) ≤
          I ϑ₀ (ϑ₀ + δ') * ∫ ω, N i₁ ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν (ϑ₀ + δ')))) := by
  sorry
