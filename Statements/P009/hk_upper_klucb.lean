/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:hk-upper`(i): the explicit bound of `KL-UCB_𝒜` at a constant level

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:hk-upper`(i), the explicit bound] Let `K ≥ 2`, `𝒜 = [a₁, a₂]` be a
compact parameter set, `r = r(𝒜) = v₊ / v₋` (`v₋ = min_𝒜 ψ''`, `v₊ = max_𝒜 ψ''`), `κ ∈ ℝ`, and
`A_F` the constant of `lem:sum-failures`. For every `T ≥ 3` such that
`ℓ = log T - (3/2) log log T - κ > 0`, every `θ ∈ 𝒜^K` and every sub-optimal arm `a`, `KL-UCB_𝒜`
satisfies `𝒦_inf (E_θ N_a(T) - 1) ≤ ℓ + 2r + 4r (ℓ + 2r) p̄_T + 4r A_F e^κ (log T / ℓ)^{3/2}`, where
`p̄_T = min {1, e ((ℓ + 1) log T + 1) e^{-ℓ}}`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4, 8, 11, 19, 27):
* `𝔪` is σ-finite, non-zero and not supported on a single point; the law of parameter `θ` is
  `𝔪.expFamily id θ`, `ψ = cgf id 𝔪`; "`𝒜` is a compact parameter set" is `a₁ < a₂` and
  `[a₁, a₂] ⊆ Θ = interior (integrableExpSet id 𝔪)`.
* `v₋`, `v₊`, `C_J` and `A_F` are written out by `let`, as in `sum_failures` (decision 19):
  `ψ''` is `iteratedDeriv 2 ψ`, `v₋` and `v₊` the `sInf` and `sSup` of its image of `[a₁, a₂]`,
  `ρ̄` the `sSup` of the third absolute central moments `∫ |x - ψ'(t)|³ dP_t` over `[a₁, a₂]`.
* The arms are a type `α` (`[Finite α] [Nontrivial α]`, decidable and measurable singletons);
  nothing depends on `K` and no constant is existential (decision 10). `KL-UCB_𝒜` at the
  horizon `T`, with any tie rule, is any learner `alg` with `IsIndexPolicy alg (klIndex 𝔪 a₁ a₂ ℓ)`
  at the constant level `ℓ = constantLevel (3/2) κ T` (Algorithm `alg:klucb`).
* `E_θ N_a(T)` is the integral of LML's `pullCount IT.action a T` (rounds `0, …, T - 1`, the
  paper's `1, …, T`) under `trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))`, the
  instance being Markov (`∀ [IsMarkovKernel …]`, true for `θ ∈ 𝒜^K`); "`a` sub-optimal" is
  `θ a < ⨆ k, θ k`; `𝒦_inf` is `(expFamilyKinf 𝔪 θ a).toReal`; the bound is the paper's product
  form, in `ℝ` (decision 27); `(log T / ℓ)^{3/2}` is a real power. -/
theorem Incognita.Statements.P009.hk_upper_klucb (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {α : Type*} [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : ℝ) {T : ℕ} (hT : 3 ≤ T)
    (hℓ : 0 < Incognita.StochasticBandits.constantLevel (3 / 2) κ T)
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.klIndex 𝔪 a₁ a₂
        (fun _ _ ↦ Incognita.StochasticBandits.constantLevel (3 / 2) κ T)))
    (θ : α → ℝ) (hθ : ∀ k, θ k ∈ Set.Icc a₁ a₂)
    [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)]
    (a : α) (ha : θ a < ⨆ k, θ k) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let r := vmax / vmin
    let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
    let CJ := Real.exp 1 / (Real.exp 1 - 1) *
      (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * (a₂ - a₁) / vmin ^ (3 / 2 : ℝ))
    let AF := CJ * (vmax ^ (5 / 2 : ℝ) / (2 * √2 * vmin ^ 2) +
      4 * √2 * vmax / (Real.exp 1 ^ 2 * √vmin))
    let ℓ := Incognita.StochasticBandits.constantLevel (3 / 2) κ T
    let pbar := min 1 (Real.exp 1 * ((ℓ + 1) * Real.log T + 1) * Real.exp (-ℓ))
    (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal *
        (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit
            (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) - 1) ≤
      ℓ + 2 * r + 4 * r * (ℓ + 2 * r) * pbar +
        4 * r * AF * Real.exp κ * (Real.log T / ℓ) ^ (3 / 2 : ℝ) := by
  sorry
