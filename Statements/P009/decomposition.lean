/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Probability.CDF

/-! # P009, `lem:decomposition`: the decomposition for levels that depend on the round

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open scoped ENNReal

/-- [INC-P009, Lemma `lem:decomposition`, the bound] Consider, on a Gaussian instance `θ ∈ ℝ^K`
with a sub-optimal arm `a` and `Δ = θ⋆ - θ_a`, an index policy with boundary `G` (every arm once,
then an arm maximising `μ̂_{k,N_k(t)} + G(t, N_k(t)) / √N_k(t)`, any tie rule), and let `T ≥ 2`.
For `1 ≤ s ≤ T - 1` and `γ ∈ ℝ` let `c_s = √s Δ - G(T, s)`, `g_s = Δ - (Z + G(s, s)) / √s`,
`g'_s = Δ - (Z + G(T, s)) / √s`, `q_s(γ) = P(∃ n ≤ s : S_n ≤ -γ n - G(s, n) √n)` and
`r_T(γ) = P(∃ n ≤ T - 1 : S_n ≤ -γ n - G(T, n) √n)`, for a random walk `(S_n)` with `𝒩(0, 1)`
steps and `Z ∼ 𝒩(0, 1)` independent of it. Let `D_t(n, s) = G(t, s) √(n / s) - G(t, n)` and assume
(`eq:3-D`): `D_t(n, s) ≤ D_s(n, s)` for `n ≤ s ≤ t`, and `D_t(n, s) ≤ D_T(n, s)` for
`s < n ≤ t ≤ T - 1`. Then
`E N_a(T) - 1 ≤ ∑_{s=1}^{T-1} {Φ̄(c_s) + E[1{Z < c_s} (q_s(g_s) + r_T(g'_s))]}`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 2, 4, 8, 20, 21):
* The boundary is given by a level: `G(t, n) = √(2 ℓ(t, n))` with `ℓ(t, n) > 0` for `t, n ≥ 1`
  (every positive boundary is of this form, with `ℓ = G² / 2`), and the index policy with boundary
  `G` and any tie rule is any learner `alg` with `IsIndexPolicy alg (gaussianIndex ℓ)`: the Gaussian
  index `μ̂ + √(2 ℓ(t, N) / N) = μ̂ + G(t, N) / √N`, the level being taken at LML's round `n = t`
  with the count `N = N_k(t)` (decision 8). The arms are a type `α` (`[Finite α] [Nontrivial α]`,
  decidable and measurable singletons).
* The Gaussian instance is `expFamilyBandit (gaussianReal 0 1) θ` (laws `𝒩(θ_k, 1)`), `θ⋆` is
  `⨆ k, θ k` and `a` is sub-optimal (`θ a < θ⋆`). `E N_a(T)` is the integral of LML's
  `pullCount IT.action a T` (rounds `0, …, T - 1`, the paper's `1, …, T`) under the run
  `trajMeasure alg (Environment.bandit …)`.
* The walk is `S_n = ∑_{i < n} ξ i` for `ξ : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`,
  measurable, independent, of law `𝒩(0, 1)` (decision 21); the times `n ≤ s` are `1 ≤ n ≤ s`
  (`G` is defined on counts `n ≥ 1`); `q_s` and `r_T` are the measures `ℙ` of the events, in
  `ℝ≥0∞`. The expectation over the independent `Z ∼ 𝒩(0, 1)` is the lower Lebesgue integral
  against `gaussianReal 0 1` of `z ↦ 1{z < c_s} (q_s(g_s(z)) + r_T(g'_s(z)))`.
* `Φ̄(x)` is `cdf (gaussianReal 0 1) (-x)`. The inequality is in `ℝ≥0∞`, the left-hand side being
  `ENNReal.ofReal (E N_a(T) - 1)`; its right-hand side is finite (each term is at most `3`), so it
  is the paper's real inequality.
* The "Moreover" facts of the lemma are `Incognita.Statements.P009.decomposition_margins`. -/
theorem Incognita.Statements.P009.decomposition {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ} (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ)
    (ℓ : ℕ → ℕ → ℝ) (hℓ : ∀ t n, 1 ≤ t → 1 ≤ n → 0 < ℓ t n) {T : ℕ} (hT : 2 ≤ T)
    (hD₁ : ∀ n s t : ℕ, 1 ≤ n → n ≤ s → s ≤ t →
      √(2 * ℓ t s) * √((n : ℝ) / s) - √(2 * ℓ t n) ≤
        √(2 * ℓ s s) * √((n : ℝ) / s) - √(2 * ℓ s n))
    (hD₂ : ∀ n s t : ℕ, 1 ≤ s → s < n → n ≤ t → t ≤ T - 1 →
      √(2 * ℓ t s) * √((n : ℝ) / s) - √(2 * ℓ t n) ≤
        √(2 * ℓ T s) * √((n : ℝ) / s) - √(2 * ℓ T n))
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex ℓ))
    (θ : α → ℝ) (a : α) (ha : θ a < ⨆ k, θ k) :
    let G : ℕ → ℕ → ℝ := fun t n ↦ √(2 * ℓ t n)
    let Δ := (⨆ k, θ k) - θ a
    let c : ℕ → ℝ := fun s ↦ √(s : ℝ) * Δ - G T s
    let g : ℕ → ℝ → ℝ := fun s z ↦ Δ - (z + G s s) / √(s : ℝ)
    let g' : ℕ → ℝ → ℝ := fun s z ↦ Δ - (z + G T s) / √(s : ℝ)
    let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω
    let q : ℕ → ℝ → ℝ≥0∞ := fun s γ ↦
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ S n ω ≤ -γ * n - G s n * √(n : ℝ)}
    let r : ℝ → ℝ≥0∞ := fun γ ↦
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T - 1 ∧ S n ω ≤ -γ * n - G T n * √(n : ℝ)}
    ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit
          (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1) θ))) -
        1) ≤
      ∑ s ∈ Finset.Ico 1 T,
        (ENNReal.ofReal (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-c s)) +
          ∫⁻ z, (Set.Iio (c s)).indicator (fun z ↦ q s (g s z) + r (g' s z)) z
            ∂ProbabilityTheory.gaussianReal 0 1) := by
  sorry
