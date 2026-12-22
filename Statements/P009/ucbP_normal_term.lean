/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:2b-pn`: the normal term of `UCB-P`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open scoped ENNReal

/-- [INC-P009, Lemma `lem:2b-pn`] Let `p ≥ 0`, `κ ≥ 2`, `c₀ ∈ (0, 1/500]`, `T ≥ 3`,
`ℓ_C = log T - (3/2 + p) log log T - κ`, `b_C = √(2 ℓ_C)`, `Λ_n = min {log T, ℓ_C + c₀ log T / n}`
and `b_n = √(2 Λ_n)`. Assume `ℓ_C ≥ max {78, log T / 2}`, `c₀ log T ≥ log T - ℓ_C`,
`(1 + √(2 log T)) / b_C ≤ 1.1`, `2.5 (log T - ℓ_C) ≤ 0.0604 b_C` and
`(log T - ℓ_C) e^{-ℓ_C/4} ≤ 1`. Then, for every `Δ > 0`, the normal term
`𝒩(Δ) = (Δ²/2)(E τ_a(θ⋆) - 1)` of (`eq:2b-fixed-dec`) is at most `ℓ_C + 1`, where `τ_a(θ⋆)` is the
first count `n ≥ 1` at which the index `μ̂_{a,n} + b_n / √n` of an arm of gap `Δ` is below `θ⋆`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 7, 20, 21 and 38):
* `S_n = ∑_{i < n} ξ i`, for `ξ : ℕ → Ω → ℝ` independent of law `𝒩(0, 1)` on a probability space
  `(Ω, ℙ)`, is the centred sum of the first `n` samples of the arm: since `μ̂_{a,n} = θ_a + S_n / n`
  and `Δ = θ⋆ - θ_a`, the exit `μ̂_{a,n} + b_n / √n < θ⋆` is `S_n / n + b_n / √n < Δ`.
* `Λ_n` is `ucbpLevel p κ c₀ T n`. `τ` is valued in `ℕ∞` (`⊤` when the index never exits); the bound
  is in `ℝ≥0∞`, with `ENNReal.ofReal` of `Δ²/2` and of `ℓ_C + 1`, so that it also asserts that the
  expectation is finite.
* The paper's "so that `ℓ_C < log T`" is a remark (`log log T > 0`), not a hypothesis. -/
theorem Incognita.Statements.P009.ucbP_normal_term {p κ c₀ : ℝ} (hp : 0 ≤ p) (hκ : 2 ≤ κ)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1 / 500) {T : ℕ} (hT : 3 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) :
    let L := Real.log T
    let ℓC := L - (3 / 2 + p) * Real.log L - κ
    let bC := √(2 * ℓC)
    let b : ℕ → ℝ := fun n ↦ √(2 * Incognita.StochasticBandits.ucbpLevel p κ c₀ T n)
    let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω
    let τ : ℝ → Ω → ℕ∞ := fun Δ ω ↦ sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | 1 ≤ n ∧
      S n ω / n + b n / √(n : ℝ) < Δ})
    max 78 (L / 2) ≤ ℓC → L - ℓC ≤ c₀ * L → (1 + √(2 * L)) / bC ≤ 1.1 →
      2.5 * (L - ℓC) ≤ 0.0604 * bC → (L - ℓC) * Real.exp (-ℓC / 4) ≤ 1 →
      ∀ Δ : ℝ, 0 < Δ →
        ENNReal.ofReal (Δ ^ 2 / 2) * (∫⁻ ω, (τ Δ ω : ℝ≥0∞) ∂ℙ - 1) ≤ ENNReal.ofReal (ℓC + 1) := by
  sorry
