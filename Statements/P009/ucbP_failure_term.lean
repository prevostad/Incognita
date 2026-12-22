/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # P009, `lem:2b-pf`: the failure term of `UCB-P`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:2b-pf`] Let `p ≥ 0`, `κ ≥ 2`, `c₀ > 0`, `T ≥ 3`, and `ℓ_C`, `b_C`, `b_n`
as in `lem:2b-pn`; let `n_r = c₀ log T / (log T - ℓ_C)`. Assume `ℓ_C ≥ log T / 2` and `n_r ≥ 2`.
Then, for every `Δ > 0`, the failure term `ℰ(Δ) = (Δ²/2) T P(D' > Δ/2)` of (`eq:2b-fixed-dec`),
where `D' = max_{1 ≤ k ≤ T} (-S'_k / k - b_k / √k)` is the fall of the index of an optimal arm
below its mean, is at most `4 / (√(2π) b_C³) + B_F Δ^{-p}`, with
`B_F = e^κ (p / (2 e c₀))^{p/2} 2^{p/2} Γ(p + 2) 2^{p+2} / √(2π)` (`eq:price-BF`).

Differences of form with the paper (conventions of `blueprint.md`, decisions 7, 20, 21 and 38):
* `S'_k = ∑_{i < k} ξ i`, for `ξ : ℕ → Ω → ℝ` independent of law `𝒩(0, 1)` on a probability space
  `(Ω, ℙ)`; `D'` is the maximum over `i : Fin T` of the term of `k = i + 1`.
* The level at the count `k` is `ucbpLevel p κ c₀ T k`; `B_F` is written as in `ucbP_price_upper`
  (real powers, `0 ^ 0 = 1` at `p = 0`).
* The bound is in `ℝ≥0∞`: `ENNReal.ofReal ((Δ²/2) T)` times the measure of the event `{Δ/2 < D'}` is
  at most `ENNReal.ofReal` of the right-hand side.
* The paper's "so that `ℓ_C < log T`" is a remark (`log log T > 0`), not a hypothesis. -/
theorem Incognita.Statements.P009.ucbP_failure_term {p κ c₀ : ℝ} (hp : 0 ≤ p) (hκ : 2 ≤ κ)
    (hc₀ : 0 < c₀) {T : ℕ} (hT : 3 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) :
    let L := Real.log T
    let ℓC := L - (3 / 2 + p) * Real.log L - κ
    let bC := √(2 * ℓC)
    let b : ℕ → ℝ := fun n ↦ √(2 * Incognita.StochasticBandits.ucbpLevel p κ c₀ T n)
    let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω
    let D' : Ω → ℝ := fun ω ↦ ⨆ i : Fin T,
      (-(S (i + 1) ω / ((i : ℕ) + 1 : ℝ)) - b (i + 1) / √((i : ℕ) + 1 : ℝ))
    let BF := Real.exp κ * (p / (2 * Real.exp 1 * c₀)) ^ (p / 2) * 2 ^ (p / 2) *
      Real.Gamma (p + 2) * 2 ^ (p + 2) / √(2 * Real.pi)
    L / 2 ≤ ℓC → 2 ≤ c₀ * L / (L - ℓC) → ∀ Δ : ℝ, 0 < Δ →
      ENNReal.ofReal (Δ ^ 2 / 2 * T) * ℙ {ω | Δ / 2 < D' ω} ≤
        ENNReal.ofReal (4 / (√(2 * Real.pi) * bC ^ 3) + BF * Δ ^ (-p)) := by
  sorry
