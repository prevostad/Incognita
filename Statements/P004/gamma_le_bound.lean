/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED

/-! # P004, `prop:key`: the explicit bound (`eq:gammabound`) on the deviation functional

One frozen statement of the paper P004 (`papers/P004-imed-finite-variance`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P004, Proposition `prop:key`, explicit bound (`eq:gammabound`)] Let `P ∈ 𝒮_2` and
`μ < m(P)`, and let `γ ∈ (1, 2]` with `E_P[((1 - X)/(1 - μ))^γ] ≤ 1` (the exponent of Step 1 of
the proof, given by Lemma `lem:moments`(b) with `γ₀ = 2`). Let `δ = m(P) - μ`, `c = 1 - μ`,
`v = E_P (X - μ)²`, `w = E_P ((X - μ)⁻)²`, `y₁ = E_P (X - μ)⁻`, `k₀ = ⌈4γ/(γ - 1)⌉`,
`β = min {1, δ/(4 k₀)}`, `C₁ = 1/β + 2k₀/δ`, `C₂ = C₁²/2 + ∑_{k=3}^{k₀-1} C₁^k y₁^{k-2}/k!`,
`s₁ = max {c/β, 2ev/(δβ)}` and `s₃ = w/β²`. Then
`Γ(P, μ) ≤ 2w/(βδ) + C₂ w²/β² + e ∑_{1 ≤ s < s₁} s(2s + 1) + 6e s₁³ + e ∑_{1 ≤ s < s₃} s(2s + 1)`
`+ 6e s₃³ < ∞`.

Differences of form with the paper:
* `𝒮_2` is `semiBoundedMomentLaws 2` (Definition `def:model`), `m(P)` is `∫ x, id x ∂P`, and `Γ` is
  `devFunctional` (Definition `def:dev`), in `ℝ≥0∞`; the right-hand side, a real number, enters
  through `ENNReal.ofReal`, so the bound also says `Γ(P, μ) < ∞`.
* The proposition states the bound for "the exponent `γ` of Step 1", any `γ ∈ (1, 2]` with
  `E_P[((1 - X)/(1 - μ))^γ] ≤ 1`; the statement holds for every such `γ`. The expectation is the
  lower integral of `ENNReal.ofReal ((1 - x)/(1 - μ)) ^ γ` (equal to the paper's, the base being
  nonnegative `P`-almost surely).
* The constants are binders with their definitions as hypotheses. The moments `v`, `w`, `y₁` are
  Bochner integrals (the integrands are integrable for `P ∈ 𝒮_2`); `(X - μ)⁻` is
  `max (μ - x) 0`; `k₀` is a natural number, `⌈·⌉₊`; the sum over `3 ≤ k ≤ k₀ - 1` is over
  `Finset.Ico 3 k₀`, and the sums over the integers `1 ≤ s < s₁`, `1 ≤ s < s₃` are over
  `Finset.Ico 1 ⌈s₁⌉₊`, `Finset.Ico 1 ⌈s₃⌉₊` (for a natural number `s`, `s < s₁` if and only if
  `s < ⌈s₁⌉₊`). -/
theorem Incognita.Statements.P004.gamma_le_bound {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 2)
    {μ : ℝ} (hμ : μ < ∫ x, id x ∂P) {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ ≤ 2)
    (hφ : ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P ≤ 1)
    {δ c v w y₁ β C₁ C₂ s₁ s₃ : ℝ} {k₀ : ℕ}
    (hδ : δ = ∫ x, id x ∂P - μ) (hc : c = 1 - μ)
    (hv : v = ∫ x, (x - μ) ^ 2 ∂P) (hw : w = ∫ x, max (μ - x) 0 ^ 2 ∂P)
    (hy₁ : y₁ = ∫ x, max (μ - x) 0 ∂P)
    (hk₀ : k₀ = ⌈4 * γ / (γ - 1)⌉₊) (hβ : β = min 1 (δ / (4 * k₀)))
    (hC₁ : C₁ = 1 / β + 2 * k₀ / δ)
    (hC₂ : C₂ = C₁ ^ 2 / 2 + ∑ k ∈ Finset.Ico 3 k₀, C₁ ^ k * y₁ ^ (k - 2) / k.factorial)
    (hs₁ : s₁ = max (c / β) (2 * Real.exp 1 * v / (δ * β))) (hs₃ : s₃ = w / β ^ 2) :
    Incognita.StochasticBandits.devFunctional P μ ≤
      ENNReal.ofReal (2 * w / (β * δ) + C₂ * w ^ 2 / β ^ 2 +
        Real.exp 1 * ∑ s ∈ Finset.Ico 1 ⌈s₁⌉₊, (s : ℝ) * (2 * s + 1) +
        6 * Real.exp 1 * s₁ ^ 3 +
        Real.exp 1 * ∑ s ∈ Finset.Ico 1 ⌈s₃⌉₊, (s : ℝ) * (2 * s + 1) +
        6 * Real.exp 1 * s₃ ^ 3) := by
  sorry
