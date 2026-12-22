/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Probability.CDF

/-! # P009, `lem:3-pointwise`: the pointwise remainder of `UCB-A`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:3-pointwise`] Let `h₁(x) = 1 + 4/x + 8/x²` for `x > 0`. Run `UCB-A` with a
non-decreasing level `ℓ`, `b_t = √(2 ℓ(t))`. Then, for every `θ ∈ ℝ^K`, every sub-optimal arm `a`,
`Δ = θ⋆ - θ_a`, and every `T ≥ 2`, `𝒦_inf (E N_a(T) - 1) ≤ ℓ(T) + 1/2 + R_T(Δ)`, where
`R_T(Δ) = (Δ²/2) ∑_{s < T} [Φ̄(b_s) e^{-b_s Δ / 2} h₁(b_s Δ) + Φ̄(√s Δ / 2 - b_s) p*(b_s, s)]
+ (Δ²/2) T Φ̄(b_T) e^{-b_T Δ / 2} h₁(b_T Δ) + 2 (b_T² + 1) p*(b_T, T - 1)`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 2, 4, 8, 21, 24):
* The level is `ℓ : ℕ → ℝ`, positive and non-decreasing on the rounds `t ≥ 1` (Algorithm `alg:ucba`;
  its value at `0` is never used); `UCB-A` with any tie rule is any learner `alg` with
  `IsIndexPolicy alg (gaussianIndex fun t _ ↦ ℓ t)`, as in `ucba_upper`. The arms are a type `α`
  (`[Finite α] [Nontrivial α]`, decidable and measurable singletons); nothing depends on `K`.
* The Gaussian instance is `expFamilyBandit (gaussianReal 0 1) θ`; `E N_a(T)` is the integral of
  LML's `pullCount IT.action a T` under the run; "`a` sub-optimal" is `θ a < ⨆ k, θ k`,
  `Δ = (⨆ k, θ k) - θ a`; `𝒦_inf` is `(expFamilyKinf (gaussianReal 0 1) θ a).toReal`.
* `R_T(Δ)` is written out (`let`): `Φ̄(x)` is `cdf (gaussianReal 0 1) (-x)` and `p*(x, m)` the
  indexed infimum over `η ∈ Ioi 0` of `2 (⌊log m / log (1 + η)⌋₊ + 1) Φ̄(x / √(1 + η))`, as in
  `crossing_sqrt`; the sum over `s < T` is over `1 ≤ s ≤ T - 1`; `h₁` is applied to `b_s Δ > 0`
  only. -/
theorem Incognita.Statements.P009.ucba_pointwise_remainder {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ℓ : ℕ → ℝ) (hℓ : ∀ t, 1 ≤ t → 0 < ℓ t) (hmono : ∀ t t', 1 ≤ t → t ≤ t' → ℓ t ≤ ℓ t')
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex fun t _ ↦ ℓ t))
    (θ : α → ℝ) (a : α) (ha : θ a < ⨆ k, θ k) {T : ℕ} (hT : 2 ≤ T) :
    let Δ := (⨆ k, θ k) - θ a
    let b : ℕ → ℝ := fun t ↦ √(2 * ℓ t)
    let h₁ : ℝ → ℝ := fun x ↦ 1 + 4 / x + 8 / x ^ 2
    let Φbar : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x)
    let pstar : ℝ → ℕ → ℝ := fun x m ↦
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        Φbar (x / √(1 + (η : ℝ)))
    let R : ℝ := Δ ^ 2 / 2 * ∑ s ∈ Finset.Ico 1 T,
        (Φbar (b s) * Real.exp (-(b s * Δ / 2)) * h₁ (b s * Δ) +
          Φbar (√(s : ℝ) * Δ / 2 - b s) * pstar (b s) s) +
      Δ ^ 2 / 2 * T * Φbar (b T) * Real.exp (-(b T * Δ / 2)) * h₁ (b T * Δ) +
      2 * (b T ^ 2 + 1) * pstar (b T) (T - 1)
    (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ a).toReal *
        (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit
            (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
              θ))) - 1) ≤
      ℓ T + 1 / 2 + R := by
  sorry
