/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Martingale.Prod
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import TauCeti.Probability.BrownianMotion.ExponentialMartingale

/-! # The exponential martingale of independent Brownian motions on a product space

Let `B_k` be a Brownian motion for a filtration `𝓕^k` on a space `Ω_k`, for `k` in a finite type.
On the product `∏_k Ω_k` with the product measure, the coordinates `ω ↦ B_k(ω_k)` are independent
Brownian motions, and `exp(∑_k θ_k B_k(t) - ½ ∑_k θ_k² t)` is a martingale for the joined
filtration `σ(∏_k 𝓕^k_t)`: it is the product of Tau Ceti's one-dimensional exponential
martingales (`IsFilteredPreBrownianReal.martingale_exponentialMartingale`), and a product of
martingales on the factors of a finite product is a martingale
(`MeasureTheory.Martingale.fintype_prod_pi`).

This is the factor `exp(√δ ⟨h, β(t)⟩ - (δ/2) |h|² t)` of Step 1 of the proof of
[INC-P001, Lemma `lem:g-step`], with `θ = √δ h`.

## Main statements

* `TauCeti.Probability.martingale_exp_sum_pi`: the exponential martingale of independent Brownian
  motions on a finite product space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace TauCeti.Probability

/-- **The exponential martingale of independent Brownian motions** on a finite product space:
if `B_k` is a Brownian motion for `𝓕^k` under `μ_k`, then
`exp(∑_k θ_k B_k(t)(ω_k) - (∑_k θ_k²) t / 2)` is a martingale under `⊗_k μ_k` for the joined
filtration `𝓗_t = σ(∏_k 𝓕^k_t)`. -/
theorem martingale_exp_sum_pi {κ : Type*} [Fintype κ] {Ω : κ → Type*}
    {m : ∀ k, MeasurableSpace (Ω k)} {μ : ∀ k, Measure (Ω k)} {F : ∀ k, Filtration ℝ≥0 (m k)}
    {B : ∀ k, ℝ≥0 → Ω k → ℝ} (hB : ∀ k, IsFilteredPreBrownianReal (F k) (B k) (μ k))
    (θ : κ → ℝ) (H : Filtration ℝ≥0 MeasurableSpace.pi)
    (hH : ∀ t, H t = ⨆ k, MeasurableSpace.comap (fun ω : ∀ k, Ω k ↦ ω k) (F k t)) :
    Martingale (fun t ω ↦ Real.exp (∑ k, θ k * B k t (ω k) - (∑ k, θ k ^ 2) * t / 2)) H
      (Measure.pi μ) := by
  have := fun k ↦ (hB k).isGaussianProcess.isProbabilityMeasure
  have h := Martingale.fintype_prod_pi
    (fun k ↦ (hB k).martingale_exponentialMartingale (θ k)) H hH
  convert h using 1
  funext t ω
  simp only [exponentialMartingale_def]
  rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]

end TauCeti.Probability
