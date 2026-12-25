/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PriorData
public import Incognita.TransferBandits.Consistency

/-! # P016, prop:general: the exchange rate for arbitrary prior data

[INC-P016, Proposition (prop:general)]. The source data are replaced by a random variable `Z` with
values in a measurable space, independent of the target stacks and of `V`, of law `P` under `ℙ` and
`P̃` under `ℙ̃`. The two instances have the same target laws except that of `a`, with
`κ = KL(ν_a, ν̃_a) ∈ (0, ∞)`. Let `λ = log (dP/dP̃)(Z)`, `∞` where `P` is singular to `P̃`. For
`δ ∈ (0, 1)` and `T ≥ 2`, let `G_T(δ)` be the event that
`∑_{i ≤ s} log (dν_a/dν̃_a)(X_{a,i}) ≤ κ s + (δ/2) log T` for every `1 ≤ s ≤ log T / κ`. Then
`ℙ(G_T(δ)) → 1`, and for every `T` with `log T ≤ κ T / 2`,
`ℙ({λ_+ + κ N_a(T) ≤ (1 - δ) log T} ∩ G_T(δ)) ≤ 2 T^{-δ/2} Ẽ[T - N_a(T)]`.

Form: the stack model of `Incognita.Statements.P016.change_of_measure`. `G T` is the event
`G_T(δ)`, a variable with its formula. Since `G_T(δ)` depends on the stacks only and the bound is
for each `T`, the learner `f` may depend on `T` in the bound: it is quantified after the limit.
`λ_+ + κ N_a(T)` is a sum in `EReal` of nonnegative terms. The expectation is a lower integral, and
`T - N_a(T)` is a difference of natural numbers with `N_a(T) ≤ T`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P016

/-- [INC-P016, Proposition `prop:general`] One nat of information in the prior data saves at most
one nat of exploration: outside `G_T(δ)`, whose probability tends to `1`, the event
`λ_+ + κ N_a(T) ≤ (1 - δ) log T` has probability at most `2 T^{-δ/2} Ẽ[T - N_a(T)]`. -/
theorem exchange_rate_prior_data {α 𝒵 𝒱 : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace 𝒵] [MeasurableSpace 𝒱]
    (hK : 2 ≤ Fintype.card α) {P P' : Measure 𝒵} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Q : Measure 𝒱} [IsProbabilityMeasure Q] {ν νt : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hνt : νt ∈ unitBandits α) {a : α} (hoff : ∀ k, k ≠ a → νt k = ν k)
    (hκ0 : 0 < klDiv (ν a) (νt a)) (hκ : klDiv (ν a) (νt a) < ∞) {κ : ℝ}
    (hκdef : κ = (klDiv (ν a) (νt a)).toReal) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {G : ℕ → Set (𝒵 × 𝒱 × (α → ℕ → ℝ))}
    (hG : ∀ T, G T = {x | ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ Real.log T / κ →
      ∑ i ∈ Finset.range s, llr (ν a) (νt a) (x.2.2 a i) ≤ κ * s + δ / 2 * Real.log T}) :
    Tendsto (fun T ↦ priorStackMeasure P Q ν (G T)) atTop (𝓝 1) ∧
    ∀ f : (n : ℕ) → 𝒵 × 𝒱 × (Fin n → α × ℝ) → α, (∀ n, Measurable (f n)) →
      ∀ T : ℕ, 2 ≤ T → Real.log T ≤ κ * T / 2 →
        priorStackMeasure P Q ν ({x | max (priorLogRatio P P' x.1) 0 +
              ((κ * onlineCount a (priorStackHist f T x) : ℝ) : EReal) ≤
            (((1 - δ) * Real.log T : ℝ) : EReal)} ∩ G T) ≤
          ENNReal.ofReal (2 * (T : ℝ) ^ (-(δ / 2))) *
            ∫⁻ x, ((T - onlineCount a (priorStackHist f T x) : ℕ) : ℝ≥0∞)
              ∂(priorStackMeasure P' Q νt) := by
  sorry

end Incognita.Statements.P016
