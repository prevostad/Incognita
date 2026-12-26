/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CriticalArm
public import Incognita.TransferBandits.SourceStrategy

/-! # P016, prop:price (i): the price of a rate, for every learner

[INC-P016, Proposition (prop:price), item (i)]. Let `K ≥ 2`, `L ∈ (0, ∞)^K` and `d = mean`, let `I`
be `Θ` or `Θ^<`, `(ν, ν') ∈ I`, and let `a` be a critical arm with `Var(ν'_a) > 0`. Consider a
learner and deterministic sizes with `N'_a(T)/log T → ∞` and `E[N_a(T)] = o(log T)`. Let `c, ε > 0`.
For every `T` large enough there is an instance of `I`, which differs from `(ν, ν')` only in the two
laws of arm `a`, where `a` is the only optimal arm, the smallest gap is
`c √(Var(ν'_a) log T/N'_a(T))`, and the expectation `Ẽ` satisfies
`Ẽ[T - N_a(T)] ≥ T^{1 - c²/2 - ε}`.

Form: the conventions are those of `Incognita.Statements.P016.no_best_learner`; a critical arm is a
suboptimal arm with `IsCriticalArm`. The sizes are `n T : α → ℕ`, with the constant strategy
`constSize (n T)`. The instance of the conclusion is `(νt, νt')`. Since `a` is its only optimal arm,
its gaps are the `m(νt_a) - m(νt_k)`, `k ≠ a`, and "the smallest gap is" is `IsLeast`. `N_a(T) ≤ T`,
so the expectations are real integrals of bounded functions. The learner need not be consistent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology

namespace Incognita.Statements.P016

/-- [INC-P016, Proposition `prop:price`(i)] For a mean drift, a learner that pulls a critical arm
`o(log T)` times with `n_a(T)` source samples of it, `n_a(T)/log T → ∞`, makes `T^{1 - c²/2 - ε}`
errors on an instance of the class where this arm is the only optimal one, by a gap
`c √(Var(ν'_a) log T/n_a(T))`. -/
theorem price_every_learner {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = unitClosedDriftClass unitMeanClass L ∨ I = unitDriftClass unitMeanClass L)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hcrit : IsCriticalArm unitMeanClass L ν ν' a) (hvar : 0 < Var[id; ν' a])
    {π : ℕ → PriorDataAlgorithm (Source α) α} {n : ℕ → α → ℕ}
    (hn : Tendsto (fun T : ℕ ↦ (n T a : ℝ) / Real.log T) atTop atTop)
    (hπ : Tendsto (fun T : ℕ ↦ (∫ x, (onlineCount a x.2 : ℝ)
      ∂(sourceGame ν' (fun T ↦ constSize (n T)) ν π T)) / Real.log T) atTop (𝓝 0))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∃ νt νt' : Kernel α ℝ, (νt, νt') ∈ I ∧
      (∀ k, k ≠ a → νt k = ν k ∧ νt' k = ν' k) ∧
      (∀ k, k ≠ a → (νt k)[id] < (νt a)[id]) ∧
      IsLeast ((fun k ↦ (νt a)[id] - (νt k)[id]) '' {k | k ≠ a})
        (c * √(Var[id; ν' a] * Real.log T / n T a)) ∧
      (T : ℝ) ^ (1 - c ^ 2 / 2 - ε) ≤ ∫ x, ((T : ℝ) - onlineCount a x.2)
        ∂(sourceGame νt' (fun T ↦ constSize (n T)) νt π T) := by
  sorry

end Incognita.Statements.P016
