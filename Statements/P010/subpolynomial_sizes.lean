/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.SourceClasses

/-! # P010, `prop:subpoly`: subpolynomial source sizes do not separate the classes

One frozen statement of the paper P010 (`papers/P010-deterministic-vs-adaptive-sources`); the
docstring of the theorem gives the statement in words and every difference of form with the
paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology

/-- [INC-P010, Proposition `prop:subpoly`] Let `K ≥ 2`, `L ∈ (0,∞)^K`, `π ∈ 𝒞^det_L`,
`(ν, ν') ∈ 𝒫_L`, and let `(N'^{(T)})_T` be a source strategy such that, for a function
`n̄ : ℕ → ℕ`, `N'^{(T)}_k ≤ n̄(T)` for every `k` and `T`, and `log (n̄(T) + 1) / log T → 0`. Then
for every suboptimal arm `a` and every `α > 0`, `E[N_a(T)] / T^α → 0` under this strategy.

Differences of form with the paper:
* arms are a finite type `α` (with measurable singletons) with `2 ≤ Fintype.card α`;
  `L : α → ℝ` with `L k > 0`; `𝒞^det_L` is `IsConsistentAgainst L deterministicStrategies`;
* the source strategy is `ρ : ℕ → SourceSpace α → α → ℕ` with every `ρ T` a size rule
  (`IsSourceStrategy`), indexed by every `T : ℕ`; "`N'^{(T)}_k ≤ n̄(T)`" holds at every point of
  the source space;
* the exponent `α > 0` of the paper is `c > 0` (the name `α` is the type of arms); the expectation
  is the Bochner integral of the count `N_a(T)` under the law of the game at horizon `T` with the
  size rule `ρ T`; the limits are along `T → ∞` in `ℕ` (`log T` is `Real.log T`, so the values at
  `T ≤ 1` play no role). -/
theorem Incognita.Statements.P010.subpolynomial_sizes {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {π : TransferAlgorithm α}
    (hπ : IsConsistentAgainst L deterministicStrategies π) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ meanBand L) {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (nbar : ℕ → ℕ) (hbound : ∀ T ω k, ρ T ω k ≤ nbar T)
    (hlim : Tendsto (fun T : ℕ ↦ Real.log ((nbar T : ℝ) + 1) / Real.log T) atTop (𝓝 0)) :
    ∀ a, (∃ b, (ν a)[id] < (ν b)[id]) → ∀ c : ℝ, 0 < c →
      Tendsto (fun T : ℕ ↦
          (∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / (T : ℝ) ^ c)
        atTop (𝓝 0) := by
  sorry
