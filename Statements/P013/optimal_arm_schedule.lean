/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RoundedTransfer

/-! # P013, lem:opt-sched: the optimal arm on a refined grid

[INC-P013, Lemma (lem:opt-sched)]. Let the learner be `Rounded-Transfer` with a grid schedule, in
the setting of thm:refined with an arm `a` such that `μ_a < μ⋆`; let `ε ∈ (0, 1]` with
`ε < μ⋆ - μ_a`, `η = min {1, L_{i⋆} - d(ν_{i⋆}, ν'_{i⋆})}`, `θ = min (ε, η/2)`, `b₁ = η³/4`,
`b₂ = 2θ³`, `C₁(m) = 1/(1 - e^{-b₁})^{m+1}` and `C₂(m) = 1/(1 - e^{-b₂})^{m+1} - 1`. For every
`T ≥ 3` and every sequence of source sizes, possibly random,
`E 𝒜_T ≤ M_T C₁(M_T) + C₁(M_T) C₂(M_T) (1 + log log T)`, and `E 𝒜_T / log T → 0`.

Form. The setting, the source sizes and the conventions are those of
`Incognita.Statements.P013.refined_upper_bound`. `E 𝒜_T` is the expectation of `lowIndexCount` at
the level `μ⋆ - ε`, under the law of the seed `w` and, given `w`, the law of the game of
`seededTransfer 𝓕 L M explorationRate w`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:opt-sched`] With a grid schedule, the expected number `E 𝒜_T` of rounds at
which the index of the optimal arm is below `μ⋆ - ε` is at most
`M_T C₁(M_T) + C₁(M_T) C₂(M_T) (1 + log log T)`, and is `o(log T)`. -/
theorem optimal_arm_schedule {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    {M : ℕ → ℕ} (hM : IsGridSchedule M) {N' : ℕ → SourceSpace α → α → ℕ}
    (hN' : ∀ T, Measurable (N' T)) {a : α} (ha : (ν a)[id] < bestMean ν) {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hεa : ε < bestMean ν - (ν a)[id]) {η θ : ℝ}
    (hη : η = min 1 (L i - unitIpm 𝓕 (ν i) (ν' i))) (hθ : θ = min ε (η / 2)) {C₁ C₂ : ℕ → ℝ}
    (hC₁ : ∀ m, C₁ m = 1 / (1 - Real.exp (-(η ^ 3 / 4))) ^ (m + 1))
    (hC₂ : ∀ m, C₂ m = 1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (m + 1) - 1) :
    let A : ℕ → ℝ≥0∞ := fun T ↦
      ∫⁻ w, ∫⁻ x, (lowIndexCount 𝓕 L M explorationRate w i (bestMean ν - ε) x : ℝ≥0∞)
        ∂(gameMeasure ν' (N' T) ν (seededTransfer 𝓕 L M explorationRate w) T) ∂(seedMeasure α)
    (∀ T : ℕ, 3 ≤ T → A T ≤ ENNReal.ofReal
      (M T * C₁ (M T) + C₁ (M T) * C₂ (M T) * (1 + Real.log (Real.log T)))) ∧
    Tendsto (fun T : ℕ ↦ A T / ENNReal.ofReal (Real.log T)) atTop (𝓝 0) := by
  sorry

end Incognita.Statements.P013
