/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.EvidenceSchedule

/-! # P018, `lem:evid`: the evidence on the good event -/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:evid`] Let the schedule be slow, `θ ∈ Θ` and `T ≥ T_0`. On `Ω_T`, for
all `k ∈ [K]`, `ϑ ∈ Θ` and `n_0 ≤ n ≤ m_T`,
`ℓ_{k,n}(ϑ) ≥ n κ_k(θ, ϑ) - η_T m_T - M_T log (m_T + 1)`, and the sum of the last two terms is at
most `3 log T / w_T²`. The same holds for `ℓ'_{j,n}(ϑ)` and `κ'_j(θ, ϑ)`, `j ∈ 𝒥`.

Form: `Ω_T` is a condition on the stacks, `goodStacks`, and the statement holds at every point of
it: the first conjunct is the bound on the two terms, the second is about the stacks `X` of the
arms and the third about the stacks `X'` of the sources, each on its part of `Ω_T`. Here
`η_T = w_T^{-3}` and `M_T = 2^{h_T}` (`def:slow`), and the horizon `T` is real. The evidence is in
`(-∞, ∞]`. -/
theorem evidence_ge {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {S : Schedule α} (hS : M.IsSlowSchedule S)
    (θ : Θ) {T : ℝ} (hT : S.start ≤ T) :
    (S.width T ^ 3)⁻¹ * S.maxPulls T + 2 ^ S.level T * Real.log (S.maxPulls T + 1) ≤
        3 * Real.log T / S.width T ^ 2 ∧
      (∀ X ∈ goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T),
        ∀ (k : α) (ϑ : Θ), ∀ n ∈ Set.Icc (initialPulls T) (S.maxPulls T),
          ((n * M.targetKL k θ ϑ : ℝ≥0∞) : EReal) - (((S.width T ^ 3)⁻¹ * S.maxPulls T +
              2 ^ S.level T * Real.log (S.maxPulls T + 1) : ℝ) : EReal) ≤
            laplaceEvidence (S.level T) n (X k) (M.target ϑ k)) ∧
      ∀ X' ∈ goodStacks (M.source θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T),
        ∀ (j : ι) (ϑ : Θ), ∀ n ∈ Set.Icc (initialPulls T) (S.maxPulls T),
          ((n * M.sourceKL j θ ϑ : ℝ≥0∞) : EReal) - (((S.width T ^ 3)⁻¹ * S.maxPulls T +
              2 ^ S.level T * Real.log (S.maxPulls T + 1) : ℝ) : EReal) ≤
            laplaceEvidence (S.level T) n (X' j) (M.source ϑ j) := by
  sorry

end Incognita.Statements.P018
