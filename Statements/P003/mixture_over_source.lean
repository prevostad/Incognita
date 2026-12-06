/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency

/-! # P003, lem:mixture: mixture over the source

[INC-P003, Lemma (lem:mixture)]. For a size map `N'`, a transfer learner `π`, `ν, ν' ∈ 𝒫^K`,
`T ∈ ℕ` and measurable `f : 𝒮 × ℋ_T → [0, ∞]`,
`E_{P^T_{ν',N',ν,π}}[f] = ∫ E_{π(s),ν}[f(s, ·)] dP^D_{ν',N'}(s)`.
In particular `E_P[N'_k] = E_{ν'}[N'_k]` and
`E_P[N_k(T)] = ∫ E_{π(s),ν}[N_k(T)] dP^D_{ν',N'}(s)`.

Differences of form with the paper (conventions of `Incognita.TransferBandits.Setting`):

* arms are a finite type `α` with `2 ≤ Fintype.card α` (the paper's `K ≥ 2`);
* a size map `N'` is a measurable map `SourceSpace α → α → ℕ` (def:size-rule);
* the law `Q^T_{π(s),ν}` is `onlineKernel π ν T s` (def:game);
* expectations are lower Lebesgue integrals in `ℝ≥0∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P003

/-- [INC-P003, lem:mixture] Mixture over the source: for a size map `N'`, a transfer learner `π`,
`ν, ν' ∈ 𝒫^K` and `T ∈ ℕ`, the expectation of any measurable `f : 𝒮 × ℋ_T → [0, ∞]` under the
law of the game equals `∫ E_{π(s),ν}[f(s, ·)] dP^D_{ν',N'}(s)`; in particular
`E_P[N'_k] = E_{ν'}[N'_k]` and `E_P[N_k(T)] = ∫ E_{π(s),ν}[N_k(T)] dP^D_{ν',N'}(s)`. -/
theorem mixture_over_source {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) (π : TransferAlgorithm α)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) (T : ℕ) :
    (∀ f : Source α × (Fin T → α × ℝ) → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂(gameMeasure ν' N ν π T) =
        ∫⁻ s, (∫⁻ h, f (s, h) ∂(onlineKernel π ν T s)) ∂(sourceLaw ν' N)) ∧
    (∀ a, ∫⁻ p, (sourceCount a p.1 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T) =
      ∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν')) ∧
    (∀ a, ∫⁻ p, (onlineCount a p.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T) =
      ∫⁻ s, (∫⁻ h, (onlineCount a h : ℝ≥0∞) ∂(onlineKernel π ν T s)) ∂(sourceLaw ν' N)) := by
  sorry

end Incognita.Statements.P003
