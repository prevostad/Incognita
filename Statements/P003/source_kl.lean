/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # P003, prop:source-kl: divergence of the source data

[INC-P003, Proposition (prop:source-kl)]. Let `N'` be a size rule and `ν', ν₂' ∈ 𝒫^K` with
`E_{ν'}[N'_k] < ∞` for every `k`. Then
`KL(P^D_{ν',N'}, P^D_{ν₂',N'}) = ∑_k E_{ν'}[N'_k] KL(ν'_k, ν₂'_k)`.

Differences of form with the paper (conventions of `Incognita.TransferBandits.Setting`):

* the paper's second source instance `ν̃'` is `ν₂'`;
* arms are a finite type `α` with `2 ≤ Fintype.card α` (the paper's `K ≥ 2`);
* `KL` is Mathlib's `klDiv`, and expectations are lower Lebesgue integrals in `ℝ≥0∞` (where
  `0 * ∞ = 0` as in the paper).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P003

/-- [INC-P003, prop:source-kl] The KL divergence between the laws of the source data of a size rule
with finite expected sizes under two source instances equals
`∑_k E_{ν'}[N'_k] KL(ν'_k, ν₂'_k)` in `[0, ∞]`. -/
theorem source_kl {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N)
    {ν' ν₂' : Kernel α ℝ} (hν' : ν' ∈ unitBandits α) (hν₂' : ν₂' ∈ unitBandits α)
    (hfin : ∀ a, ∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) :
    klDiv (sourceLaw ν' N) (sourceLaw ν₂' N) =
      ∑ a, (∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν')) * klDiv (ν' a) (ν₂' a) := by
  sorry

end Incognita.Statements.P003
