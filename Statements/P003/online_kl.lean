/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # P003, lem:online-kl: divergence of the online phase

[INC-P003, Lemma (lem:online-kl)]. For a size map `N'`, a transfer learner `π`, `ν, ν₂, ν' ∈ 𝒫^K`
and `T ∈ ℕ`, with `P := P^T_{ν',N',ν,π}`,
`∫ KL(κ^T_{π,ν}(s), κ^T_{π,ν₂}(s)) dP^D_{ν',N'}(s) = ∑_k E_P[N_k(T)] KL(ν_k, ν₂_k)`.

Differences of form with the paper (conventions of `Incognita.TransferBandits.Setting`):

* the paper's second target instance `ν̃` is `ν₂`;
* arms are a finite type `α` with `2 ≤ Fintype.card α` (the paper's `K ≥ 2`);
* a size map `N'` is a measurable map `SourceSpace α → α → ℕ` (def:size-rule);
* `KL` is Mathlib's `klDiv`, and integrals/expectations are lower Lebesgue integrals in `ℝ≥0∞`
  (where `0 * ∞ = 0` as in the paper).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P003

/-- [INC-P003, lem:online-kl] For a size map `N'`, a transfer learner `π`, `ν, ν₂, ν' ∈ 𝒫^K` and
`T ∈ ℕ`, `∫ KL(κ^T_{π,ν}(s), κ^T_{π,ν₂}(s)) dP^D_{ν',N'}(s) = ∑_k E_P[N_k(T)] KL(ν_k, ν₂_k)`. -/
theorem online_kl {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) (π : TransferAlgorithm α)
    {ν ν₂ ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν₂ : ν₂ ∈ unitBandits α)
    (hν' : ν' ∈ unitBandits α) (T : ℕ) :
    ∫⁻ s, klDiv (onlineKernel π ν T s) (onlineKernel π ν₂ T s) ∂(sourceLaw ν' N) =
      ∑ a, (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T)) * klDiv (ν a) (ν₂ a) := by
  sorry

end Incognita.Statements.P003
