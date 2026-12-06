/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency

/-! # P003, lem:wald (nonnegative part): Wald's identity for size rules

[INC-P003, Lemma (lem:wald), first sentence]. Let `N'` be a size rule, `ν' ∈ 𝒫^K`, `k ∈ [K]` and
`φ : [0, 1] → [0, ∞]` measurable. Then, in `[0, ∞]`,
`E_{ν'}[∑_{j=1}^{N'_k} φ(X'_{k,j})] = E_{ν'}[N'_k] ∫ φ dν'_k`.

Differences of form with the paper (conventions of `Incognita.TransferBandits.Setting`):

* arms are a finite type `α` with `2 ≤ Fintype.card α` (the paper's `K ≥ 2`);
* stacks are real-valued and `0`-indexed, so `φ : ℝ → ℝ≥0∞` and the sum runs over
  `j ∈ Finset.range (N ω k)`;
* expectations are lower Lebesgue integrals in `ℝ≥0∞`, where `0 * ∞ = 0` as in the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P003

/-- [INC-P003, lem:wald, nonnegative part] Wald's identity for a size rule and a measurable
`φ : ℝ → [0, ∞]`: `E_{ν'}[∑_{j < N'_k} φ(X'_{k,j})] = E_{ν'}[N'_k] ∫ φ dν'_k` in `[0, ∞]`. -/
theorem wald_lintegral {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N)
    {ν' : Kernel α ℝ} (hν' : ν' ∈ unitBandits α) (k : α) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j) ∂(sourceMeasure ν') =
      (∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν')) * ∫⁻ x, φ x ∂(ν' k) := by
  sorry

end Incognita.Statements.P003
