/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency

/-! # P003, lem:wald (integrable real part): Wald's identity for size rules

[INC-P003, Lemma (lem:wald), second sentence]. If `E_{ν'}[N'_k] < ∞` and `∫ |φ| dν'_k < ∞` for a
real `φ`, then `E_{ν'}[∑_{j=1}^{N'_k} φ(X'_{k,j})] = E_{ν'}[N'_k] ∫ φ dν'_k` holds with finite
terms.

Differences of form with the paper (conventions of `Incognita.TransferBandits.Setting`):

* arms are a finite type `α` with `2 ≤ Fintype.card α` (the paper's `K ≥ 2`);
* stacks are real-valued and `0`-indexed, so `φ : ℝ → ℝ` with `Integrable φ (ν' k)` (which encodes
  `ν'_k`-a.e. measurability and `∫ |φ| dν'_k < ∞`) and the sum runs over `j ∈ Finset.range (N ω k)`;
* "holds with finite terms" is expressed as `Integrable` of the random sum under `sourceMeasure ν'`
  together with the equality of Bochner integrals; `E_{ν'}[N'_k]` is written as
  `(∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν')).toReal` (equal to
  `∫ ω, (N ω k : ℝ) ∂(sourceMeasure ν')` under `hfin`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P003

/-- [INC-P003, lem:wald, integrable real part] Wald's identity for a size rule with
`E_{ν'}[N'_k] < ∞` and an integrable real function `φ`: the sum `∑_{j < N'_k} φ(X'_{k,j})` is
integrable under `P'_{ν'}` and its expectation equals `E_{ν'}[N'_k] ∫ φ dν'_k`. -/
theorem wald_integral {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N)
    {ν' : Kernel α ℝ} (hν' : ν' ∈ unitBandits α) (k : α)
    (hfin : ∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {φ : ℝ → ℝ} (hφ : Integrable φ (ν' k)) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j)) (sourceMeasure ν') ∧
      ∫ ω, ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j) ∂(sourceMeasure ν') =
        (∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν')).toReal * ∫ x, φ x ∂(ν' k) := by
  sorry

end Incognita.Statements.P003
