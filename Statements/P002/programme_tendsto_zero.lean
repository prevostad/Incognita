/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:J-zero: right-continuity of `J_a` at `0`

[INC-P002, Lemma (lem:J-zero)]. For `μ ∈ (μ_a, x_max)` and `c ≥ 0`,
`J_a(x, c; μ) → J_a(0, c; μ)` as `x ↓ 0`.

Differences of form with the paper: as in `Incognita.Statements.P002.programme_attained`
(lem:J (a), (b)); `x ↓ 0` is the filter `𝓝[>] 0`, and the limit is taken in `ℝ≥0∞`.
-/

@[expose] public section

open Incognita.TransferBandits Filter

open scoped ENNReal Topology

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:J-zero`] `J_a(x, c; μ) → J_a(0, c; μ)` as `x ↓ 0`. -/
theorem programme_tendsto_zero
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l : ℝ} (hl : 0 < l)
    {r r' : S → ℝ} (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S) {μ : ℝ}
    (hμ : vecMean r < μ) (hμmax : μ < S.max' hSne) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun x ↦ programme 𝓕 l r r' μ x c) (𝓝[>] 0)
      (𝓝 (programme 𝓕 l r r' μ 0 c)) := by
  sorry

end Incognita.Statements.P002
