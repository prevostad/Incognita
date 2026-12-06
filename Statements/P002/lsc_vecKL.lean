/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:lsc (a): lower semicontinuity of `KL`

[INC-P002, Lemma (lem:lsc), item (a)]. `KL`, with values in `[0,∞]`, is lower semicontinuous on
`𝒫_S²`, and so is `(β, r, q) ↦ β KL(r, q)` on `[0,∞) × 𝒫_S²`.

Differences of form with the paper: the support is a `Finset ℝ` `S` with `S ⊆ [0,1]` and
`2 ≤ S.card` (def:laws); `KL` is `vecKL` (in `ℝ≥0∞`); "lower semicontinuous on `A`" is
`LowerSemicontinuousOn … A` for the product topologies; `β KL(r, q)` is
`ENNReal.ofReal β * vecKL r q` (the paper's `0 · ∞ = 0`).
-/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:lsc`(a)] `KL` is lower semicontinuous on `𝒫_S²`, and
`(β, r, q) ↦ β KL(r, q)` is lower semicontinuous on `[0,∞) × 𝒫_S²`. -/
theorem lsc_vecKL
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) :
    LowerSemicontinuousOn (fun p : (S → ℝ) × (S → ℝ) ↦ vecKL p.1 p.2)
        (probVecs S ×ˢ probVecs S) ∧
      LowerSemicontinuousOn
        (fun p : ℝ × (S → ℝ) × (S → ℝ) ↦ ENNReal.ofReal p.1 * vecKL p.2.1 p.2.2)
        (Set.Ici 0 ×ˢ (probVecs S ×ˢ probVecs S)) := by
  sorry

end Incognita.Statements.P002
