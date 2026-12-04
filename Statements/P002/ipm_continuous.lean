/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:ipm (d): `d` is Lipschitz for the total variation, hence continuous

[INC-P002, Lemma (lem:ipm), item (d)]. For `q, q', r, r' ∈ 𝒫_S`,
`|d(q, q') - d(r, r')| ≤ TV(q, r) + TV(q', r')`; hence `d` is continuous on `𝒫_S²`.

Differences of form with the paper: as in lem:ipm (a)
(`Incognita.Statements.P002.ipm_pseudometric`); `TV(q, r) = ∑_y (q(y) - r(y))_+` (def:laws).
"Continuous on `𝒫_S²`" is `ContinuousOn` of `(q, q') ↦ d(q, q')` on
`probVecs S ×ˢ probVecs S`, for the product topology of `(S → ℝ) × (S → ℝ)`.
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:ipm`(d)] `|d(q, q') - d(r, r')| ≤ TV(q, r) + TV(q', r')` on `𝒫_S`, and
`d` is continuous on `𝒫_S²`. -/
theorem ipm_continuous
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) :
    (∀ q ∈ probVecs S, ∀ q' ∈ probVecs S, ∀ r ∈ probVecs S, ∀ r' ∈ probVecs S,
      |ipm 𝓕 q q' - ipm 𝓕 r r'| ≤
        ∑ y, max (q y - r y) 0 + ∑ y, max (q' y - r' y) 0) ∧
      ContinuousOn (fun p : (S → ℝ) × (S → ℝ) ↦ ipm 𝓕 p.1 p.2) (probVecs S ×ˢ probVecs S) := by
  sorry

end Incognita.Statements.P002
