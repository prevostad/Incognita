/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:ipm (a): an integral probability metric is a pseudometric

[INC-P002, Lemma (lem:ipm), item (a)]. For `q, q', r ∈ 𝒫_S`, `d = d_𝓕` is symmetric,
`d(q, q) = 0`, and `d(q, r) ≤ d(q, q') + d(q', r)`.

Differences of form with the paper: the support is a `Finset ℝ` `S` with `S ⊆ [0,1]` and
`2 ≤ S.card` (def:laws); laws on `S` are vectors `S → ℝ` in `probVecs S`; "a pseudo-distance of
def:ipm" is `ipm 𝓕` for a set `𝓕` with `IsTestClass 𝓕` (nonempty, values in `[0,1]`).
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:ipm`(a)] `d_𝓕` is a pseudometric on `𝒫_S`: symmetric, zero on the
diagonal, and satisfies the triangle inequality. -/
theorem ipm_pseudometric
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {q q' r : S → ℝ} (hq : q ∈ probVecs S) (hq' : q' ∈ probVecs S) (hr : r ∈ probVecs S) :
    ipm 𝓕 q q' = ipm 𝓕 q' q ∧ ipm 𝓕 q q = 0 ∧ ipm 𝓕 q r ≤ ipm 𝓕 q q' + ipm 𝓕 q' r := by
  sorry

end Incognita.Statements.P002
