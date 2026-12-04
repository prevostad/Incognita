/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:ipm-order, the order of the four examples

[INC-P002, Lemma (lem:ipm-order), second sentence]. On `𝒫_S²`,
`|m(q) - m(q')| ≤ W₁(q, q') ≤ KS(q, q') ≤ TV(q, q')`; in particular the four examples of def:ipm
have the mean property `(M)`.

Differences of form with the paper: as in lem:ipm (a)
(`Incognita.Statements.P002.ipm_pseudometric`). `W₁`, `KS`, `TV` and the mean gap are `ipm` of
`w1Class S`, `ksClass S`, `tvClass S` and `meanClass S`; `(M)` is `HasMeanProperty`.
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:ipm-order`, order] `|m(q) - m(q')| ≤ W₁(q, q') ≤ KS(q, q') ≤ TV(q, q')`
on `𝒫_S²`, and the four examples have the mean property. -/
theorem ipm_order
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) :
    (∀ q ∈ probVecs S, ∀ q' ∈ probVecs S,
      |vecMean q - vecMean q'| ≤ ipm (w1Class S) q q' ∧
        ipm (w1Class S) q q' ≤ ipm (ksClass S) q q' ∧
        ipm (ksClass S) q q' ≤ ipm (tvClass S) q q') ∧
      HasMeanProperty (tvClass S) ∧ HasMeanProperty (ksClass S) ∧
      HasMeanProperty (w1Class S) ∧ HasMeanProperty (meanClass S) := by
  sorry

end Incognita.Statements.P002
