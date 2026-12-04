/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:ipm (c): the total variation as a maximum, and the bounds by it

[INC-P002, Lemma (lem:ipm), item (c)]. For `q, q' ∈ 𝒫_S`,
`TV(q, q') = max_{f : S → [0,1]} ∑_y f(y)(q(y) - q'(y))`, `d ≤ TV ≤ 1`, and
`|m(q) - m(q')| ≤ TV(q, q')`.

Differences of form with the paper: as in lem:ipm (a)
(`Incognita.Statements.P002.ipm_pseudometric`). `TV` is the total variation of def:laws,
`∑_y (q(y) - q'(y))_+`, written `∑ y, max (q y - q' y) 0`. "`TV` is the maximum" is
`IsGreatest` of the set of the sums `∑_y f(y)(q(y) - q'(y))`, `f ∈ tvClass S` (the functions
`S → [0,1]`). The remark after def:ipm, that this `TV` is also the `d_𝓕` of `tvClass S`, is added
as the first conjunct (it is how the paper reads `TV` as one of the four examples, and the
maximum form gives it at once).
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:ipm`(c)] `TV(q, q') = ∑_y (q(y) - q'(y))_+` equals `d_TV(q, q')` and is
the maximum of `∑_y f(y)(q(y) - q'(y))` over `f : S → [0,1]`; `d ≤ TV ≤ 1`; and
`|m(q) - m(q')| ≤ TV(q, q')`. -/
theorem ipm_tv
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {q q' : S → ℝ} (hq : q ∈ probVecs S) (hq' : q' ∈ probVecs S) :
    ipm (tvClass S) q q' = ∑ y, max (q y - q' y) 0 ∧
      IsGreatest {s | ∃ f ∈ tvClass S, s = ∑ y, f y * (q y - q' y)}
        (∑ y, max (q y - q' y) 0) ∧
      ipm 𝓕 q q' ≤ ∑ y, max (q y - q' y) 0 ∧ ∑ y, max (q y - q' y) 0 ≤ 1 ∧
      |vecMean q - vecMean q'| ≤ ∑ y, max (q y - q' y) 0 := by
  sorry

end Incognita.Statements.P002
