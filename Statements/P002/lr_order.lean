/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:lr: the likelihood-ratio order

[INC-P002, Lemma (lem:lr)]. Let `P, Q ∈ 𝒫_S` with `P(y')Q(y) ≤ P(y)Q(y')` for all `y < y'` in
`S`. Then `F_Q ≤ F_P`, and `m(Q) ≥ m(P)`.

Differences of form with the paper: the support is a `Finset ℝ` `S` with `S ⊆ [0,1]` and
`2 ≤ S.card` (def:laws); the distribution function `F_q(s) = ∑_{y ≤ s} q(y)` (def:laws) is
written out as a filtered sum, and `F_Q ≤ F_P` is the inequality at every `s ∈ ℝ`.
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:lr`] If `P(y')Q(y) ≤ P(y)Q(y')` for all `y < y'`, then `F_Q ≤ F_P` and
`m(P) ≤ m(Q)`. -/
theorem lr_order
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {P Q : S → ℝ} (hP : P ∈ probVecs S) (hQ : Q ∈ probVecs S)
    (hPQ : ∀ y y' : S, (y : ℝ) < y' → P y' * Q y ≤ P y * Q y') :
    (∀ s : ℝ, ∑ z ∈ Finset.univ.filter (fun z : S ↦ (z : ℝ) ≤ s), Q z ≤
        ∑ z ∈ Finset.univ.filter (fun z : S ↦ (z : ℝ) ≤ s), P z) ∧
      vecMean P ≤ vecMean Q := by
  sorry

end Incognita.Statements.P002
