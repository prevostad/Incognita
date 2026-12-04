/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:ipm (b): joint convexity and mixtures with a common law

[INC-P002, Lemma (lem:ipm), item (b)]. For `q, q', r, r' ∈ 𝒫_S` and `τ ∈ [0,1]`, `d` is jointly
convex, `d((1-τ)q + τr, (1-τ)q' + τr) = (1-τ) d(q, q')`, and in particular
`d((1-τ)q + τr, q) = τ d(r, q)`.

Differences of form with the paper: as in lem:ipm (a)
(`Incognita.Statements.P002.ipm_pseudometric`); "jointly convex" is written out as
`d((1-τ)q + τr, (1-τ)q' + τr') ≤ (1-τ) d(q, q') + τ d(r, r')`, with the `τ` of the item (the
lemma's `r'`, which only this clause uses). Mixtures are the pointwise combinations
`(1 - τ) • q + τ • r` of vectors.
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:ipm`(b)] Joint convexity of `d_𝓕`, the identity for mixtures with a
common law `r`, and its particular case `d((1-τ)q + τr, q) = τ d(r, q)`. -/
theorem ipm_convex
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {q q' r r' : S → ℝ} (hq : q ∈ probVecs S) (hq' : q' ∈ probVecs S) (hr : r ∈ probVecs S)
    (hr' : r' ∈ probVecs S) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ipm 𝓕 ((1 - τ) • q + τ • r) ((1 - τ) • q' + τ • r') ≤
        (1 - τ) * ipm 𝓕 q q' + τ * ipm 𝓕 r r' ∧
      ipm 𝓕 ((1 - τ) • q + τ • r) ((1 - τ) • q' + τ • r) = (1 - τ) * ipm 𝓕 q q' ∧
      ipm 𝓕 ((1 - τ) • q + τ • r) q = τ * ipm 𝓕 r q := by
  sorry

end Incognita.Statements.P002
