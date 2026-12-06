/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:projection, the case `ℓ ≤ m(ρ)`

[INC-P002, Lemma (lem:projection), last sentence]. For `ρ ∈ 𝒫_S` and `ℓ ≤ m(ρ)`, the unique
minimiser of `KL(ρ, ·)` on `{q ∈ 𝒫_S : m(q) ≥ ℓ}` is `ρ`, and `K_S(ρ, ℓ) = 0`.

Differences of form with the paper: as in `Incognita.Statements.P002.projection` (the binding
case of the lemma).
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:projection`, case `ℓ ≤ m(ρ)`] If `ℓ ≤ m(ρ)`, then `ρ` is the unique KL
projection of `ρ` on `{m ≥ ℓ}`, and `K_S(ρ, ℓ) = 0`. -/
theorem projection_of_le
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {ρ : S → ℝ} (hρ : ρ ∈ probVecs S) {ℓ : ℝ} (hℓ : ℓ ≤ vecMean ρ) :
    IsKLProj ρ ℓ ρ ∧ (∀ Q, IsKLProj ρ ℓ Q → Q = ρ) ∧ vecKs S ρ ℓ = 0 := by
  sorry

end Incognita.Statements.P002
