/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:projection, the binding case `m(ρ) < ℓ < x_max`

[INC-P002, Lemma (lem:projection), first two sentences]. Let `ρ ∈ 𝒫_S`, `S_ρ = supp ρ` and
`m(ρ) < ℓ < x_max`, and let `λ̄ = 1/(x_max - ℓ)`. There are `λ ∈ (0, λ̄]` and `Q ∈ 𝒫_S` such that
`Q(y) = ρ(y)/(1 - λ(y - ℓ))` for `y ∈ S_ρ`, `Q(y) = 0` for `y ∉ S_ρ ∪ {x_max}`,
`Q(x_max) > 0 = ρ(x_max)` only if `λ = λ̄`, and `m(Q) = ℓ`. This `Q` is the unique minimiser of
`KL(ρ, ·)` on `{q ∈ 𝒫_S : m(q) ≥ ℓ}`, and `K_S(ρ, ℓ) = KL(ρ, Q) ∈ (0, ∞)`.

Differences of form with the paper: the support is a `Finset ℝ` `S` with `S ⊆ [0,1]` and
`2 ≤ S.card` (def:laws); `x_max` is `S.max' hSne`, where `hSne : S.Nonempty` only names the
nonemptiness proof; `KL` and `K_S` are `vecKL` and `vecKs` (in `ℝ≥0∞`). "`Q` is a minimiser" is
`IsKLProj ρ ℓ Q`, and "the unique minimiser" adds that every `Q'` with `IsKLProj ρ ℓ Q'` is `Q`.
The point `x_max` of `S` is any `y : S` with `(y : ℝ) = S.max' hSne`. The case `ℓ ≤ m(ρ)` (last
sentence of the lemma) is `Incognita.Statements.P002.projection_of_le`.
-/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:projection`, case `m(ρ) < ℓ < x_max`] The KL projection of `ρ` on
`{m ≥ ℓ}` exists, is unique, is the tilt `Q(y) = ρ(y)/(1 - λ(y - ℓ))` on `supp ρ` with
`λ ∈ (0, 1/(x_max - ℓ)]`, vanishes off `supp ρ ∪ {x_max}`, charges a new point `x_max` only if
`λ = 1/(x_max - ℓ)`, has mean `ℓ`, and `K_S(ρ, ℓ) = KL(ρ, Q) ∈ (0, ∞)`. -/
theorem projection
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {ρ : S → ℝ} (hρ : ρ ∈ probVecs S) {ℓ : ℝ} (hℓ : vecMean ρ < ℓ)
    (hℓmax : ℓ < S.max' hSne) :
    ∃ (lam : ℝ) (Q : S → ℝ), 0 < lam ∧ lam ≤ 1 / (S.max' hSne - ℓ) ∧ Q ∈ probVecs S ∧
      (∀ y : S, 0 < ρ y → Q y = ρ y / (1 - lam * ((y : ℝ) - ℓ))) ∧
      (∀ y : S, ρ y = 0 → (y : ℝ) ≠ S.max' hSne → Q y = 0) ∧
      (∀ y : S, (y : ℝ) = S.max' hSne → 0 < Q y → ρ y = 0 → lam = 1 / (S.max' hSne - ℓ)) ∧
      vecMean Q = ℓ ∧
      IsKLProj ρ ℓ Q ∧ (∀ Q', IsKLProj ρ ℓ Q' → Q' = Q) ∧
      vecKs S ρ ℓ = vecKL ρ Q ∧ 0 < vecKL ρ Q ∧ vecKL ρ Q < ∞ := by
  sorry

end Incognita.Statements.P002
