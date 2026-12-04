/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:J (a) and (b): `Γ_a(μ)` is compact and nonempty, `J_a` is attained and finite

[INC-P002, Lemma (lem:J), items (a) and (b)]. Let `μ ∈ (μ_a, x_max)` and `c ≥ 0`. (a) `Γ_a(μ)` is
compact and nonempty, and the infimum defining `J_a(x, c; μ)` is attained. (b)
`J_a(x, c; μ) < ∞` for every `x ≥ 0`.

Differences of form with the paper: the support is a `Finset ℝ` `S` with `S ⊆ [0,1]` and
`2 ≤ S.card` (def:laws); `x_max` is `S.max' hSne` (`hSne : S.Nonempty` only names the proof). The
arm enters `J_a` only through `ν_a`, `ν'_a ∈ 𝒫_S` and `L_a > 0` (def:constant): they are the
vectors `r`, `r'` in `probVecs S` and the real `l > 0`, so `μ_a = m(ν_a)` is `vecMean r`;
`Γ_a(μ)` is `altPairs 𝓕 l μ` and `J_a(x, c; μ)` is `programme 𝓕 l r r' μ x c` (in `ℝ≥0∞`).
"Attained" is read for every `x ≥ 0` (the domain of `x` in the lemma): a pair of `Γ_a(μ)` at
which the objective equals the infimum. `d` is `ipm 𝓕` with `IsTestClass 𝓕`.
-/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:J`(a); Lemma `lem:J`(b)] For `m(ν_a) < μ < x_max` and `c ≥ 0`, `Γ_a(μ)`
is compact and nonempty, and for every `x ≥ 0` the infimum `J_a(x, c; μ)` is attained and
finite. -/
theorem programme_attained
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l : ℝ} (hl : 0 < l)
    {r r' : S → ℝ} (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S) {μ : ℝ}
    (hμ : vecMean r < μ) (hμmax : μ < S.max' hSne) {c : ℝ} (hc : 0 ≤ c) :
    IsCompact (altPairs 𝓕 l μ) ∧ (altPairs 𝓕 l μ).Nonempty ∧
      (∀ x : ℝ, 0 ≤ x → ∃ p ∈ altPairs 𝓕 l μ,
        ENNReal.ofReal x * vecKL r p.1 + ENNReal.ofReal c * vecKL r' p.2 =
          programme 𝓕 l r r' μ x c) ∧
      ∀ x : ℝ, 0 ≤ x → programme 𝓕 l r r' μ x c < ∞ := by
  sorry

end Incognita.Statements.P002
