/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # P002, lem:J (c): monotonicity, concavity, continuity and the increment bound of `J_a`

[INC-P002, Lemma (lem:J), item (c)]. Let `μ ∈ (μ_a, x_max)` and `c ≥ 0`. `x ↦ J_a(x, c; μ)` is
nondecreasing on `[0, ∞)`, concave and continuous on `(0, ∞)`, and for `x' ≥ x ≥ 0`,
`J_a(x', c; μ) ≥ J_a(x, c; μ) + (x' - x) K_S(ν_a, μ)`.

Differences of form with the paper: as in `Incognita.Statements.P002.programme_attained`
(lem:J (a), (b)). Concavity and continuity are stated for the real function
`x ↦ (J_a(x, c; μ)).toReal`: `ℝ≥0∞` is not an `ℝ`-module, and `J_a` is finite for `x ≥ 0` by
lem:J (b), so `toReal` loses nothing there. Monotonicity and the increment bound are in `ℝ≥0∞`,
with `(x' - x) K_S` written `ENNReal.ofReal (x' - x) * vecKs S r μ`.
-/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:J`(c)] `x ↦ J_a(x, c; μ)` is nondecreasing on `[0,∞)`, concave and
continuous on `(0,∞)`, and `J_a(x', c; μ) ≥ J_a(x, c; μ) + (x' - x) K_S(ν_a, μ)` for
`x' ≥ x ≥ 0`. -/
theorem programme_concave
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l : ℝ} (hl : 0 < l)
    {r r' : S → ℝ} (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S) {μ : ℝ}
    (hμ : vecMean r < μ) (hμmax : μ < S.max' hSne) {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (fun x ↦ programme 𝓕 l r r' μ x c) (Set.Ici 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) (fun x ↦ (programme 𝓕 l r r' μ x c).toReal) ∧
      ContinuousOn (fun x ↦ (programme 𝓕 l r r' μ x c).toReal) (Set.Ioi 0) ∧
      ∀ x x' : ℝ, 0 ≤ x → x ≤ x' →
        programme 𝓕 l r r' μ x c + ENNReal.ofReal (x' - x) * vecKs S r μ ≤
          programme 𝓕 l r r' μ x' c := by
  sorry

end Incognita.Statements.P002
