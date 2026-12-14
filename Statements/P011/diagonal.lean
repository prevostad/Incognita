/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Profile

/-! # P011, `lem:diagonal`: the diagonal construction

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:diagonal`] Let `x > 1`, `γ > 0` and `φ` a profile such that, for every
grid `g ∈ 𝒢_x`, `liminf_ℓ φ_g(t_ℓ) / log t_ℓ ≥ x² γ`. Then, for every prefix `p`, there is an
eventually exact grid `g ∈ 𝒢_x` that extends `p` such that
`liminf_(t → ∞) φ_g(t) / log t > x γ`.

Differences of form with the paper: those of `Incognita.Statements.P011.trivial_level` (any number
of arms `K`, grids, `𝒢_x`, profiles, the encoding of `liminf u ≥ L`), and:
* A prefix is `p : GridPrefix K` (`p.len = m`, `p.t j = t_j` for `1 ≤ j ≤ m`; the other values are
  never read); "extends" is `Grid.Extends`, "eventually exact" is `Grid.IsEventuallyExact`
  (Definition `def:exact`).
* `liminf u > L` is `∃ c > L, ∀ᶠ t in atTop, c < u t`. -/
theorem Incognita.Statements.P011.diagonal {K : ℕ} {x γ : ℝ} (hx : 1 < x) (hγ : 0 < γ)
    {φ : Incognita.BatchedBandits.Grid K → ℕ → ℝ} (hφ : Incognita.BatchedBandits.IsProfile φ)
    (hends : ∀ g : Incognita.BatchedBandits.Grid K,
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        ∀ c < x ^ 2 * γ, ∀ᶠ ℓ in Filter.atTop, c < φ g (g.t ℓ) / Real.log (g.t ℓ)) :
    ∀ p : Incognita.BatchedBandits.GridPrefix K,
      ∃ g : Incognita.BatchedBandits.Grid K,
        Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ g.IsEventuallyExact x ∧ g.Extends p ∧
        ∃ c > x * γ, ∀ᶠ t : ℕ in Filter.atTop, c < φ g t / Real.log t := by
  sorry
