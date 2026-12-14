/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Profile

/-! # P011, `lem:trivial`: the trivial level

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:trivial`] Let `x ≥ 1`, `γ > 0`, `φ` a profile and `g ∈ 𝒢_x` such that
`liminf_ℓ φ_g(t_ℓ) / log t_ℓ ≥ x² γ`. Then `liminf_(t → ∞) φ_g(t) / log t ≥ x γ`.

Differences of form with the paper:
* The number of arms is any `K : ℕ` (the lemma does not use `K ≥ 2`); grids are `Grid K`
  [INC-P006, Definition `def:grid`], `g ∈ 𝒢_x` is `Filter.Tendsto g.ratio Filter.atTop (nhds x)`.
* A profile is `Incognita.BatchedBandits.IsProfile φ` with `φ : Grid K → ℕ → ℝ`, whose argument
  is the paper's round `t ≥ 1` (Definition `def:profile`); `φ_g(t_ℓ)` is `φ g (g.t ℓ)`, `log t` is
  `Real.log t`.
* `liminf u ≥ L` is `∀ c < L, ∀ᶠ t in atTop, c < u t` (no junk value of `Filter.liminf` in `ℝ`);
  the terms at `ℓ = 0` and `t = 0` do not affect these limits. -/
theorem Incognita.Statements.P011.trivial_level {K : ℕ} {x γ : ℝ} (hx : 1 ≤ x) (hγ : 0 < γ)
    {φ : Incognita.BatchedBandits.Grid K → ℕ → ℝ} (hφ : Incognita.BatchedBandits.IsProfile φ)
    (g : Incognita.BatchedBandits.Grid K) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (hends : ∀ c < x ^ 2 * γ, ∀ᶠ ℓ in Filter.atTop, c < φ g (g.t ℓ) / Real.log (g.t ℓ)) :
    ∀ c < x * γ, ∀ᶠ t : ℕ in Filter.atTop, c < φ g t / Real.log t := by
  sorry
