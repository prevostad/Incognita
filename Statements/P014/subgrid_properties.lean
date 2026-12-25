/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.SubGrid

/-! # P014, `lem:subgrid`: properties of the sub-grid

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open Filter Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:subgrid`] Let `g` be a grid with `limsup_ℓ x_ℓ < ∞`, `ϑ` a window with
`ϑ_ℓ → ∞`, and `(t̃_k)` the sub-grid of Definition `def:subgrid`; `t̃_k⁺` is the end of `g` that
follows `t̃_k`. For every `k ≥ 2`: (i) `t̃_{k+1} ≥ t̃_k + φ(t̃_k)`, and no critical end is strictly
between `t̃_k` and `t̃_{k+1}`; (ii) `t̃_{k+1} - t̃_k⁺ ≤ 4 φ(t̃_{k+1})`. Moreover
`limsup_k log t̃_{k+1} / log t̃_k⁺ ≤ 1`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`; `limsup x_ℓ < ∞` is written as in
`Incognita.Statements.P014.main_lower`.
* `t̃_k` is `(g.subGrid ϑ).t k`. Its rank in `g` is `g.keptRank ϑ k`, so that `t̃_k⁺` is
  `g.t (g.keptRank ϑ k + 1)`. `φ` is `g.skipWidth ϑ`.
* `K` is any natural number: no arm appears in the lemma. -/
theorem Incognita.Statements.P014.subgrid_properties {K : ℕ} (g : Grid K)
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    {ϑ : ℕ → ℝ} (hϑ : g.IsWindow ϑ) (hϑtop : Tendsto ϑ atTop atTop) :
    (∀ k, 2 ≤ k →
      (((g.subGrid ϑ).t k : ℝ) + g.skipWidth ϑ ((g.subGrid ϑ).t k) ≤ (g.subGrid ϑ).t (k + 1) ∧
        ∀ ℓ, g.IsCritical ϑ ℓ → ¬ ((g.subGrid ϑ).t k < g.t ℓ ∧ g.t ℓ < (g.subGrid ϑ).t (k + 1))) ∧
      ((g.subGrid ϑ).t (k + 1) : ℝ) - g.t (g.keptRank ϑ k + 1) ≤
        4 * g.skipWidth ϑ ((g.subGrid ϑ).t (k + 1))) ∧
    ∀ c > (1 : ℝ), ∀ᶠ k in atTop,
      Real.log ((g.subGrid ϑ).t (k + 1)) / Real.log (g.t (g.keptRank ϑ k + 1)) < c := by
  sorry
