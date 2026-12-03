/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY

/-! # P000, `lem:levelC`: many high batches

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:levelC`] In the setting of the appendix "Upper bound when `x = 1`"
(`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the defaults;
`w₀ ≥ 0`, `β ≥ 2`): for every `g ∈ (0, 1)` and every integer `m' ≥ 0` there is a rank `ℓ_(1,0)`,
depending only on `g`, `m'`, `K`, `β` and the grid, such that, for every run of HY and every
`L ≥ ℓ_(1,0)`, at least `m'` batches of `{2, …, L - 1}` are `(g, L)`-high, i.e. have
[INC-P000, Definition `def:high`] `Λ_j ≥ (1 - g) log t_L`, where [INC-P000, Definition
`def:water`] `Λ_j = min_c (N_c(t_j) K̃_(j-1)(c) / x_(j-1)² + log N_c(t_j))` is the water level of
batch `j`.

Differences of form with the paper:
* Arms, grid and runs as in `Incognita.Statements.P000.imed_round` and parameters as in
  `Incognita.Statements.P000.low_batches_mass` (the setting of the appendix); `g` is written `gg`
  (`g` is the grid).
* The order of the quantifiers says what the rank depends on: the grid (with `x_ℓ → 1`), `K` (the
  type `α`), `β ≥ 2`, `gg` and `m'` are fixed before the rank `L₀`; the pseudo-count `w₀`, the
  margins `ωs` and the run `(O, A, Y, ω)` come after it. The type `Ω` of the outcomes that label
  the runs is fixed before `L₀`: this is no restriction, since the conclusion only reads the run
  at `ω` (a run on any `Ω` is a run on `Unit` with the same actions and rewards).
* The water level is as in `Incognita.Statements.P000.water_level_lift` (an infimum over the
  arms in `EReal`, with `K̃_(j-1)(c)` computed at `t_(j-1)` in `ℝ≥0∞`); "at least `m'` batches of
  `{2, …, L - 1}`" is `m' ≤` the cardinality of the filter of `Finset.Ico 2 L`. -/
theorem Incognita.Statements.P000.many_high_batches {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1)) {β : ℝ} (hβ : 2 ≤ β) {Ω : Type*} :
    ∀ gg : ℝ, 0 < gg → gg < 1 → ∀ m' : ℕ, ∃ L₀ : ℕ,
      ∀ (w₀ : ℝ) (ωs : ℕ → ℝ), 0 ≤ w₀ → (∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ) → Filter.Tendsto ωs Filter.atTop (nhds 0) →
      ∀ (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω),
      (∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
        (Learning.history O A Y n ω)) →
      ∀ L : ℕ, L₀ ≤ L →
        m' ≤ ((Finset.Ico 2 L).filter fun j ↦
          (((1 - gg) * Real.log (g.t L) : ℝ) : EReal) ≤
            ⨅ c, ((((Learning.pullCount A c (g.t j) ω : ENNReal) *
                Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (j - 1)) ω)
                  (g.t (j - 1)) c / ENNReal.ofReal (g.ratio (j - 1) ^ 2) : ENNReal) : EReal) +
              ((Real.log (Learning.pullCount A c (g.t j) ω) : ℝ) : EReal))).card := by
  sorry
